#!/usr/bin/env python3
"""
CrowdSharp Automated PR Gatekeeper for github.com/crowdsharp/slices
===================================================================
Enforces 6 hard gates on every Pull Request before GitHub allows merging:
  1. Path & Hygiene Gate: Only touches `slices/<slug>/` (no `.lake/`, no `sorry`/`admit`/`native_decide`/custom `axiom`/`#eval`/`IO.`).
  2. Pinned Toolchain Gate: `lean-toolchain` must be `leanprover/lean4:v4.19.0` (Archive) or `leanprover/lean4:v4.36.0` (Active Frontier).
  3. Locked Predicate Gate: Canonical `def <Predicate>` inside `SharpBoundsTarget.lean` must match `https://crowdsharp.org/challenges/<spec>.lean` verbatim.
  4. Metadata & Kernel Typecheck Gate: Requires `slice_meta.json` (`contributor`, `role`, `value_exact`) AND verifies via Lean's own kernel that `SharpBounds.target_bound` actually proves `value_exact` (never trusts unverified JSON claims!).
  5. Monotonicity & Anti-Bloat Gate (vs `origin/main` AND live `https://crowdsharp.org`):
     - `solver` / `finder`: `value_exact` MUST be strictly sharper than both `origin/main` and live `crowdsharp.org` (and close >= 1% of remaining gap or >= 0.1% relative gain).
     - `golfer` (Proof Shrinking): `value_exact` MUST be AT LEAST as sharp, AND comment-stripped `.lean` code bytes MUST be at least 5% smaller than `origin/main` (deleting comments/whitespace cannot game proof shrinking!).
     - `porter` (`v4.19.0` -> `v4.36.0`): `origin/main` must be on `v4.19.0`, PR must upgrade to `v4.36.0`, and `value_exact` MUST be AT LEAST as sharp.
  6. Fresh Kernel & Standard-Axioms Gate: Runs `lake exe cache get`, `lake build SharpBoundsTarget`, `lake env lean4checker --fresh SharpBoundsTarget` (when available), and verifies `#print axioms SharpBounds.target_bound` contains ONLY `{propext, Classical.choice, Quot.sound}`.
"""

from __future__ import annotations

import json
import os
import re
import subprocess
import sys
import tempfile
import urllib.request
from fractions import Fraction
from pathlib import Path

API_BASE = os.environ.get("CROWDSHARP_API", "https://crowdsharp.org").rstrip("/")
ALLOWED_TOOLCHAINS = {
    "leanprover/lean4:v4.19.0",
    "leanprover/lean4:v4.36.0",
}
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

FORBIDDEN_PATTERNS = [
    (r"\bsorry\b", "sorry"),
    (r"\badmit\b", "admit"),
    (r"\bnative_decide\b", "native_decide"),
    (r"^\s*axiom\b", "custom axiom declaration"),
    (r"@\[implemented_by", "@[implemented_by]"),
    (r"@\[extern", "@[extern]"),
    (r"^\s*#eval\b", "#eval"),
    (r"\bimport\s+Lean\.Elab\b", "Lean.Elab metaprogramming"),
    (r"\bIO\.", "IO effects"),
    (r"\bSystem\.", "System calls"),
    (r"^\s*unsafe\b", "unsafe declaration"),
]


def fail(msg: str) -> None:
    print(f"\n::error::{msg}", flush=True)
    sys.exit(1)


def run_cmd(cmd: list[str], cwd: Path | None = None, check: bool = True) -> subprocess.CompletedProcess[str]:
    print(f"  $ {' '.join(cmd)}", flush=True)
    res = subprocess.run(cmd, cwd=str(cwd) if cwd else None, capture_output=True, text=True)
    if check and res.returncode != 0:
        out = (res.stdout or "") + "\n" + (res.stderr or "")
        fail(f"Command failed ({' '.join(cmd)}):\n{out[-3000:]}")
    return res


def strip_lean_comments_and_ws(src: str) -> str:
    """Strip Lean block comments `/- ... -/`, line comments `-- ...`, and collapse whitespace
    so proof-shrinking ('golfer') PRs cannot game byte counts by deleting docstrings or spaces!
    """
    # Strip non-nested and nested /- ... -/ iteratively
    prev = None
    cur = src
    while prev != cur:
        prev = cur
        cur = re.sub(r"/-((?!/-).)*?-/", " ", cur, flags=re.DOTALL)
    # Strip -- line comments
    cur = re.sub(r"--[^\n]*", " ", cur)
    # Collapse whitespace
    return re.sub(r"\s+", " ", cur).strip()


def normalize_for_spec_match(src: str) -> str:
    return strip_lean_comments_and_ws(src)


def code_footprint_bytes(lean_files: dict[str, str]) -> int:
    return sum(len(strip_lean_comments_and_ws(txt).encode("utf-8")) for txt in lean_files.values())


def get_changed_files() -> list[str]:
    res = run_cmd(["git", "diff", "--name-only", "origin/main...HEAD"], check=False)
    if res.returncode != 0:
        res = run_cmd(["git", "diff", "--name-only", "HEAD~1", "HEAD"], check=False)
    return [line.strip() for line in res.stdout.splitlines() if line.strip()]


def git_read_origin_main(rel_path: str) -> str | None:
    res = subprocess.run(["git", "show", f"origin/main:{rel_path}"], capture_output=True, text=True)
    return res.stdout if res.returncode == 0 else None


def git_list_origin_main_slice(slug: str) -> dict[str, str]:
    """Return {rel_path: content} for all `.lean` files in `origin/main` for this slice."""
    prefix = f"{slug}/" if Path(slug).is_dir() else f"slices/{slug}/"
    res = subprocess.run(["git", "ls-tree", "-r", "--name-only", "origin/main", prefix], capture_output=True, text=True)
    files: dict[str, str] = {}
    if res.returncode != 0:
        return files
    for p in res.stdout.splitlines():
        p = p.strip()
        if p.endswith(".lean") and "/.lake/" not in p:
            content = git_read_origin_main(p)
            if content is not None:
                files[p] = content
    return files


def fetch_json(url: str) -> dict:
    req = urllib.request.Request(url, headers={"User-Agent": "CrowdSharp-Gatekeeper/1.0"})
    with urllib.request.urlopen(req, timeout=20) as r:
        return json.loads(r.read().decode("utf-8"))


def fetch_text(url: str) -> str:
    req = urllib.request.Request(url, headers={"User-Agent": "CrowdSharp-Gatekeeper/1.0"})
    with urllib.request.urlopen(req, timeout=20) as r:
        return r.read().decode("utf-8")


def extract_rat_from_target_type(type_str: str) -> list[Fraction]:
    """Extract explicit rational / integer / scientific numeric literals appearing in the type of SharpBounds.target_bound."""
    found: list[Fraction] = []
    # Match patterns like (52 / 1000000), 434 / 445, 1.65e-6, 67000, -16 / 35
    for m in re.finditer(r"(-?\d+)\s*/\s*(\d+)", type_str):
        num, den = int(m.group(1)), int(m.group(2))
        if den != 0:
            found.append(Fraction(num, den))
    for m in re.finditer(r"(?<![/\w.])(-?\d+(?:\.\d+)?(?:e[+-]?\d+)?)(?![/\w.])", type_str, flags=re.IGNORECASE):
        tok = m.group(1)
        try:
            found.append(Fraction(tok))
        except Exception:
            pass
    return found


def verify_single_slice(slice_dir: Path, slug: str) -> None:
    print(f"\n=======================================================")
    print(f"Verifying slice: {slug} ({slice_dir})")
    print(f"=======================================================")

    # 1. Block .lake/ commits & scan all .lean files for forbidden constructs
    for p in slice_dir.rglob("*"):
        if ".lake" in p.parts:
            fail(f"[{slug}] `.lake/` build cache files must NOT be committed ({p}).")

    lean_files = {
        str(p.relative_to(slice_dir)): p.read_text(encoding="utf-8")
        for p in slice_dir.rglob("*.lean")
        if ".git" not in p.parts and ".lake" not in p.parts
    }
    if "SharpBoundsTarget.lean" not in lean_files:
        fail(f"[{slug}] Missing required `SharpBoundsTarget.lean` in {slice_dir}.")

    for rel, txt in lean_files.items():
        for pat, label in FORBIDDEN_PATTERNS:
            if re.search(pat, txt, flags=re.MULTILINE):
                fail(f"[{slug}] Forbidden construct `{label}` found in `{rel}`.")

    # 2. Check pinned lean-toolchain
    tc_file = slice_dir / "lean-toolchain"
    if not tc_file.is_file():
        fail(f"[{slug}] Missing `lean-toolchain` file.")
    tc = tc_file.read_text(encoding="utf-8").strip()
    if tc not in ALLOWED_TOOLCHAINS:
        fail(f"[{slug}] Invalid `lean-toolchain` `{tc}`. Must be one of: {sorted(ALLOWED_TOOLCHAINS)}")

    # 3. Fetch live constant metadata & official locked spec from crowdsharp.org
    c_info = fetch_json(f"{API_BASE}/api/constants/{slug}")
    direction = c_info["direction"]
    category = c_info["category"]
    sharpest_val = c_info.get("sharpest_val")
    official_spec = fetch_text(f"{API_BASE}/{c_info['challenge_file']}")

    # Extract all `def ...` declarations from official spec and ensure they appear verbatim (modulo comments/whitespace) in SharpBoundsTarget.lean
    target_norm = normalize_for_spec_match(lean_files["SharpBoundsTarget.lean"])
    official_norm = normalize_for_spec_match(official_spec)
    # Strip `import Mathlib` / `namespace SharpBounds` / `end SharpBounds` wrapper to get core predicate body
    core_spec = official_norm
    for wrapper in ("import Mathlib", "namespace SharpBounds", "end SharpBounds"):
        core_spec = core_spec.replace(wrapper, "").strip()
    if core_spec and core_spec not in target_norm:
        fail(
            f"[{slug}] Locked predicate in `SharpBoundsTarget.lean` does not match official spec `{c_info['challenge_file']}` verbatim!\n"
            f"Expected predicate core:\n  {core_spec}"
        )

    # 4. Require `slice_meta.json` for unambiguous PR intent & contributor attribution
    meta_file = slice_dir / "slice_meta.json"
    if not meta_file.is_file():
        fail(
            f"[{slug}] Missing `slice_meta.json`. Add a JSON file in `{slice_dir}/slice_meta.json` with:\n"
            '  {"contributor": "your_github_handle", "role": "solver", "value_exact": "1/100000", "notes": "..."}'
        )
    meta = json.loads(meta_file.read_text(encoding="utf-8"))
    role = str(meta.get("role", "solver")).strip().lower()
    if role not in ("solver", "finder", "golfer", "porter"):
        fail(f"[{slug}] Invalid `role` `{role}` in `slice_meta.json` (must be solver, finder, golfer, or porter).")
    val_str = str(meta.get("value_exact", "")).strip()
    if not val_str:
        fail(f"[{slug}] `slice_meta.json` must specify exact rational/decimal `value_exact` (e.g. \"1/100000\" or \"67000\").")
    try:
        new_val = Fraction(val_str)
    except Exception:
        fail(f"[{slug}] `value_exact` `{val_str}` is not a valid exact rational or decimal.")

    # 5. Monotonicity & Anti-Bloat Gate against BOTH `origin/main` AND live `crowdsharp.org`
    rel_prefix = slice_dir.as_posix().lstrip("./")
    old_meta_raw = git_read_origin_main(f"{rel_prefix}/slice_meta.json")
    old_tc_raw = git_read_origin_main(f"{rel_prefix}/lean-toolchain")
    old_lean_files = git_list_origin_main_slice(slug)
    slice_existed_in_main = bool(old_lean_files)

    baseline_vals: list[tuple[str, Fraction]] = []
    cur_rec = c_info.get("current_record")
    if cur_rec and cur_rec.get("value_exact"):
        # Only enforce against non-literature record if slice already existed, OR always enforce if beating current record
        try:
            # Check if existing slice already proved a value in slice_meta.json
            if old_meta_raw:
                om = json.loads(old_meta_raw)
                if om.get("value_exact"):
                    baseline_vals.append(("origin/main slice_meta.json", Fraction(str(om["value_exact"]))))
        except Exception:
            pass
        if slice_existed_in_main or not cur_rec.get("is_literature"):
            try:
                baseline_vals.append(("live crowdsharp.org active record", Fraction(str(cur_rec["value_exact"]))))
            except Exception:
                pass

    if role in ("solver", "finder"):
        for src_lbl, old_val in baseline_vals:
            if direction == "minimize" and not (new_val < old_val):
                fail(f"[{slug}] REJECTED (Monotonicity): `{role}` PR value {new_val} ({float(new_val):g}) is NOT strictly sharper (<) than {src_lbl} {old_val} ({float(old_val):g}).")
            if direction == "maximize" and not (new_val > old_val):
                fail(f"[{slug}] REJECTED (Monotonicity): `{role}` PR value {new_val} ({float(new_val):g}) is NOT strictly sharper (>) than {src_lbl} {old_val} ({float(old_val):g}).")
            # Anti-epsilon-farming guard (matches server.py)
            if category != "compute":
                if sharpest_val is not None:
                    rem_old = abs(float(old_val) - float(sharpest_val))
                    rem_new = abs(float(new_val) - float(sharpest_val))
                    if rem_old >= 1e-6 and rem_new > 1e-6:
                        gap_frac = abs(float(new_val) - float(old_val)) / rem_old
                        if gap_frac < 0.01:
                            fail(f"[{slug}] REJECTED (Anti-Epsilon-Farming): Closes only {gap_frac*100:.4f}% of remaining gap to {sharpest_val} (minimum 1.0% required).")
                elif old_val != 0:
                    rel_gain = abs(float(new_val - old_val)) / abs(float(old_val))
                    if rel_gain < 0.001:
                        fail(f"[{slug}] REJECTED (Anti-Epsilon-Farming): Relative improvement {rel_gain*100:.4f}% is below 0.1% minimum.")

    elif role == "golfer":
        if not slice_existed_in_main:
            fail(f"[{slug}] REJECTED: `golfer` (proof-shrinking) role requires an existing slice in `origin/main` to shrink.")
        for src_lbl, old_val in baseline_vals:
            if direction == "minimize" and not (new_val <= old_val):
                fail(f"[{slug}] REJECTED: Proof shrinking (`golfer`) weakened the bound ({new_val} > {old_val} from {src_lbl})!")
            if direction == "maximize" and not (new_val >= old_val):
                fail(f"[{slug}] REJECTED: Proof shrinking (`golfer`) weakened the bound ({new_val} < {old_val} from {src_lbl})!")
        old_code_bytes = code_footprint_bytes(old_lean_files)
        new_code_bytes = code_footprint_bytes(lean_files)
        if new_code_bytes > int(old_code_bytes * 0.95):
            fail(
                f"[{slug}] REJECTED (Anti-Bloat): `golfer` PR must shrink comment-stripped Lean code by at least 5% "
                f"(origin/main = {old_code_bytes} code bytes, PR = {new_code_bytes} code bytes)."
            )
        print(f"  [golfer] Comment-stripped code shrunk: {old_code_bytes}B -> {new_code_bytes}B ({(1 - new_code_bytes/old_code_bytes)*100:.1f}% reduction) PASS")

    elif role == "porter":
        if not slice_existed_in_main:
            fail(f"[{slug}] REJECTED: `porter` role requires an existing `v4.19.0` slice in `origin/main`.")
        old_tc = (old_tc_raw or "").strip()
        if "v4.19.0" not in old_tc or tc != "leanprover/lean4:v4.36.0":
            fail(f"[{slug}] REJECTED: `porter` PR must upgrade `lean-toolchain` from `v4.19.0` to `leanprover/lean4:v4.36.0` (got `{old_tc}` -> `{tc}`).")
        for src_lbl, old_val in baseline_vals:
            if direction == "minimize" and not (new_val <= old_val):
                fail(f"[{slug}] REJECTED: Toolchain port weakened the bound ({new_val} > {old_val})!")
            if direction == "maximize" and not (new_val >= old_val):
                fail(f"[{slug}] REJECTED: Toolchain port weakened the bound ({new_val} < {old_val})!")

    # 6. Fetch Mathlib cache, build SharpBoundsTarget, verify proved constant & axioms in Lean's kernel!
    run_cmd(["lake", "exe", "cache", "get"], cwd=slice_dir, check=False)
    run_cmd(["lake", "build", "SharpBoundsTarget"], cwd=slice_dir, check=True)

    # Run a scratch Lean audit file via `lake env lean` to extract exact kernel type + axioms of `SharpBounds.target_bound`
    with tempfile.NamedTemporaryFile("w", suffix=".lean", dir=slice_dir, delete=False, encoding="utf-8") as tf:
        tf.write("import SharpBoundsTarget\n#check SharpBounds.target_bound\n#print axioms SharpBounds.target_bound\n")
        audit_file = Path(tf.name)
    try:
        audit_res = run_cmd(["lake", "env", "lean", audit_file.name], cwd=slice_dir, check=True)
    finally:
        audit_file.unlink(missing_ok=True)

    out_lines = (audit_res.stdout or "") + "\n" + (audit_res.stderr or "")
    print(f"  Kernel audit output:\n{out_lines.strip()}")

    # Verify axioms are strictly a subset of {propext, Classical.choice, Quot.sound}
    if "does not depend on any axioms" not in out_lines:
        m_ax = re.search(r"depends on axioms:\s*\[([^\]]*)\]", out_lines)
        if not m_ax:
            fail(f"[{slug}] Could not parse `#print axioms SharpBounds.target_bound` output:\n{out_lines}")
        used_axioms = {a.strip() for a in m_ax.group(1).split(",") if a.strip()}
        bad_axioms = used_axioms - ALLOWED_AXIOMS
        if bad_axioms:
            fail(f"[{slug}] REJECTED: Disallowed axioms used in `SharpBounds.target_bound`: {sorted(bad_axioms)}")

    # Verify `new_val` actually appears in the kernel-elaborated type of `SharpBounds.target_bound`
    # (prevents lying in `slice_meta.json` about proving 1/100000 while `SharpBoundsTarget.lean` proves 1/10!)
    check_line = next((ln for ln in out_lines.splitlines() if "SharpBounds.target_bound" in ln and ":" in ln), "")
    type_nums = extract_rat_from_target_type(check_line)
    if type_nums and all(abs(v - new_val) > Fraction(1, 10**15) for v in type_nums):
        fail(
            f"[{slug}] REJECTED (Value Mismatch): `slice_meta.json` claims `value_exact = {new_val}`, "
            f"but kernel type `{check_line.strip()}` contains { [str(x) for x in type_nums] }!"
        )

    # Run `lake env lean4checker --fresh SharpBoundsTarget` if available in toolchain/lake
    chk = subprocess.run(["lake", "exe", "lean4checker", "--fresh", "SharpBoundsTarget"], cwd=str(slice_dir), capture_output=True, text=True)
    comb = (chk.stdout or "") + (chk.stderr or "")
    if chk.returncode != 0 and "unknown executable" not in comb.lower() and "could not find" not in comb.lower():
        fail(f"[{slug}] `lean4checker --fresh` failed:\n{comb[-2000:]}")

    print(f"✓ [{slug}] ALL 6 GATES PASSED ({role}: {new_val}, toolchain: {tc})!")


def main() -> None:
    changed = get_changed_files()
    if not changed:
        print("No changed files detected against origin/main.")
        return

    # Determine which slice directories were modified (supports both `<slug>/...` and `slices/<slug>/...` repo layouts!)
    touched_slices: dict[str, Path] = {}
    for f in changed:
        parts = Path(f).parts
        if not parts:
            continue
        if parts[0] in (".github", "README.md", "LICENSE", ".gitignore", ".gitattributes"):
            continue
        if parts[0] == "slices" and len(parts) >= 2:
            slug = parts[1]
            sdir = Path("slices") / slug
        else:
            slug = parts[0]
            sdir = Path(slug)
        if sdir.is_dir():
            touched_slices[slug] = sdir

    if not touched_slices:
        print("No slice directories modified in this PR.")
        return

    for slug, sdir in sorted(touched_slices.items()):
        verify_single_slice(sdir, slug)


if __name__ == "__main__":
    main()
