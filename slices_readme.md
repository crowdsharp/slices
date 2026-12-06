# CrowdSharp Slices

**The Open, Kernel-Verified (`--trust=0`, `0 sorry`) Lean 4 Proof-Slice Library for Explicit Analytic Number Theory**

- **Live Leaderboard & Dependency Graph:** [crowdsharp.org](https://crowdsharp.org)
- **Community & Coordination:** [CrowdSharp Discord](https://www.google.com/search?q=https://discord.gg/HSksfsMCUc)
- **Catalog:** `1,010` Mathlib-Bound explicit number theory constants (`H01–H100`) · `125` Structural & Summit-Bridge Lemmas · `12` 2D Pareto Frontiers · `100` Grand Problems
- **Toolchains:** `v4.19.0` (Archive) · `v4.36.0` (Frontier)
- **CI Gate:** `Kernel + Monotonicity + Anti-Bloat Gate` (required status check on `main`)

---

## One-Click Local Setup (New Contributors)

Install `git`, `elan`, Lean `v4.19.0` & `v4.36.0`, clone `crowdsharp/slices`, and install the VS Code Lean 4 extension automatically:

**Windows (PowerShell):**
```powershell
irm https://crowdsharp.org/api/setup/windows.ps1 | iex
```

**macOS / Linux (Bash):**
```bash
curl -sSfL https://crowdsharp.org/api/setup/unix.sh | bash
```

---

## What Is This Repository?

`crowdsharp/slices` stores the standalone, independently checkable Lean 4 proof slices behind [crowdsharp.org](https://crowdsharp.org). Every merged slice proves a locked, Mathlib-bound explicit inequality, 2D Pareto frontier point, or reusable structural/bridge lemma (Chebyshev $\psi/\theta$, Mertens tails, Brun–Titchmarsh, Jacobsthal $h(k)$, zero-free regions, explicit PNT, sieve weights, prime gaps, class numbers, and more) with:

- **Zero `sorry` and zero custom axioms** (verified with `lean4checker --fresh` / `--trust=0`).
- **Strict monotonicity / Pareto non-domination:** a new PR for an existing constant must prove a strictly sharper numerical bound (or non-dominated 2D frontier point, or port an existing record to a newer Lean toolchain without weakening it).
- **Automatic leaderboard sync:** `crowdsharp.org` pulls `main` every 15 minutes, parses each slice's top-level bound, and updates the live charts and Lean sharpness progress bars automatically.

---

## Using Verified Slices in Your Own Lean 4 Project

### Option 1: Require via `lakefile.toml`

Add `crowdsharp/slices` to your project's `lakefile.toml`:

```toml
[[require]]
name = "crowdsharp_slices"
git = "https://github.com/crowdsharp/slices.git"
rev = "main"
```

### Option 2: Download a Single Proof Slice

On [crowdsharp.org](https://crowdsharp.org), open any constant with a verified slice and click **Download Proof Slice (.zip)** to grab its self-contained folder without cloning the full repository.

---

## Repository Layout

```text
slices/
├── <constant-slug>/
│   ├── v4.19.0/                # Archive toolchain proof slice
│   │   ├── Target.lean         # Exports the locked specification theorem
│   │   └── ...                 # Supporting lemmas / certificates
│   └── v4.36.0/                # Frontier toolchain proof slice
│       ├── Target.lean
│       └── ...
├── lemmas/
│   └── <lemma-slug>/           # Reusable structural & summit-bridge lemmas
└── pareto/
    └── <pareto-slug>/          # 2D Pareto frontier proof slices
```

The locked Lean 4 specification for every constant, lemma, and 2D Pareto frontier is published directly on [crowdsharp.org](https://crowdsharp.org).

---

## Contributing a Proof Slice

Whether you are proving a constant or lemma by hand or running an automated Lean 4 prover / AI agent sweep, the workflow is the same:

1. **Pick a target** on [crowdsharp.org](https://crowdsharp.org):
   - **Quick Wins (`H01–H15`)** — great first PRs and automated agent targets.
   - **Sprints (`H16–H35`)** — self-contained analytic/sieve bounds.
   - **Paper-Scale (`H36–H60`)** & **Frontier / Monumental (`H61–H100`)** — multi-module formalizations feeding the `100` Grand Problems.
   - **🧱 Structural & Summit-Bridge Lemmas (`125`)** — non-numeric shared analytic/sieve machinery and constant-to-summit reductions.
   - **📈 2D Pareto Frontiers (`12`)** — multi-parameter trade-off curves (test candidate `(x, y)` pairs right on the site).
2. **Copy the locked specification** from the target's page into `slices/<slug>/<toolchain>/Target.lean` (or `slices/lemmas/<slug>/`). Do not weaken hypotheses, rename the target theorem, or introduce axioms.
3. **Verify locally** with zero `sorry` and zero extra axioms:
   ```bash
   lake exe cache get
   lake build
   lake env lean4checker --fresh
   ```
4. **Open a Pull Request** targeting `main`.
   - Include the slug, the exact new bound value (if applicable), your Lean toolchain version, and a one-line method summary in the PR description.
   - Wait for the required **`Kernel + Monotonicity + Anti-Bloat Gate`** CI check to pass.
5. **Merge & Live Sync:** Once merged, your slice appears on [crowdsharp.org](https://crowdsharp.org) within 15 minutes and automatically notifies downstream constants and Grand Problems.

---

## Other Ways to Help

- **Port an Archive Slice (`v4.19.0` → `v4.36.0`):** Bring an existing verified slice forward to the frontier toolchain without weakening its bound.
- **Independent 2nd-Checker Verification:** Pull a merged slice, re-run `lean4checker --fresh` on independent hardware, and submit a verification receipt on [crowdsharp.org](https://crowdsharp.org).
- **Spec Auditing & Hardening:** Every one of the `1,010` constants, `125` lemmas, and `12` Pareto frontiers has a Mathlib-bound Lean 4 spec. If you find a vacuous hypothesis or edge-case loophole, flag it on the constant's page or open an issue—specs are reviewed manually before any update.

---

## Automated CI Gate (`Kernel + Monotonicity + Anti-Bloat Gate`)

Every pull request to `main` is checked automatically for:

1. **Kernel soundness (`--trust=0`):** Clean `lake build` and `lean4checker --fresh` with zero `sorry`, zero `admit`, and no non-standard axioms.
2. **Spec fidelity:** The exported theorem signature matches the locked specification for the target slug.
3. **Monotonicity / Non-Domination:** Strictly improves on (or matches, for toolchain ports) the incumbent record, or extends a 2D Pareto frontier.
4. **Anti-bloat:** Rejects oversized binary blobs, build artifacts (`.lake/`, `.olean`), or unrelated file modifications outside the target slice directory.

---

## Community & Support

Questions about Lean 4 formalization, Mathlib lemmas, spec audits, or agent sweeps? Join the **[CrowdSharp Discord](https://www.google.com/search?q=https://discord.gg/HSksfsMCUc)** or browse the live catalog at **[crowdsharp.org](https://crowdsharp.org)**.