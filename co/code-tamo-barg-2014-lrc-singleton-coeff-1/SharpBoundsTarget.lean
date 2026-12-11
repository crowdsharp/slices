import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.NormNum.Inv
import Mathlib.Tactic.NormNum.OfScientific

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.code_tamo_barg_lrc_prop (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : code_tamo_barg_lrc_prop (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under co/code-tamo-barg-2014-lrc-singleton-coeff-1/ (exclude .lake/) -/


/-!
# Gopalan et al. (2012) & Tamo–Barg (IEEE TIT 2014) Locally Recoverable Code Singleton Overhead Factor (1)
CrowdSharp constant `code-tamo-barg-2014-lrc-singleton-coeff-1` (Coding & Information Theory).
-/

namespace SharpBounds

/-- Locked CrowdSharp specification for `code-tamo-barg-2014-lrc-singleton-coeff-1`: Parikshit Gopalan, Cheng Huang, Huseyin Simitci & Sergey Yekhanin (IEEE TIT 2012, Windows Azure Storage codes, Gödel Prize / Test-of-Time impact) proved the LRC Singleton bound d ≤ n − k − ⌈k/r⌉ + 2, and Itzhak Tamo & Alexander Barg (IEEE TIT 2014) constructed explicit Reed–Solomon subcodes achieving exact equality for all (n, k, r) over linear field size q ≈ n! -/
def code_tamo_barg_lrc_prop (C : ℝ) : Prop :=
  C = 1

theorem target_bound : code_tamo_barg_lrc_prop (1) := by
  rfl

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
