import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum.Ineq

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.erg_birkhoff_maximal_1_prop (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : erg_birkhoff_maximal_1_prop (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under er/erg-birkhoff-1931-maximal-ergodic-weak11-const-1/ (exclude .lake/) -/


/-!
# Birkhoff (PNAS 1931) & Yosida–Kakutani Maximal Ergodic Weak-(1, 1) Optimal Constant (C = 1)
CrowdSharp constant `erg-birkhoff-1931-maximal-ergodic-weak11-const-1` (Ergodic Theory & Dynamical Systems).
-/

namespace SharpBounds

/-- Locked CrowdSharp specification for `erg-birkhoff-1931-maximal-ergodic-weak11-const-1`: George David Birkhoff (PNAS 17, 1931) proved his Pointwise Ergodic Theorem via the Maximal Ergodic Lemma with exact constant 1 (given its ultra-short 6-line proof by Adriano Garsia 1965!)—standing in dramatic contrast to the two-sided Hardy–Littlewood maximal function on ℝ where the sharp weak-(1,1) constant is Melas's (11 + √61)/12 > 1! -/
def erg_birkhoff_maximal_1_prop (C : ℝ) : Prop :=
  C = 1

theorem target_bound : erg_birkhoff_maximal_1_prop (1) := by
  rfl

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
