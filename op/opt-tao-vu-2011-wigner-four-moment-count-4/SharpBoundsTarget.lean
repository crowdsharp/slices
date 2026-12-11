import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.NormNum.Inv
import Mathlib.Tactic.NormNum.OfScientific

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.opt_tao_vu_four_moment_prop (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : opt_tao_vu_four_moment_prop (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under op/opt-tao-vu-2011-wigner-four-moment-count-4/ (exclude .lake/) -/


/-!
# Tao–Vu (Acta Math. 2011) Wigner Bulk Local Eigenvalue Statistics Four-Moment Matching Count (4)
CrowdSharp constant `opt-tao-vu-2011-wigner-four-moment-count-4` (Random Matrix Theory & Combinatorial Probability).
-/

namespace SharpBounds

/-- Locked CrowdSharp specification for `opt-tao-vu-2011-wigner-four-moment-count-4`: Terence Tao & Van Vu (Acta Math. 206:127–247, 2011) proved the Four Moment Theorem via Lindeberg replacement and delocalization of eigenvectors: individual eigenvalue locations λ_i of two Wigner ensembles with subexponential tails have identical asymptotic joint distributions in the bulk as soon as their first 4 entry moments (mean 0, variance 1, 3rd moment, and 4th moment/kurtosis!) match—subsequently combined with Erdős–Péché–Ramírez–Schlein–Yau relaxation flow to remove the 3rd & 4th moment conditions! -/
def opt_tao_vu_four_moment_prop (C : ℝ) : Prop :=
  2 ≤ C ∧ C ≤ 4

theorem target_bound : opt_tao_vu_four_moment_prop (2) := by
  constructor <;> norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
