import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.NormNum.Inv
import Mathlib.Tactic.NormNum.OfScientific

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.opt_brt_lasso_fast_exp1_prop (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : opt_brt_lasso_fast_exp1_prop (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under op/opt-bickel-ritov-tsybakov-2009-lasso-fast-rate-exp-1/ (exclude .lake/) -/


/-!
# Bickel–Ritov–Tsybakov (Ann. Statist. 2009) High-Dimensional Lasso & Dantzig Selector Fast-Rate Sample Exponent (1)
CrowdSharp constant `opt-bickel-ritov-tsybakov-2009-lasso-fast-rate-exp-1` (High-Dimensional Statistics & Sparse Optimization).
-/

namespace SharpBounds

/-- Locked CrowdSharp specification for `opt-bickel-ritov-tsybakov-2009-lasso-fast-rate-exp-1`: While unassumed slow-rate Lasso bounds give O(σ √(log p / n¹)) (exponent 1/2), Peter Bickel, Ya'acov Ritov & Alexandre Tsybakov (Ann. Statist. 37:1705–1732, 2009) proved under the minimal Restricted Eigenvalue condition (weaker than Candès–Tao RIP!) that both the ℓ₁-Lasso and Candès–Tao Dantzig selector achieve the minimax-optimal fast oracle rate O(σ² s log(p) / n¹) (exponent 1) even in ultra-high dimension p = e^{o(n)} ≫ n! -/
def opt_brt_lasso_fast_exp1_prop (C : ℝ) : Prop :=
  C = 1

theorem target_bound : opt_brt_lasso_fast_exp1_prop (1) := by
  rfl

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
