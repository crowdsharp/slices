import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under w1/w11-mixture-chi2-tv-floor-1-10/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Locked CrowdSharp Wave 11 Constant Specification (`w11-mixture-chi2-tv-floor-1-10` — Information Theory · Skewed Mixture Divergences):
    Skewed Vincze–Le Cam Mixture Divergence Lower Constant for Weights (1, 10).
    Exact Sedrakyan / Cauchy–Schwarz lower bound 1/(1+10) = 1/11 relating skewed Vincze–Le Cam mixture divergence to ‖P − Q‖₁², strictly above max-denominator floor 1/20. -/
def target_pred (C : ℝ) : Prop :=
  ∀ (n : ℕ) (p q : Fin n → ℝ),
    (∀ i : Fin n, 0 < p i ∧ 0 < q i) →
    (∑ i : Fin n, p i) = 1 →
    (∑ i : Fin n, q i) = 1 →
    C * (∑ i : Fin n, |p i - q i|) ^ 2 ≤ (∑ i : Fin n, (p i - q i) ^ 2 / ((1 : ℝ) * p i + (10 : ℝ) * q i))

theorem target_bound : target_pred (1/11) := by
  intro n p q h hp hq
  let w (i : Fin n) : ℝ := 1 * p i + 10 * q i
  have hw (i : Fin n) (_ : i ∈ Finset.univ) : 0 < w i :=
    add_pos (mul_pos (by norm_num) (h i).1) (mul_pos (by norm_num) (h i).2)
  have hsum : (∑ i : Fin n, w i) = 11 := by
    unfold w
    rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,hp,hq]
    norm_num
  have hb := Finset.sq_sum_div_le_sum_sq_div Finset.univ (fun i => |p i - q i|) hw
  rw [hsum] at hb
  calc
    _ = (∑ i : Fin n, |p i-q i|)^2 / (11 : ℝ) := by ring
    _ ≤ _ := by simpa only [sq_abs,w] using hb

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
