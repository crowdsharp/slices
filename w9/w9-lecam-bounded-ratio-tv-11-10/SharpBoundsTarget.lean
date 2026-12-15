import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under w9/w9-lecam-bounded-ratio-tv-11-10/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Locked CrowdSharp Wave 9 Constant Specification (`w9-lecam-bounded-ratio-tv-11-10` — Information Theory · f-Divergence Joint Range):
    Bounded-Likelihood Le Cam Triangular-to-TV Divergence Constant (Ratio Cap M = 11/10).
    Exact Le Cam triangular-discrimination to L¹ total-variation ratio under likelihood-ratio cap M = 11/10: sharp constant (M−1)/(M+1) = 1/21 vs. unrestricted Le Cam bound 1. -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ (n : ℕ) (p q : Fin n → ℝ),
    (∀ i : Fin n, 0 < p i ∧ 0 < q i ∧ (10 : ℝ) * p i ≤ (11 : ℝ) * q i ∧ (10 : ℝ) * q i ≤ (11 : ℝ) * p i) →
    (∑ i : Fin n, (p i - q i) ^ 2 / (p i + q i)) ≤ C * (∑ i : Fin n, |p i - q i|)

theorem target_bound : target_pred (1/21) := by
  refine ⟨by norm_num, ?_⟩
  intro n p q h
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  obtain ⟨hp,hq,hr,hr'⟩ := h i
  have ha : |p i - q i| ≤ (1/21 : ℝ) * (p i + q i) := by
    apply abs_le.mpr
    constructor
    · linarith only [hr']
    · linarith only [hr]
  apply (div_le_iff₀ (add_pos hp hq)).2
  rw [← sq_abs]
  calc
    _ = |p i - q i| * |p i - q i| := by ring
    _ ≤ ((1/21 : ℝ) * (p i + q i)) * |p i - q i| :=
      mul_le_mul_of_nonneg_right ha (abs_nonneg _)
    _ = _ := by ring

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
