import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under w1/w10-dp-chi2-ceiling-ratio-21-11/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Locked CrowdSharp Wave 10 Constant Specification (`w10-dp-chi2-ceiling-ratio-21-11` — Differential Privacy · Concentrated & χ² Composition):
    Pure Differential Privacy Exact χ²-Divergence Ceiling at e^ε = 21/11.
    Exact maximum Pearson χ²-divergence (e^ε − 1)(1 − e^{−ε}) = 100/231 between neighboring pure ε-DP output distributions at e^ε = 21/11, strictly tighter than naive pointwise (e^ε − 1)² = 100/121. -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ (n : ℕ) (p q : Fin n → ℝ),
    (∀ i : Fin n, 0 < p i ∧ 0 < q i ∧ (11 : ℝ) * p i ≤ (21 : ℝ) * q i ∧ (11 : ℝ) * q i ≤ (21 : ℝ) * p i) →
    (∑ i : Fin n, p i) = 1 →
    (∑ i : Fin n, q i) = 1 →
    (∑ i : Fin n, (p i - q i) ^ 2 / q i) ≤ C

theorem target_bound : target_pred (100/231) := by
  refine ⟨by norm_num, ?_⟩
  intro n p q h hp _
  calc
    _ ≤ ∑ i : Fin n, (100/231 : ℝ) * p i := by
      apply Finset.sum_le_sum
      intro i _
      obtain ⟨_, hq, hupper, hlower⟩ := h i
      apply (div_le_iff₀ hq).2
      have hProd := mul_nonneg (sub_nonneg.mpr hupper) (sub_nonneg.mpr hlower)
      nlinarith only [hProd]
    _ = _ := by rw [← Finset.mul_sum, hp, mul_one]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
