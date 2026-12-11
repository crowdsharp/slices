import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace SharpBounds

/-- Sharp real-axis upper bound `∑' n, (n + 1)^{-σ} ≤ 1 + C / (σ - 1)` for all real `σ > 1` (`C = 1` exact). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ σ : ℝ, 1 < σ →
    (∑' n : ℕ, (((n + 1 : ℕ) : ℝ) ^ σ)⁻¹) ≤ 1 + C / (σ - 1)

end SharpBounds

namespace SharpBounds
open MeasureTheory

theorem target_bound : target_pred (1 : ℝ) := by
  refine ⟨by norm_num, ?_⟩
  intro σ hσ
  let f : ℝ → ℝ := fun x => x ^ (-σ)
  have hr : -σ < -1 := by linarith
  have ha : AntitoneOn f (Set.Ici ((1 : ℕ) : ℝ)) := by
    intro a h₁ b _ hab
    exact Real.rpow_le_rpow_of_nonpos (by have : (1 : ℝ) ≤ a := h₁; linarith) hab (by linarith)
  have hsum := ha.tsum_comp_add_le_integral 1 (integrableOn_Ioi_rpow_of_lt hr (by norm_num))
    (fun x hx => Real.rpow_nonneg (by have : (1 : ℝ) < x := hx; linarith) _)
  have hR : (∫ x in Set.Ioi ((1 : ℕ) : ℝ), f x) = 1 / (σ - 1) := by
    change (∫ x in Set.Ioi (1 : ℝ), x ^ (-σ)) = _
    rw [integral_Ioi_rpow_of_lt hr (by norm_num), Real.one_rpow, show -σ + 1 = -(σ - 1) by ring]
    rw [div_neg, neg_div, neg_neg]
  rw [hR] at hsum
  have hs : Summable (fun n : ℕ => f ((n + 1 : ℕ) : ℝ)) :=
    (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr hr)
  have h0 := hs.tsum_eq_zero_add
  simp only [f, Nat.zero_add, Nat.cast_one, Real.one_rpow] at h0
  simp only [← Real.rpow_neg (Nat.cast_nonneg _)]
  rw [h0]
  simpa only [f, add_comm] using add_le_add_left hsum 1
end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
