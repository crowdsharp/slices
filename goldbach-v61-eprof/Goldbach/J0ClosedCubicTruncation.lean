import Goldbach.J0StrictCofactorCutoff
import Goldbach.SquareTruncation

/-! Exact signed J0 cofactor expansion through the closed cubic cutoff.
No reciprocal-prime estimate or numerical envelope is assumed. -/
set_option Elab.async false
open scoped BigOperators
noncomputable section
namespace Goldbach
namespace ArithmeticSupports

theorem J0Inclusive_first_order_eq_low_layers (B : Finset ℕ) (a : ℕ → ℝ) (W : ℝ) :
    J0Inclusive W - ∑ p ∈ B, a p*J0Inclusive (W/p) =
      ∑ D ∈ B.powerset.filter (fun D => D.card ≤ 1),
        (-1 : ℝ)^D.card*(∏ p ∈ D, a p)*J0Inclusive (W/(primeProduct D : ℝ)) := by
  rw [LogDP.powerset_le_one, Finset.sum_insert (by simp), Finset.sum_image]
  · simp only [Finset.card_empty, pow_zero, Finset.card_singleton, pow_one,
      Finset.prod_empty, Finset.prod_singleton, primeProduct, Nat.cast_one,
      Nat.cast_prod, div_one, one_mul, neg_one_mul, neg_mul, Finset.sum_neg_distrib]
    rfl
  · intro x _ y _ hxy
    simpa only [Finset.singleton_inj] using hxy

theorem J0Inclusive_signed_sum_closed_cubic {B : Finset ℕ} {W q : ℝ}
    (a : ℕ → ℝ) (hq : 1 ≤ q) (hB : ∀ p ∈ B, q ≤ (p : ℝ)) (hcut : W ≤ q^3) :
    (∑ D ∈ B.powerset,
      (-1 : ℝ)^D.card*(∏ p ∈ D, a p)*J0Inclusive (W/(primeProduct D : ℝ))) =
    J0Inclusive W - (∑ p ∈ B, a p*J0Inclusive (W/p)) +
      ∑ D ∈ B.powerset.filter (fun D => D.card = 2),
        (∏ p ∈ D, a p)*J0Inclusive (W/(primeProduct D : ℝ)) := by
  rw [J0Inclusive_weighted_powerset_truncate _ hq hB (by norm_num : 2 ≤ (3 : ℕ)) hcut]
  rw [← Finset.sum_filter_add_sum_filter_not
    (B.powerset.filter (fun D => D.card < 3)) (fun D => D.card ≤ 1)]
  have hlo : (B.powerset.filter (fun D => D.card < 3)).filter (fun D => D.card ≤ 1) =
      B.powerset.filter (fun D => D.card ≤ 1) := by
    ext D
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨hD, _⟩, h1⟩
      exact ⟨hD, h1⟩
    · rintro ⟨hD, h1⟩
      exact ⟨⟨hD, by omega⟩, h1⟩
  have hpair : (B.powerset.filter (fun D => D.card < 3)).filter (fun D => ¬ D.card ≤ 1) =
      B.powerset.filter (fun D => D.card = 2) := by
    ext D
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨hD, h3⟩, h1⟩
      exact ⟨hD, by omega⟩
    · rintro ⟨hD, h2⟩
      exact ⟨⟨hD, by omega⟩, by omega⟩
  rw [hlo, hpair, ← J0Inclusive_first_order_eq_low_layers]
  congr 1
  apply Finset.sum_congr rfl
  intro D hD
  rw [(Finset.mem_filter.mp hD).2]
  ring

theorem J0Inclusive_first_order_le_signed_sum_closed_cubic {B : Finset ℕ} {W q : ℝ}
    {a : ℕ → ℝ} (ha : ∀ p ∈ B, 0 ≤ a p) (hq : 1 ≤ q)
    (hB : ∀ p ∈ B, q ≤ (p : ℝ)) (hcut : W ≤ q^3) :
    J0Inclusive W - (∑ p ∈ B, a p*J0Inclusive (W/p)) ≤
      ∑ D ∈ B.powerset,
        (-1 : ℝ)^D.card*(∏ p ∈ D, a p)*J0Inclusive (W/(primeProduct D : ℝ)) := by
  rw [J0Inclusive_signed_sum_closed_cubic a hq hB hcut]
  apply le_add_of_nonneg_right
  apply Finset.sum_nonneg
  intro D hD
  have hsub := Finset.mem_powerset.mp (Finset.mem_filter.mp hD).1
  exact mul_nonneg (Finset.prod_nonneg (fun p hp => ha p (hsub hp))) (J0Inclusive_nonneg _)

theorem J0Inclusive_first_order_le_signed_sum_through_three {B : Finset ℕ} {q X : ℝ}
    {a : ℕ → ℝ} (ha : ∀ p ∈ B, 0 ≤ a p) (hq : 1 ≤ q)
    (hB : ∀ p ∈ B, q ≤ (p : ℝ)) (hX : X ≤ 3) :
    J0Inclusive (q^X) - (∑ p ∈ B, a p*J0Inclusive (q^X/p)) ≤
      ∑ D ∈ B.powerset,
        (-1 : ℝ)^D.card*(∏ p ∈ D, a p)*J0Inclusive (q^X/(primeProduct D : ℝ)) := by
  apply J0Inclusive_first_order_le_signed_sum_closed_cubic ha hq hB
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le hq hX

end ArithmeticSupports
end Goldbach
