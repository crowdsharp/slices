import Goldbach.PrimeSubsetStrictSupport
import Goldbach.J0ContourBridge

/-! Closed-cutoff vanishing for the actual inclusive J0 cofactor sums.
These statements use the actual J0Inclusive function, not its numerical envelope. -/
set_option Elab.async false
open scoped BigOperators
noncomputable section
namespace Goldbach
namespace ArithmeticSupports

theorem J0Inclusive_cofactor_zero_of_le {D : Finset ℕ} {W q : ℝ}
    (hq : 0 < q) (hD : ∀ p ∈ D, q ≤ (p : ℝ)) (hcard : 2 ≤ D.card)
    (hcut : W ≤ q^D.card) :
    J0Inclusive (W/(primeProduct D : ℝ)) = 0 := by
  have hp := primeProduct_gt_pow_of_two_le_card hq hD hcard
  have hprod : (0 : ℝ) < primeProduct D := (pow_pos hq _).trans hp
  have hco : W/(primeProduct D : ℝ) < 1 := (div_lt_one hprod).mpr (hcut.trans_lt hp)
  have hf : ⌊W/(primeProduct D : ℝ)⌋₊ = 0 := Nat.floor_eq_zero.mpr hco
  simp [J0Inclusive, hf]

theorem J0Inclusive_weighted_layer_zero_of_le {B : Finset ℕ} {W q : ℝ} {k : ℕ}
    (w : Finset ℕ → ℝ) (hq : 0 < q) (hB : ∀ p ∈ B, q ≤ (p : ℝ))
    (hk : 2 ≤ k) (hcut : W ≤ q^k) :
    (∑ D ∈ B.powersetCard k, w D*J0Inclusive (W/(primeProduct D : ℝ))) = 0 := by
  apply Finset.sum_eq_zero
  intro D hD
  obtain ⟨hsub, hc⟩ := Finset.mem_powersetCard.mp hD
  rw [J0Inclusive_cofactor_zero_of_le hq (fun p hp => hB p (hsub hp))
    (by omega) (by simpa only [hc] using hcut), mul_zero]

theorem J0Inclusive_weighted_layer_zero_rpow {B : Finset ℕ} {q X : ℝ} {k : ℕ}
    (w : Finset ℕ → ℝ) (hq : 1 < q) (hB : ∀ p ∈ B, q ≤ (p : ℝ))
    (hk : 2 ≤ k) (hX : X ≤ k) :
    (∑ D ∈ B.powersetCard k, w D*J0Inclusive (q^X/(primeProduct D : ℝ))) = 0 := by
  apply J0Inclusive_weighted_layer_zero_of_le w (by linarith) hB hk
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le hq.le hX

/-- Exact finite-depth reduction, including the equality cutoff W=q^k. -/
theorem J0Inclusive_weighted_powerset_truncate {B : Finset ℕ} {W q : ℝ} {k : ℕ}
    (w : Finset ℕ → ℝ) (hq : 1 ≤ q) (hB : ∀ p ∈ B, q ≤ (p : ℝ))
    (hk : 2 ≤ k) (hcut : W ≤ q^k) :
    (∑ D ∈ B.powerset, w D*J0Inclusive (W/(primeProduct D : ℝ))) =
      ∑ D ∈ B.powerset.filter (fun D => D.card < k),
        w D*J0Inclusive (W/(primeProduct D : ℝ)) := by
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro D hD hnD
  have hsub := Finset.mem_powerset.mp hD
  have hcard : k ≤ D.card := by
    by_contra h
    exact hnD (Finset.mem_filter.mpr ⟨hD, by omega⟩)
  have hp : q^k ≤ q^D.card := pow_le_pow_right₀ hq hcard
  rw [J0Inclusive_cofactor_zero_of_le (by linarith) (fun p hp => hB p (hsub hp))
    (by omega) (hcut.trans hp), mul_zero]

end ArithmeticSupports
end Goldbach
