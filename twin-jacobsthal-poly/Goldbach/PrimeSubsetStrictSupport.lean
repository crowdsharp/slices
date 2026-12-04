import Goldbach.PrimeProductStrictCutoff
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Closed product cutoffs for the finite subset supports used by the J0 layers. -/
set_option Elab.async false
open scoped BigOperators
noncomputable section
namespace Goldbach
namespace ArithmeticSupports

theorem primeProduct_support_eq_empty_of_le {B : Finset ℕ} {W q : ℝ} {k : ℕ}
    (hq : 0 < q) (hB : ∀ p ∈ B, q ≤ (p : ℝ)) (hk : 2 ≤ k) (hcut : W ≤ q^k) :
    (B.powersetCard k).filter (fun D => (primeProduct D : ℝ) ≤ W) = ∅ := by
  apply Finset.eq_empty_iff_forall_not_mem.mpr
  intro D hD
  obtain ⟨hcard, hDW⟩ := Finset.mem_filter.mp hD
  obtain ⟨hsub, hc⟩ := Finset.mem_powersetCard.mp hcard
  have hp := primeProduct_gt_pow_of_two_le_card hq (fun p hp => hB p (hsub hp))
    (by omega : 2 ≤ D.card)
  rw [hc] at hp
  exact not_lt_of_ge (hDW.trans hcut) hp

theorem primeProduct_support_eq_empty_rpow {B : Finset ℕ} {q X : ℝ} {k : ℕ}
    (hq : 1 < q) (hB : ∀ p ∈ B, q ≤ (p : ℝ)) (hk : 2 ≤ k) (hX : X ≤ k) :
    (B.powersetCard k).filter (fun D => (primeProduct D : ℝ) ≤ q^X) = ∅ := by
  apply primeProduct_support_eq_empty_of_le (by linarith) hB hk
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le hq.le hX

theorem primeProduct_supported_sum_eq_zero {B : Finset ℕ} {W q : ℝ} {k : ℕ}
    (F : Finset ℕ → ℝ) (hq : 0 < q) (hB : ∀ p ∈ B, q ≤ (p : ℝ))
    (hk : 2 ≤ k) (hcut : W ≤ q^k) :
    (∑ D ∈ (B.powersetCard k).filter (fun D => (primeProduct D : ℝ) ≤ W), F D) = 0 := by
  rw [primeProduct_support_eq_empty_of_le hq hB hk hcut, Finset.sum_empty]

end ArithmeticSupports
end Goldbach
