import Goldbach.J0ClosedCubicTruncation
import Goldbach.NormalizedJ

/-! Transfer exact inclusive cofactor sums to finite prime removal without
importing numerical coefficient certificates. The prime coverage is explicit. -/
set_option Elab.async false
open scoped BigOperators
noncomputable section
namespace Goldbach
namespace ArithmeticSupports

theorem J_cofactor_eq_J0Inclusive_of_cover {T D : Finset ℕ} {W : ℝ}
    (hT : ∀ p ∈ T, p.Prime ∧ 5 ≤ p) (hD : D ⊆ T) (hW : 0 ≤ W)
    (hcover : ∀ p : ℕ, p.Prime → 5 ≤ p → (p : ℝ) ≤ W → p ∈ T) :
    J T (W/(primeProduct D : ℝ)) = J0Inclusive (W/(primeProduct D : ℝ)) := by
  have hd1 : (1 : ℝ) ≤ primeProduct D := by
    exact_mod_cast primeProduct_pos (fun p hp => (hT p (hD hp)).1)
  have hco : W/(primeProduct D : ℝ) ≤ W := div_le_self hW hd1
  apply J_eq_J0Inclusive_of_cover hT (div_nonneg hW (by linarith))
  intro p hp h5 hpW
  exact hcover p hp h5 (hpW.trans hco)

theorem unrestrictedIE_eq_signed_J0_of_cover {T B : Finset ℕ} {W : ℝ}
    (hT : ∀ p ∈ T, p.Prime ∧ 5 ≤ p) (hB : B ⊆ T) (hW : 0 ≤ W)
    (hcover : ∀ p : ℕ, p.Prime → 5 ≤ p → (p : ℝ) ≤ W → p ∈ T) :
    LogDP.unrestrictedIE T B LogDP.jWeight W =
      ∑ D ∈ B.powerset,
        (-1 : ℝ)^D.card*(∏ p ∈ D, LogDP.jWeight p)*J0Inclusive (W/(primeProduct D : ℝ)) := by
  unfold LogDP.unrestrictedIE
  apply Finset.sum_congr rfl
  intro D hD
  have he := J_cofactor_eq_J0Inclusive_of_cover hT
    ((Finset.mem_powerset.mp hD).trans hB) hW hcover
  rw [← he]
  simp only [LogDP.jWeight, J,
    supportSum_eq_divisorSum (fun p hp => (hT p hp).1), primeProduct, Nat.cast_prod]
  rfl

theorem normalizedJ_sdiff_signed_J0_square_identity {T B : Finset ℕ} {W q : ℝ}
    (hT : ∀ p ∈ T, p.Prime ∧ 5 ≤ p) (hB : B ⊆ T) (hW : 0 ≤ W)
    (hq : 1 ≤ q) (hBq : ∀ p ∈ B, q ≤ (p : ℝ)) (hcut : W < q^4)
    (hcover : ∀ p : ℕ, p.Prime → 5 ≤ p → (p : ℝ) ≤ W → p ∈ T) :
    LogDP.normalizedJ (T \ B) W =
      LogDP.sieveDensity (T \ B)*
        (∑ D ∈ B.powerset,
          (-1 : ℝ)^D.card*(∏ p ∈ D, LogDP.jWeight p)*J0Inclusive (W/(primeProduct D : ℝ))) +
      ∑ p ∈ B, (LogDP.jWeight p)^2*LogDP.normalizedJ (T \ B) (W/(p : ℝ)^2) := by
  have he := LogDP.unrestrictedIE_below_fourth hB
    (fun p hp => by have := (hT p hp).2; omega) hq hBq hcut LogDP.jWeight
  rw [unrestrictedIE_eq_signed_J0_of_cover hT hB hW hcover] at he
  have hm := congrArg (fun x : ℝ => LogDP.sieveDensity (T \ B)*x) he
  dsimp only at hm
  unfold LogDP.normalizedJ
  rw [mul_sub] at hm
  have hs : LogDP.sieveDensity (T \ B)*(∑ p ∈ B,
      (LogDP.jWeight p)^2*LogDP.supportSum (T \ B) LogDP.jWeight (W/(p : ℝ)^2)) =
      ∑ p ∈ B, (LogDP.jWeight p)^2*
        (LogDP.sieveDensity (T \ B)*LogDP.supportSum (T \ B) LogDP.jWeight (W/(p : ℝ)^2)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p hp
    ring
  rw [hs] at hm
  linarith

theorem normalizedJ_sdiff_ge_signed_J0_below_fourth {T B : Finset ℕ} {W q : ℝ}
    (hT : ∀ p ∈ T, p.Prime ∧ 5 ≤ p) (hB : B ⊆ T) (hW : 0 ≤ W)
    (hq : 1 ≤ q) (hBq : ∀ p ∈ B, q ≤ (p : ℝ)) (hcut : W < q^4)
    (hcover : ∀ p : ℕ, p.Prime → 5 ≤ p → (p : ℝ) ≤ W → p ∈ T) :
    LogDP.sieveDensity (T \ B)*
      (∑ D ∈ B.powerset,
        (-1 : ℝ)^D.card*(∏ p ∈ D, LogDP.jWeight p)*J0Inclusive (W/(primeProduct D : ℝ))) ≤
      LogDP.normalizedJ (T \ B) W := by
  rw [normalizedJ_sdiff_signed_J0_square_identity hT hB hW hq hBq hcut hcover]
  apply le_add_of_nonneg_right
  apply Finset.sum_nonneg
  intro p hp
  exact mul_nonneg (sq_nonneg _) ((LogDP.normalizedJ_bounds
    (fun r hr => by have := (hT r (Finset.mem_sdiff.mp hr).1).2; omega) _).1)

end ArithmeticSupports
end Goldbach
