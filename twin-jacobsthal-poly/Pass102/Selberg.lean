import Pass102.Harmonic
import Subcubic.Wheel210DenominatorBounds
import Subcubic.Wheel210UpsilonBound
import Pass99.QuotientWheel

namespace Subcubic.Pass102
open Wheel210 Oppermann

theorem upsilon_million {W : ℝ} (h : 10^6≤W) : selbergUpsilon W ≤ (247/1000)*W := by
  have hw : 0≤W := by linarith
  have hs := Real.sq_sqrt hw
  have hn := Real.sqrt_nonneg W
  have hmin : 1000 ≤ Real.sqrt W := by nlinarith
  have hh := mul_le_mul_of_nonneg_right hmin hn
  nlinarith only [wheelUpsilon_explicit_majorant hw,hs,hh,hw]

/-- A cutoff below the sifting level incurs no large-prime subtraction.
The remainder charge is scaled to the actual length of the interval. -/
theorem selberg_interval {A B z W T R C V : ℝ} (hA : 0≤A) (hab : A<B)
    (hw : 15≤W) (hz : W<z) (hR : 0<R) (hT : 0<T)
    (hu : selbergUpsilon W ≤ V*W)
    (hcharge : (35*106/64)*V^2*W^2 ≤ R*(B-A))
    (hfit : T+R ≤ Real.log W+C)
    (hC : C=117/50 ∨ (121≤W ∧ C=249/100) ∨ (10^6≤W ∧ C=2533/1000)) :
    ((siftedSet (openInterval 210 A B) z).card:ℝ)*T ≤ B-A := by
  let J := selbergDenominator W z
  let K : ℝ := (35/8)*J
  let U := selbergUpsilon W
  have hl : Real.log W+C < K := by
    rcases hC with rfl | ⟨h,rfl⟩ | ⟨h,rfl⟩
    · exact selbergDenominator_lower_234_of_lt hw hz
    · exact selbergDenominator_lower_249_of_lt h hz
    · exact denominator_2533 h hz
  have hKR : R<K := by linarith only [hl,hfit,hT]
  have hK : 0<K := hR.trans hKR
  have hz0 := selbergUpsilon_nonneg W
  have hs : U^2 ≤ V^2*W^2 := by
    dsimp [U]
    have hh := mul_self_le_mul_self hz0 hu
    nlinarith only [hh]
  have herr : (35*106/64)*U^2≤R*(B-A) := by linarith only [hs,hcharge]
  have hmain := open_interval_selberg_upper (z := z) hA hab (show 1≤W by linarith only [hw])
  rw [scaled_selberg_identity] at hmain
  change _ ≤ (B-A)/K+(35*106/64)*(U/K)^2 at hmain
  have hdiv := (div_le_div_iff_of_pos_right (sq_pos_of_pos hK)).mpr herr
  have hpre : ((siftedSet (openInterval 210 A B) z).card:ℝ) ≤ (B-A)/K*(1+R/K) := by
    apply hmain.trans
    convert add_le_add_left hdiv ((B-A)/K) using 1 <;> ring
  have hfinal := hpre.trans_lt (selberg_error_absorption (sub_pos.mpr hab) hR hKR)
  have hm := (lt_div_iff₀ (sub_pos.mpr hKR)).mp hfinal
  exact (mul_le_mul_of_nonneg_left (by linarith only [hl,hfit] : T≤K-R) (Nat.cast_nonneg _)).trans hm.le

end Subcubic.Pass102
