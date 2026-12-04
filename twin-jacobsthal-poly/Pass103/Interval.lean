import Pass103.Analytic
import Pass102.Selberg

namespace Subcubic.Pass103
open Wheel210 Oppermann

theorem selberg_interval {A B z W T R V : ℝ} (hA : 0≤A) (hab : A<B)
    (hw : 1≤W) (hR : 0<R) (hT : 0<T)
    (hu : selbergUpsilon W ≤ V*W)
    (hcharge : (35*106/64)*V^2*W^2 ≤ R*(B-A))
    (hfit : T+R ≤ (35/8)*selbergDenominator W z) :
    ((siftedSet (openInterval 210 A B) z).card:ℝ)*T ≤ B-A := by
  let J := selbergDenominator W z
  let K : ℝ := (35/8)*J
  let U := selbergUpsilon W
  change T+R ≤ K at hfit
  have hKR : R<K := by linarith only [hfit,hT]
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
  exact (mul_le_mul_of_nonneg_left (by linarith only [hfit] : T≤K-R) (Nat.cast_nonneg _)).trans hm.le

end Subcubic.Pass103
