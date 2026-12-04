import Pass72LogFinite
import Pass72Partial
import Pass72Terminal
import Pass75Rows

namespace TwinBrunSieve.Certificate90Curve
open Certificate72

theorem block_loss {a b k u : ℕ} (ha : 5≤a) (hg : 2^18+a≤b) (hk : b≤2^k)
    (hu : 2*(b-a)*8*(7*k)^2*10^12 ≤ u*(14*10^2*(a-1)^2)) :
    manuscriptS2Partial a - manuscriptS2Partial b ≤ (u:ℝ)/10^12 := by
  have hab : a≤b := by omega
  have ha1 : 0<(a:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1<a by omega))
  have hlg : (12:ℝ) ≤ Real.log ((b:ℝ)-a) := by
    have hh : (2:ℝ)^18 ≤ (b:ℝ)-a := by
      have h := Nat.cast_le (α:=ℝ).mpr hg
      push_cast at h
      linarith only [h]
    have h := Real.log_le_log (by positivity : (0:ℝ)<2^18) hh
    rw [Real.log_pow] at h
    norm_num at h
    linarith only [h,Real.log_two_gt_d9]
  have hc := primeBlock_card_rational_bt (N:=a) (M:=b) (L:=12) (by omega) (by norm_num) (by simpa using hlg)
  have hc' : ((primeBlock a b).card:ℝ) ≤ 2*((b:ℝ)-a)/14 := by
    norm_num [rationalBtCount] at hc
    have hba : (a:ℝ)≤b := by exact_mod_cast hab
    linarith only [hc,hba]
  have hlog : Real.log (b:ℝ) ≤ (7*(k:ℝ))/10 := by
    have h := Real.log_le_log (by exact_mod_cast (show 0<b by omega) : 0<(b:ℝ)) (by exact_mod_cast hk : (b:ℝ)≤2^k)
    rw [Real.log_pow] at h
    have hl := mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le (Nat.cast_nonneg k : 0≤(k:ℝ))
    linarith only [h,hl,Nat.cast_nonneg (α:=ℝ) k]
  let U : ℝ := 8*(7*(k:ℝ)/10)^2/((a:ℝ)-1)^2
  have hsum : (∑ p ∈ primeBlock a b, -largePrimeCurvatureTerm p) ≤ ((primeBlock a b).card:ℝ)*U := by
    calc
      _ ≤ ∑ _p ∈ primeBlock a b, U := by
        apply Finset.sum_le_sum
        intro p hp
        obtain ⟨hpa,hpb,_⟩ := mem_primeBlock.mp hp
        have hp5 : 5≤p := by omega
        have hl := (Real.log_le_log (by exact_mod_cast (show 0<p by omega) : 0<(p:ℝ)) (by exact_mod_cast hpb : (p:ℝ)≤b)).trans hlog
        have h := (term_caps ha hpa.le (Real.log_natCast_nonneg p) hl).2
        simpa only [largePrimeCurvatureTerm,if_pos hp5,curvature,neg_div,neg_mul,neg_neg,U] using h
      _ = _ := by simp
  rw [manuscriptS2Partial_add_block hab,← sub_sub,sub_self,zero_sub,← Finset.sum_neg_distrib]
  apply hsum.trans
  apply (mul_le_mul_of_nonneg_right hc' (by dsimp [U]; positivity)).trans
  have h := Nat.cast_le (α:=ℝ).mpr hu
  push_cast [Nat.cast_sub hab,Nat.cast_sub (show 1≤a by omega)] at h
  dsimp [U]
  rw [← mul_div_assoc,div_le_iff₀ (sq_pos_of_pos ha1)]
  nlinarith only [h]
end TwinBrunSieve.Certificate90Curve
