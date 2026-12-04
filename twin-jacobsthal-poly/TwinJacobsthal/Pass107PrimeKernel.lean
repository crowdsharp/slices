import TwinJacobsthal.Pass107SizeBias
import TwinJacobsthal.Pass102Variance

namespace TwinJacobsthal.Pass107
open Goldbach Goldbach.LogDP Goldbach.ArithmeticSupports
noncomputable section

def logTime (q : ℝ) (p : ℕ) := Real.log p/Real.log q
def clipped (v : ℝ) := min 1 (max v 0)

private theorem rough_mean {n : ℕ} (hn : 1≤n) :
    2*Real.log n-53/10 ≤ Pass102.mean (roughPrimes n) ∧
    Pass102.mean (roughPrimes n) ≤ 2*Real.log n+4 := by
  constructor
  · by_cases h : 5≤n
    · exact Pass102.rough_mean_lower h
    have hr : (n:ℝ)≤4 := by exact_mod_cast (show n≤4 by omega)
    have hl := Real.log_le_log (by exact_mod_cast (show 0<n by omega)) hr
    rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow] at hl
    have hm : 0≤Pass102.mean (roughPrimes n) := Finset.sum_nonneg (fun p hp => mul_nonneg
      (by positivity) (Real.log_nonneg (by exact_mod_cast (show 1≤p by have := (mem_roughPrimes.mp hp).2.1; omega))))
    norm_num only [Nat.cast_ofNat] at hl
    linarith only [hl,hm,Real.log_two_lt_d9]
  · have hsub : roughPrimes n ⊆ (n+1).primesBelow := by
      intro p hp
      obtain ⟨hh,_,hpr⟩ := mem_roughPrimes.mp hp
      exact Nat.mem_primesBelow.mpr ⟨by omega,hpr⟩
    have h := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun p : ℕ => Real.log (p:ℝ)/p) hsub
      (fun p hp _ => div_nonneg (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primesBelow hp).one_lt.le)) (Nat.cast_nonneg _))
    have he : Pass102.mean (roughPrimes n)=2*∑ p ∈ roughPrimes n,Real.log (p:ℝ)/p := by
      rw [Pass102.mean,Finset.mul_sum]; apply Finset.sum_congr rfl; intro p _; ring
    rw [he]
    linarith only [h,(abs_le.mp (prime_log_div_sum_abs_error hn)).2]

private theorem prefix_exact {q : ℕ} (hq : 1<(q:ℝ)) {y : ℝ} (hy : 0≤y) :
    prefixMean (roughPrimes q) (logTime q) y =
      Pass102.mean (roughPrimes (min q (⌊(q:ℝ)^y⌋₊+1)))/Real.log q := by
  let W := (q:ℝ)^y
  have hW : 0<W := Real.rpow_pos_of_pos (by linarith) _
  have hL := Real.log_pos hq
  have H (p : ℕ) (hp : p∈roughPrimes q) : logTime q p≤y ↔ p≤⌊W⌋₊ := by
    have hp0 : 0<(p:ℝ) := by exact_mod_cast (Nat.prime_of_mem_primesBelow (show p∈q.primesBelow from
      Nat.mem_primesBelow.mpr ⟨(mem_roughPrimes.mp hp).1,(mem_roughPrimes.mp hp).2.2⟩)).pos
    rw [logTime,div_le_iff₀ hL,←Real.log_rpow (by linarith : 0<(q:ℝ)),Real.log_le_log_iff hp0 hW,
      Nat.le_floor_iff hW.le]
  have he : (roughPrimes q).filter (fun p => logTime q p≤y) = roughPrimes (min q (⌊W⌋₊+1)) := by
    ext p
    simp only [Finset.mem_filter,mem_roughPrimes,lt_min_iff]
    constructor
    · rintro ⟨⟨hp,h5,hr⟩,h⟩
      have := (H p (mem_roughPrimes.mpr ⟨hp,h5,hr⟩)).mp h
      exact ⟨⟨hp,by omega⟩,h5,hr⟩
    · rintro ⟨⟨hp,hp'⟩,h5,hr⟩
      exact ⟨⟨hp,h5,hr⟩,(H p (mem_roughPrimes.mpr ⟨hp,h5,hr⟩)).mpr (by omega)⟩
  unfold prefixMean cut
  simp only [mul_ite,mul_one,mul_zero,←Finset.sum_filter,he,Pass102.mean,Finset.sum_div,W]
  apply Finset.sum_congr rfl; intro p _; unfold logTime; ring

theorem prefix_error {q : ℕ} (hq : 1<(q:ℝ)) (y : ℝ) :
    -(53/10)/Real.log q ≤ prefixMean (roughPrimes q) (logTime q) y - 2*clipped y ∧
    prefixMean (roughPrimes q) (logTime q) y - 2*clipped y ≤ 6/Real.log q := by
  have hq0 : 0<(q:ℝ) := by linarith
  have hqN : 1≤q := by exact_mod_cast hq.le
  have hL := Real.log_pos hq
  have divide (m A : ℝ) (lo : 2*A*Real.log q-53/10≤m) (hi : m≤2*A*Real.log q+6) :
      -(53/10)/Real.log q≤m/Real.log q-2*A ∧ m/Real.log q-2*A≤6/Real.log q := by
    rw [show m/Real.log q-2*A=(m-2*A*Real.log q)/Real.log q by field_simp <;> ring]
    constructor <;> apply div_le_div_of_nonneg_right _ hL.le <;> linarith only [lo,hi]
  by_cases hy : y<0
  · have hzero : prefixMean (roughPrimes q) (logTime q) y=0 := by
      apply Finset.sum_eq_zero; intro p hp
      have hp1 : (1:ℝ)≤p := by exact_mod_cast (show 1≤p by have := (mem_roughPrimes.mp hp).2.1; omega)
      have h : 0≤logTime q p := div_nonneg (Real.log_nonneg hp1) hL.le
      simp [cut,show ¬logTime q p≤y by linarith]
    rw [hzero]; simp only [clipped,max_eq_right hy.le,min_eq_right (by norm_num : (0:ℝ)≤1),mul_zero,sub_zero]
    exact ⟨div_nonpos_of_nonpos_of_nonneg (by norm_num) hL.le,by positivity⟩
  have hy0 := le_of_not_gt hy
  rw [prefix_exact hq hy0]
  by_cases hy1 : 1≤y
  · have hW : (q:ℝ)≤(q:ℝ)^y := by simpa using Real.rpow_le_rpow_of_exponent_le hq.le hy1
    have hf : q≤⌊(q:ℝ)^y⌋₊ := Nat.le_floor hW
    rw [min_eq_left (show q≤⌊(q:ℝ)^y⌋₊+1 by omega)]
    simp only [clipped,max_eq_left hy0,min_eq_left hy1]
    have h := rough_mean hqN
    simpa only [mul_one] using divide _ 1 (by linarith only [h.1]) (by linarith only [h.2])
  let W := (q:ℝ)^y
  let n := min q (⌊W⌋₊+1)
  have W1 : 1≤W := Real.one_le_rpow hq.le hy0
  have Wq : W≤q := by simpa using Real.rpow_le_rpow_of_exponent_le hq.le (le_of_not_ge hy1)
  have R : W≤(n:ℝ) := by dsimp [n]; push_cast; exact le_min Wq (mod_cast (Nat.lt_floor_add_one W).le)
  have n1 : 1≤n := by exact_mod_cast W1.trans R
  have U : (n:ℝ)≤2*W := by
    have h : n≤⌊W⌋₊+1 := min_le_right .. 
    have h' : (n:ℝ)≤(⌊W⌋₊:ℝ)+1 := by exact_mod_cast h
    linarith only [h',Nat.floor_le (by linarith : 0≤W),W1]
  have hl := Real.log_le_log (by linarith : 0<W) R
  have hu := Real.log_le_log (by linarith : 0<(n:ℝ)) U
  rw [Real.log_mul (by norm_num) (by linarith : W≠0)] at hu
  have e : Real.log W=y*Real.log q := Real.log_rpow hq0 _
  rw [e] at hl hu
  have h := rough_mean n1
  simp only [clipped,max_eq_left hy0,min_eq_right (le_of_not_ge hy1)]
  change _ ≤ Pass102.mean (roughPrimes n)/Real.log q-2*y ∧ _ ≤ _
  exact divide _ y (by linarith only [h.1,hl]) (by linarith only [h.2,hu,Real.log_two_lt_d9])

end
end TwinJacobsthal.Pass107
