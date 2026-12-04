import TwinJacobsthal.Pass105Theta
namespace TwinJacobsthal.Pass109
open scoped BigOperators
open TwinJacobsthal.Pass100
noncomputable section

private theorem small_power_budget {N : ℕ} (hN : 1000000000000≤N) :
    ((N.sqrt:ℝ)+1)*Real.log N≤(N:ℝ)/10000 := by
  let s := N.sqrt
  have hsN : 1000000≤s := Nat.le_sqrt.mpr hN
  have hs : (1000000:ℝ)≤s := by exact_mod_cast hsN
  have h0 : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hsq : (s:ℝ)^2≤N := by exact_mod_cast Nat.sqrt_le' N
  have hu : (N:ℝ)≤((s:ℝ)+1)^2 := by
    exact_mod_cast (show N≤(s+1)^2 by have := Nat.lt_succ_sqrt N; dsimp [s]; nlinarith)
  have hlog := Real.log_le_log h0 hu
  rw [Real.log_pow] at hlog
  have h := Real.log_le_sub_one_of_pos (div_pos (show 0<(s:ℝ)+1 by positivity) (by norm_num : (0:ℝ)<1000000))
  rw [Real.log_div (by positivity) (by norm_num)] at h
  have hl := Real.log_le_log (by norm_num : (0:ℝ)<1000000) (by norm_num : (1000000:ℝ)≤2^20)
  rw [Real.log_pow] at hl
  norm_num only [Nat.cast_ofNat] at hlog hl
  have hn : Real.log N≤(s:ℝ)/20000 := by linarith only [hlog,h,hl,hs,Real.log_two_lt_d9]
  have hm := mul_le_mul_of_nonneg_left hn (show 0≤(s:ℝ)+1 by positivity)
  have hz := mul_nonneg (show 0≤(s:ℝ)-1 by linarith) (Nat.cast_nonneg (α:=ℝ) s)
  change ((s:ℝ)+1)*Real.log N≤_
  nlinarith only [hm,hsq,hz]

theorem psi_upper {N : ℕ} (hN : 1000000000000≤N) :
    (∑ p ∈ (N+1).primesBelow,(Nat.log p N:ℝ)*Real.log p) ≤ primeLogBefore (N+1)+(N:ℝ)/10000 := by
  let P := (N+1).primesBelow
  have hn : N≠0 := by omega
  have hpos : (0:ℝ)≤Real.log N := Real.log_nonneg (by exact_mod_cast (show 1≤N by omega))
  have hp (p : ℕ) (h : p∈P) : (Nat.log p N:ℝ)*Real.log p ≤ Real.log p+(if p≤N.sqrt then Real.log N else 0) := by
    have pr := Nat.prime_of_mem_primesBelow h
    have hpR : (0:ℝ)<p := by exact_mod_cast pr.pos
    have hl := Real.log_nonneg (show (1:ℝ)≤p by exact_mod_cast pr.one_lt.le)
    split_ifs with small
    · have e := Real.log_le_log (pow_pos hpR _) (show (p:ℝ)^(Nat.log p N)≤N by exact_mod_cast Nat.pow_log_le_self p hn)
      rw [Real.log_pow] at e; linarith only [e,hl]
    · have e := Nat.log_lt_of_lt_pow hn (Nat.sqrt_lt'.mp (lt_of_not_ge small) : N<p^2)
      have he : (Nat.log p N:ℝ)≤1 := by exact_mod_cast (show Nat.log p N≤1 by omega)
      linarith only [mul_le_mul_of_nonneg_right he hl]
  have H := Finset.sum_le_sum hp
  rw [Finset.sum_add_distrib,←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul] at H
  have sub : P.filter (fun p => p≤N.sqrt) ⊆ Finset.range (N.sqrt+1) :=
    fun p h => Finset.mem_range.mpr (by have := (Finset.mem_filter.mp h).2; omega)
  have e := Finset.card_le_card sub
  rw [Finset.card_range] at e
  have er : ((P.filter (fun p => p≤N.sqrt)).card:ℝ) ≤ (N.sqrt:ℝ)+1 := by exact_mod_cast e
  change (∑ p ∈ P,_)≤(∑ p ∈ P,Real.log (p:ℝ))+_
  linarith only [H,mul_le_mul_of_nonneg_right er hpos,small_power_budget hN]

end
end TwinJacobsthal.Pass109
