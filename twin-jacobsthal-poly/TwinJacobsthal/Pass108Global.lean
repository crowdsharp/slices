import TwinJacobsthal.Pass108Arithmetic
namespace TwinJacobsthal.Pass108
open Goldbach Goldbach.LogDP Goldbach.ArithmeticSupports Pass107
noncomputable section

private theorem log_factorial_upper_linear {N : ℕ} (hN : 1≤N) :
    Real.log (N.factorial:ℝ)≤(N:ℝ)*Real.log N-N+Real.log N+1 := by
  induction N,hN using Nat.le_induction with
  | base => norm_num
  | succ N hN ih =>
    have hn : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
    have hn1 : (0:ℝ)<(N:ℝ)+1 := by linarith
    have hd := Real.one_sub_inv_le_log_of_pos (div_pos hn1 hn)
    rw [Real.log_div hn1.ne' hn.ne'] at hd
    have he : 1-(((N:ℝ)+1)/N)⁻¹=1/((N:ℝ)+1) := by field_simp
    rw [he] at hd
    have hm := (div_le_iff₀ hn1).mp hd
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      Real.log_mul hn1.ne' (by exact_mod_cast Nat.factorial_ne_zero N)]
    nlinarith

private theorem rough_log_sum {q : ℕ} (hq : 16≤q) :
    (∑ p ∈ roughPrimes q,Real.log (p:ℝ)/p)≤Real.log q := by
  let R := roughPrimes q
  let P := (q+1).primesBelow
  let w := fun p : ℕ => Real.log (p:ℝ)/p
  have hqR : (16:ℝ)≤q := by exact_mod_cast hq
  have qpos : (0:ℝ)<q := by linarith
  have hraw : (q:ℝ)*(∑ p ∈ P,w p)≤Real.log (q.factorial:ℝ)+(∑ p ∈ P,Real.log (p:ℝ)) := by
    rw [log_factorial_eq_prime_factorization,←Finset.sum_add_distrib,Finset.mul_sum]
    apply Finset.sum_le_sum; intro p hp
    have hpr := (Nat.mem_primesBelow.mp hp).2
    have h := mul_le_mul_of_nonneg_right (real_div_le_factorial_valuation_add_one q hpr)
      (Real.log_nonneg (by exact_mod_cast hpr.one_lt.le : (1:ℝ)≤p))
    dsimp [w]; convert h using 1 <;> ring
  have ns (p : ℕ) (h : p<5) : p∉R := fun hp => by have := (mem_roughPrimes.mp hp).2.1; omega
  have sub : insert 2 (insert 3 R) ⊆ P := by
    intro p h
    simp only [Finset.mem_insert] at h
    rcases h with rfl|rfl|h
    · exact Nat.mem_primesBelow.mpr ⟨by omega,by decide⟩
    · exact Nat.mem_primesBelow.mpr ⟨by omega,by decide⟩
    · have hh := mem_roughPrimes.mp h
      exact Nat.mem_primesBelow.mpr ⟨by omega,hh.2.2⟩
  have hsmall := Finset.sum_le_sum_of_subset_of_nonneg (f:=w) sub (fun p hp _ => div_nonneg
    (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primesBelow hp).one_lt.le)) (Nat.cast_nonneg _))
  rw [Finset.sum_insert (by simp [ns 2 (by decide)]),Finset.sum_insert (ns 3 (by decide))] at hsmall
  have v : Real.log q+1≤(3/10)*(q:ℝ) := by
    have h := Real.log_le_sub_one_of_pos (div_pos qpos (by norm_num : (0:ℝ)<16))
    rw [Real.log_div qpos.ne' (by norm_num),show (16:ℝ)=2^4 by norm_num,Real.log_pow] at h
    norm_num only [Nat.cast_ofNat] at h
    linarith only [h,Real.log_two_lt_d9,hqR]
  have t := prime_log_sum_le_log_four q
  change (∑ p ∈ P,Real.log (p:ℝ))≤(q:ℝ)*Real.log 4 at t
  rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow] at t
  norm_num only [Nat.cast_ofNat] at t
  have gap : 2*Real.log 2-1+3/10≤w 2+w 3 := by
    norm_num [w]; linarith only [Real.log_two_lt_d9,log_three_enclosure_pass34.1]
  have hmul := mul_le_mul_of_nonneg_left (show (∑ p ∈ R,w p)+(2*Real.log 2-1+3/10)≤∑ p ∈ P,w p by linarith only [hsmall,gap]) qpos.le
  change (∑ p ∈ R,w p)≤Real.log q
  apply le_of_mul_le_mul_left _ qpos
  linarith only [hmul,hraw,log_factorial_upper_linear (N:=q) (by omega),t,v]

/-- The rough-prime Bernoulli distribution has mean logarithmic time at most
two at every cutoff. Removing 2 and 3 supplies the margin in the factorial bound. -/
theorem mean_le_two_all {q : ℕ} (hq : 1<(q:ℝ)) : meanTime q≤2 := by
  by_cases h : 16≤q
  · have he : meanTime q=(2*∑ p ∈ roughPrimes q,Real.log (p:ℝ)/p)/Real.log q := by
      rw [meanTime,Finset.mul_sum,Finset.sum_div]
      apply Finset.sum_congr rfl; intro p _; unfold logTime; ring
    rw [he]; apply (div_le_iff₀ (Real.log_pos hq)).mpr
    linarith only [rough_log_sum h]
  · let A : Finset ℕ := {5,7,11,13}
    have sub : roughPrimes q ⊆ A := by
      intro p hp; obtain ⟨hh,hh',pr⟩ := mem_roughPrimes.mp hp
      have hlist : ∀ p ∈ Finset.range 16,5≤p → p.Prime → p∈A := by decide
      exact hlist p (Finset.mem_range.mpr (by omega)) hh' pr
    have e := Finset.sum_le_sum (s:=roughPrimes q) (f:=fun p => logTime q p*(2/(p:ℝ))) (g:=fun _ => (2/5:ℝ)) (fun p hp => by
      have hr : (5:ℝ)≤p := by exact_mod_cast (mem_roughPrimes.mp hp).2.1
      have hl := Real.log_le_log (by linarith : 0<(p:ℝ)) (show (p:ℝ)≤q by exact_mod_cast (mem_roughPrimes.mp hp).1.le)
      have ht : logTime q p≤1 := (div_le_one (Real.log_pos hq)).mpr hl
      calc _ ≤ 1*(2/(p:ℝ)) := mul_le_mul_of_nonneg_right ht (by positivity)
           _ ≤ _ := by rw [one_mul]; exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hr)
    have ec := (Finset.card_le_card sub).trans (show A.card≤4 by decide)
    have er : ((roughPrimes q).card:ℝ)≤4 := by exact_mod_cast ec
    simp only [Finset.sum_const,nsmul_eq_mul] at e
    change (∑ p ∈ roughPrimes q,logTime q p*(2/(p:ℝ)))≤2; linarith only [e,er]

theorem tail_two_all {q : ℕ} (hq : 1<(q:ℝ)) (x : ℝ) :
    x*(1-arithmetic q x)≤2*(1-arithmetic q (x-1)) := by
  have hp (p : ℕ) (h : p∈roughPrimes q) : 3≤p := by have := (mem_roughPrimes.mp h).2.1; omega
  exact (arithmetic_tail hq x).trans (mul_le_mul_of_nonneg_right (mean_le_two_all hq)
    (sub_nonneg.mpr (normalizedJ_bounds hp _).2))

end
end TwinJacobsthal.Pass108
