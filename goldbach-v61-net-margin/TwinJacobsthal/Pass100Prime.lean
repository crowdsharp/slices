import TwinJacobsthal.Pass100Theta

open scoped BigOperators
namespace TwinJacobsthal.Pass100
noncomputable section

theorem factorial_valuation_recurrence (N : ℕ) {p : ℕ} (hp : p.Prime) :
    (N.factorial).factorization p=((N/p).factorial).factorization p+N/p := by
  letI : Fact p.Prime := ⟨hp⟩
  rw [Nat.factorization_def _ hp, Nat.factorization_def _ hp,
    ← padicValNat_mul_div_factorial N, padicValNat_factorial_mul]

/-- Any finite initial segment of Legendre's sum is a lower bound for the valuation. -/
theorem factorial_primePower_floor_sum_le (N k : ℕ) {p : ℕ} (hp : p.Prime) :
    (∑ i ∈ Finset.range k, N/p^(i+1))≤(N.factorial).factorization p := by
  induction k generalizing N with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ', factorial_valuation_recurrence N hp]
    have he : (∑ i ∈ Finset.range k, N/p^(i+1+1))=
        ∑ i ∈ Finset.range k, (N/p)/p^(i+1) := by
      apply Finset.sum_congr rfl
      intro i hi
      simp only [Nat.div_div_eq_div_mul, pow_succ']
    rw [he, pow_one]
    exact Nat.add_le_add_right (ih (N/p)) _

theorem real_div_le_nat_div_add_one (N q : ℕ) (hq : 0<q) :
    (N:ℝ)/q≤(N/q:ℕ)+1 := by
  have hm := Nat.mod_lt N hq
  have he := Nat.div_add_mod N q
  have hn : N≤(N/q+1)*q := by nlinarith
  have hr : (N:ℝ)≤((N/q:ℕ)+1)*(q:ℝ) := by exact_mod_cast hn
  exact (div_le_iff₀ (by exact_mod_cast hq : (0:ℝ)<q)).mpr hr

/-- The selected powers start at p^2; the usual first occurrence is kept separately. -/
def primePowerTailWeight (p k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range k, 1/(p:ℝ)^(i+2)

theorem factorial_primePower_reciprocal_sum_bound (N k : ℕ) {p : ℕ} (hp : p.Prime) :
    (N:ℝ)/p+(N:ℝ)*primePowerTailWeight p k≤
      ((N.factorial).factorization p:ℝ)+(k+1:ℕ) := by
  have h := Finset.sum_le_sum (s:=Finset.range (k+1)) (fun i _ =>
    real_div_le_nat_div_add_one N (p^(i+1)) (pow_pos hp.pos _))
  simp only [Nat.cast_pow, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, mul_one] at h
  have hv : ((∑ i ∈ Finset.range (k+1), N/p^(i+1):ℕ):ℝ)≤
      (N.factorial).factorization p := by
    exact_mod_cast factorial_primePower_floor_sum_le N (k+1) hp
  rw [Nat.cast_sum] at hv
  have he : (N:ℝ)/p+(N:ℝ)*primePowerTailWeight p k=
      ∑ i ∈ Finset.range (k+1), (N:ℝ)/(p:ℝ)^(i+1) := by
    rw [Finset.sum_range_succ']
    unfold primePowerTailWeight
    rw [Finset.mul_sum]
    simp only [zero_add, pow_one, mul_one_div]
    exact add_comm _ _
  rw [he]
  linarith

/-- Every choice of prime-power depths gives a sound weighted factorial inequality. -/
theorem primePower_factorial_log_sum (N : ℕ) (depth : ℕ → ℕ) :
    (N:ℝ)*((∑ p ∈ (N+1).primesBelow, Real.log (p:ℝ)/p)+
      ∑ p ∈ (N+1).primesBelow, primePowerTailWeight p (depth p)*Real.log p)≤
      Real.log (N.factorial:ℝ)+
        ∑ p ∈ (N+1).primesBelow, ((depth p+1:ℕ):ℝ)*Real.log p := by
  rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    log_factorial_eq_prime_factorization, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro p hp
  have hprime := (Nat.mem_primesBelow.mp hp).2
  have hl := Real.log_nonneg (show (1:ℝ)≤p by exact_mod_cast hprime.one_lt.le)
  convert mul_le_mul_of_nonneg_right
    (factorial_primePower_reciprocal_sum_bound N (depth p) hprime) hl using 1 <;> ring

private def small : Finset ℕ := {2,3,5,7,11,13,17,19}
private def depth (p : ℕ) : ℕ := if p=2 then 7 else if p=3 then 4 else if p=5 then 3 else if p=7 then 2 else if p=11 then 1 else if p=13 then 1 else if p=17 then 1 else if p=19 then 1 else 0

private theorem logfac_upper {N : ℕ} (hN : 1≤N) :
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

theorem prime_log_mass_upper {N : ℕ} (hN : 180000≤N) :
    (∑ p ∈ (N+1).primesBelow, Real.log (p:ℝ)/p) ≤ Real.log N-109/200 := by
  let P := (N+1).primesBelow
  have hsub : small ⊆ P := by
    intro p h
    simp only [small,Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact Nat.mem_primesBelow.mpr ⟨by omega,by decide⟩
  have hnlog (p : ℕ) (hp : p ∈ P) : 0≤Real.log (p:ℝ) :=
    Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primesBelow hp).one_lt.le)
  have hpw := Finset.sum_le_sum_of_subset_of_nonneg
    (f:=fun p => primePowerTailWeight p (depth p)*Real.log p) hsub (fun p hp _ =>
      mul_nonneg (Finset.sum_nonneg (fun _ _ => by positivity)) (hnlog p hp))
  have hround : (∑ p ∈ small,(depth p:ℝ)*Real.log p)=∑ p ∈ P,(depth p:ℝ)*Real.log p := by
    apply Finset.sum_subset hsub
    intro p _ hp
    simp only [small,Finset.mem_insert,Finset.mem_singleton,not_or] at hp
    simp_all [depth]
  have h20 : ∀ p∈small, Real.log (p:ℝ) ≤ 5*Real.log 2 := by
    intro p hp
    have hle : p≤2^5 := by
      simp only [small,Finset.mem_insert,Finset.mem_singleton] at hp
      omega
    have h := Real.log_le_log (show 0<(p:ℝ) by exact_mod_cast (Nat.prime_of_mem_primesBelow (hsub hp)).pos)
      (show (p:ℝ)≤(2:ℝ)^5 by exact_mod_cast hle)
    simpa using h
  have hr := Finset.sum_le_sum (fun p hp => mul_le_mul_of_nonneg_left (h20 p hp) (Nat.cast_nonneg (depth p)))
  have hs : (∑ p ∈ small, (depth p:ℝ)*(5*Real.log 2)) ≤ 80 := by
    norm_num [small,depth,Finset.sum_insert] <;> linarith [Real.log_two_lt_d9]
  have hrd := hr.trans hs
  rw [hround] at hrd
  have hl5 : 2*Real.log 2 ≤ Real.log 5 := by
    have := Real.log_le_log (by norm_num : (0:ℝ)<2^2) (by norm_num : (2:ℝ)^2≤5)
    simpa using this
  have hl7 : 2*Real.log 2 ≤ Real.log 7 := by
    have := Real.log_le_log (by norm_num : (0:ℝ)<2^2) (by norm_num : (2:ℝ)^2≤7)
    simpa using this
  have hl11 : 3*Real.log 2 ≤ Real.log 11 := by
    have := Real.log_le_log (by norm_num : (0:ℝ)<2^3) (by norm_num : (2:ℝ)^3≤11)
    simpa using this
  have hl13 : 3*Real.log 2 ≤ Real.log 13 := by
    have := Real.log_le_log (by norm_num : (0:ℝ)<2^3) (by norm_num : (2:ℝ)^3≤13)
    simpa using this
  have hl17 : 4*Real.log 2 ≤ Real.log 17 := by
    have := Real.log_le_log (by norm_num : (0:ℝ)<2^4) (by norm_num : (2:ℝ)^4≤17)
    simpa using this
  have hl19 : 4*Real.log 2 ≤ Real.log 19 := by
    have := Real.log_le_log (by norm_num : (0:ℝ)<2^4) (by norm_num : (2:ℝ)^4≤19)
    simpa using this
  have hw : (67/100:ℝ) ≤ ∑ p ∈ small, primePowerTailWeight p (depth p)*Real.log p := by
    norm_num [small,depth,primePowerTailWeight,Finset.sum_insert,Finset.sum_range_succ]
    linarith [Real.log_two_gt_d9,log_three_enclosure_pass34.1]
  have hmass := hw.trans hpw
  have htheta := theta_upper hN
  have hf := logfac_upper (N:=N) (by omega)
  have hbase := primePower_factorial_log_sum N depth
  simp only [Nat.cast_add,Nat.cast_one,add_mul,one_mul,Finset.sum_add_distrib] at hbase
  change (∑ p ∈ P, _) ≤ _ at htheta
  have hn : (180000:ℝ)≤N := by exact_mod_cast hN
  have hlog := Real.log_le_sub_one_of_pos (div_pos (show (0:ℝ)<N by linarith) (by norm_num : (0:ℝ)<131072))
  rw [Real.log_div (by linarith) (by norm_num),show (131072:ℝ)=2^17 by norm_num,Real.log_pow] at hlog
  norm_num only [Nat.cast_ofNat] at hlog
  have hsav : Real.log N+81 ≤ (1/200:ℝ)*N := by linarith [Real.log_two_lt_d9]
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<N by linarith)
  dsimp [P] at hmass htheta hrd
  linarith only [mul_le_mul_of_nonneg_left hmass (by linarith : (0:ℝ)≤N),htheta,hrd,hbase,hf,hsav]

end
end TwinJacobsthal.Pass100
