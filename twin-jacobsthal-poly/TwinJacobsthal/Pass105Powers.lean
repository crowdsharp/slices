import TwinJacobsthal.Pass105Fraction

open scoped BigOperators
open TwinJacobsthal.Pass100
namespace TwinJacobsthal.Pass105
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000

theorem valuation_bound (N k : ℕ) {p : ℕ} (hp : p.Prime) (hN : p≤N) :
    (N:ℝ)/p+(N:ℝ)*primePowerTailWeight p k ≤
      ((N.factorial).factorization p:ℝ)+(k:ℝ)+roundBound N p := by
  have h := Finset.sum_le_sum (s:=Finset.range k) (fun i _ =>
    real_div_le_nat_div_add_one N (p^(i+2)) (pow_pos hp.pos _))
  simp only [Nat.cast_pow, Finset.sum_add_distrib, Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one] at h
  have hv := factorial_primePower_floor_sum_le N (k+1) hp
  rw [Finset.sum_range_succ'] at hv
  simp only [zero_add,pow_one] at hv
  have hv' : (∑ i ∈ Finset.range k, ((N/p^(i+2):ℕ):ℝ))+(N/p:ℕ) ≤ (N.factorial).factorization p := by
    exact_mod_cast hv
  unfold primePowerTailWeight
  rw [Finset.mul_sum]
  simp only [mul_one_div]
  linarith only [h,hv',first_floor N p hp.pos hN]

theorem fractional_factorial (N : ℕ) (depth : ℕ → ℕ) :
    (N:ℝ)*((∑ p ∈ (N+1).primesBelow, Real.log (p:ℝ)/p)+
      ∑ p ∈ (N+1).primesBelow, primePowerTailWeight p (depth p)*Real.log p)≤
      Real.log (N.factorial:ℝ)+
        (∑ p ∈ (N+1).primesBelow, (depth p:ℝ)*Real.log p)+
        ∑ p ∈ (N+1).primesBelow,roundBound N p*Real.log p := by
  rw [mul_add,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,
    log_factorial_eq_prime_factorization,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro p hp
  have hprime := (Nat.mem_primesBelow.mp hp).2
  have hl := Real.log_nonneg (show (1:ℝ)≤p by exact_mod_cast hprime.one_lt.le)
  convert mul_le_mul_of_nonneg_right (valuation_bound N (depth p) hprime (by
    have := (Nat.mem_primesBelow.mp hp).1; omega)) hl using 1 <;> ring

private def small : Finset ℕ := {2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79}
private def depth (p : ℕ) : ℕ := if p=2 then 16 else if p=3 then 10 else if p=5 then 6 else if p=7 then 5 else if p=11 then 4 else if p=13 then 3 else if p=17 then 3 else if p=19 then 3 else if p=23 then 2 else if p=29 then 2 else if p=31 then 2 else if p=37 then 2 else if p=41 then 2 else if p=43 then 2 else if p=47 then 2 else if p=53 then 2 else if p=59 then 1 else if p=61 then 1 else if p=67 then 1 else if p=71 then 1 else if p=73 then 1 else if p=79 then 1 else 0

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

private theorem weighted_lower (p k a : ℕ) (v : ℝ)
    (hp : (2:ℕ)^a≤p^256) (hw : v≤primePowerTailWeight p k*((a:ℝ)/256*(69314718/100000000)))
    (h0 : 0≤primePowerTailWeight p k) :
    v≤primePowerTailWeight p k*Real.log p := by
  have he := Real.log_le_log (by positivity : (0:ℝ)<2^a) (show (2:ℝ)^a≤(p:ℝ)^256 by exact_mod_cast hp)
  rw [Real.log_pow,Real.log_pow] at he
  norm_num only [Nat.cast_ofNat] at he
  have hl := mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (Nat.cast_nonneg (α:=ℝ) a)
  apply hw.trans (mul_le_mul_of_nonneg_left _ h0)
  linarith only [he,hl]

private theorem term2 : (34656830/100000000:ℝ) ≤ primePowerTailWeight 2 (depth 2)*Real.log 2 := by
  change _ ≤ primePowerTailWeight 2 16*Real.log 2
  apply weighted_lower 2 16 256 _ (by decide +kernel)
  · norm_num [primePowerTailWeight,Finset.sum_range_succ]
  · exact Finset.sum_nonneg (fun _ _ => by positivity)

private theorem term3 : (18276032/100000000:ℝ) ≤ primePowerTailWeight 3 (depth 3)*Real.log 3 := by
  change _ ≤ primePowerTailWeight 3 10*Real.log 3
  apply weighted_lower 3 10 405 _ (by decide +kernel)
  · norm_num [primePowerTailWeight,Finset.sum_range_succ]
  · exact Finset.sum_nonneg (fun _ _ => by positivity)

private theorem term5 : (8041075/100000000:ℝ) ≤ primePowerTailWeight 5 (depth 5)*Real.log 5 := by
  change _ ≤ primePowerTailWeight 5 6*Real.log 5
  apply weighted_lower 5 6 594 _ (by decide +kernel)
  · norm_num [primePowerTailWeight,Finset.sum_range_succ]
  · exact Finset.sum_nonneg (fun _ _ => by positivity)

private theorem term7 : (4628441/100000000:ℝ) ≤ primePowerTailWeight 7 (depth 7)*Real.log 7 := by
  change _ ≤ primePowerTailWeight 7 5*Real.log 7
  apply weighted_lower 7 5 718 _ (by decide +kernel)
  · norm_num [primePowerTailWeight,Finset.sum_range_succ]
  · exact Finset.sum_nonneg (fun _ _ => by positivity)

private theorem term11 : (2178243/100000000:ℝ) ≤ primePowerTailWeight 11 (depth 11)*Real.log 11 := by
  change _ ≤ primePowerTailWeight 11 4*Real.log 11
  apply weighted_lower 11 4 885 _ (by decide +kernel)
  · norm_num [primePowerTailWeight,Finset.sum_range_succ]
  · exact Finset.sum_nonneg (fun _ _ => by positivity)

private theorem term13 : (1642907/100000000:ℝ) ≤ primePowerTailWeight 13 (depth 13)*Real.log 13 := by
  change _ ≤ primePowerTailWeight 13 3*Real.log 13
  apply weighted_lower 13 3 947 _ (by decide +kernel)
  · norm_num [primePowerTailWeight,Finset.sum_range_succ]
  · exact Finset.sum_nonneg (fun _ _ => by positivity)

private theorem term17 : (1041021/100000000:ℝ) ≤ primePowerTailWeight 17 (depth 17)*Real.log 17 := by
  change _ ≤ primePowerTailWeight 17 3*Real.log 17
  apply weighted_lower 17 3 1046 _ (by decide +kernel)
  · norm_num [primePowerTailWeight,Finset.sum_range_succ]
  · exact Finset.sum_nonneg (fun _ _ => by positivity)

private theorem term19 : (860449/100000000:ℝ) ≤ primePowerTailWeight 19 (depth 19)*Real.log 19 := by
  change _ ≤ primePowerTailWeight 19 3*Real.log 19
  apply weighted_lower 19 3 1087 _ (by decide +kernel)
  · norm_num [primePowerTailWeight,Finset.sum_range_succ]
  · exact Finset.sum_nonneg (fun _ _ => by positivity)

private theorem term23 : (618474/100000000:ℝ) ≤ primePowerTailWeight 23 (depth 23)*Real.log 23 := by
  change _ ≤ primePowerTailWeight 23 2*Real.log 23
  apply weighted_lower 23 2 1158 _ (by decide +kernel)
  · norm_num [primePowerTailWeight,Finset.sum_range_succ]
  · exact Finset.sum_nonneg (fun _ _ => by positivity)

private theorem term29 : (413984/100000000:ℝ) ≤ primePowerTailWeight 29 (depth 29)*Real.log 29 := by
  change _ ≤ primePowerTailWeight 29 2*Real.log 29
  apply weighted_lower 29 2 1243 _ (by decide +kernel)
  · norm_num [primePowerTailWeight,Finset.sum_range_succ]
  · exact Finset.sum_nonneg (fun _ _ => by positivity)

private theorem term31 : (368781/100000000:ℝ) ≤ primePowerTailWeight 31 (depth 31)*Real.log 31 := by
  change _ ≤ primePowerTailWeight 31 2*Real.log 31
  apply weighted_lower 31 2 1268 _ (by decide +kernel)
  · norm_num [primePowerTailWeight,Finset.sum_range_succ]
  · exact Finset.sum_nonneg (fun _ _ => by positivity)

private theorem term37 : (270765/100000000:ℝ) ≤ primePowerTailWeight 37 (depth 37)*Real.log 37 := by
  change _ ≤ primePowerTailWeight 37 2*Real.log 37
  apply weighted_lower 37 2 1333 _ (by decide +kernel)
  · norm_num [primePowerTailWeight,Finset.sum_range_succ]
  · exact Finset.sum_nonneg (fun _ _ => by positivity)

private theorem term41 : (226214/100000000:ℝ) ≤ primePowerTailWeight 41 (depth 41)*Real.log 41 := by
  change _ ≤ primePowerTailWeight 41 2*Real.log 41
  apply weighted_lower 41 2 1371 _ (by decide +kernel)
  · norm_num [primePowerTailWeight,Finset.sum_range_succ]
  · exact Finset.sum_nonneg (fun _ _ => by positivity)

private theorem term43 : (208130/100000000:ℝ) ≤ primePowerTailWeight 43 (depth 43)*Real.log 43 := by
  change _ ≤ primePowerTailWeight 43 2*Real.log 43
  apply weighted_lower 43 2 1389 _ (by decide +kernel)
  · norm_num [primePowerTailWeight,Finset.sum_range_succ]
  · exact Finset.sum_nonneg (fun _ _ => by positivity)

private theorem term47 : (177880/100000000:ℝ) ≤ primePowerTailWeight 47 (depth 47)*Real.log 47 := by
  change _ ≤ primePowerTailWeight 47 2*Real.log 47
  apply weighted_lower 47 2 1421 _ (by decide +kernel)
  · norm_num [primePowerTailWeight,Finset.sum_range_succ]
  · exact Finset.sum_nonneg (fun _ _ => by positivity)

private theorem term53 : (143974/100000000:ℝ) ≤ primePowerTailWeight 53 (depth 53)*Real.log 53 := by
  change _ ≤ primePowerTailWeight 53 2*Real.log 53
  apply weighted_lower 53 2 1466 _ (by decide +kernel)
  · norm_num [primePowerTailWeight,Finset.sum_range_succ]
  · exact Finset.sum_nonneg (fun _ _ => by positivity)

private theorem term59 : (117062/100000000:ℝ) ≤ primePowerTailWeight 59 (depth 59)*Real.log 59 := by
  change _ ≤ primePowerTailWeight 59 1*Real.log 59
  apply weighted_lower 59 1 1505 _ (by decide +kernel)
  · norm_num [primePowerTailWeight,Finset.sum_range_succ]
  · exact Finset.sum_nonneg (fun _ _ => by positivity)

private theorem term61 : (110458/100000000:ℝ) ≤ primePowerTailWeight 61 (depth 61)*Real.log 61 := by
  change _ ≤ primePowerTailWeight 61 1*Real.log 61
  apply weighted_lower 61 1 1518 _ (by decide +kernel)
  · norm_num [primePowerTailWeight,Finset.sum_range_succ]
  · exact Finset.sum_nonneg (fun _ _ => by positivity)

private theorem term67 : (93611/100000000:ℝ) ≤ primePowerTailWeight 67 (depth 67)*Real.log 67 := by
  change _ ≤ primePowerTailWeight 67 1*Real.log 67
  apply weighted_lower 67 1 1552 _ (by decide +kernel)
  · norm_num [primePowerTailWeight,Finset.sum_range_succ]
  · exact Finset.sum_nonneg (fun _ _ => by positivity)

private theorem term71 : (84542/100000000:ℝ) ≤ primePowerTailWeight 71 (depth 71)*Real.log 71 := by
  change _ ≤ primePowerTailWeight 71 1*Real.log 71
  apply weighted_lower 71 1 1574 _ (by decide +kernel)
  · norm_num [primePowerTailWeight,Finset.sum_range_succ]
  · exact Finset.sum_nonneg (fun _ _ => by positivity)

private theorem term73 : (80481/100000000:ℝ) ≤ primePowerTailWeight 73 (depth 73)*Real.log 73 := by
  change _ ≤ primePowerTailWeight 73 1*Real.log 73
  apply weighted_lower 73 1 1584 _ (by decide +kernel)
  · norm_num [primePowerTailWeight,Finset.sum_range_succ]
  · exact Finset.sum_nonneg (fun _ _ => by positivity)

private theorem term79 : (69978/100000000:ℝ) ≤ primePowerTailWeight 79 (depth 79)*Real.log 79 := by
  change _ ≤ primePowerTailWeight 79 1*Real.log 79
  apply weighted_lower 79 1 1613 _ (by decide +kernel)
  · norm_num [primePowerTailWeight,Finset.sum_range_succ]
  · exact Finset.sum_nonneg (fun _ _ => by positivity)

theorem prime_log_mass_upper_fractional {N : ℕ} (hN : 4000000≤N) :
    (∑ p ∈ (N+1).primesBelow, Real.log (p:ℝ)/p) ≤ Real.log N-968/1000 := by
  let P := (N+1).primesBelow
  have pc : ∀ p∈small,p.Prime ∧ p≤79 := by decide +kernel
  have hsub : small ⊆ P := fun p hp => Nat.mem_primesBelow.mpr ⟨by have := (pc p hp).2; omega,(pc p hp).1⟩
  have hpw := Finset.sum_le_sum_of_subset_of_nonneg
    (f:=fun p => primePowerTailWeight p (depth p)*Real.log p) hsub (fun p hp _ =>
      mul_nonneg (Finset.sum_nonneg (fun _ _ => by positivity))
        (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primesBelow hp).one_lt.le)))
  have hrd : (∑ p ∈ P, (depth p:ℝ)*Real.log p) ≤ 600 := by
    have hh : (∑ p ∈ small,(depth p:ℝ)*Real.log p)=∑ p ∈ P,(depth p:ℝ)*Real.log p := by
      apply Finset.sum_subset hsub
      intro p _ hp
      simp only [small,Finset.mem_insert,Finset.mem_singleton,not_or] at hp
      rcases hp with ⟨a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16,a17,a18,a19,a20,a21⟩
      simp [depth,a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16,a17,a18,a19,a20,a21]
    rw [←hh]
    have hr := Finset.sum_le_sum (fun p (hp:p∈small) => mul_le_mul_of_nonneg_left
      (Real.log_le_log (by exact_mod_cast (pc p hp).1.pos : 0<(p:ℝ)) (show (p:ℝ)≤2^7 by exact_mod_cast (pc p hp).2.trans (by decide : 79≤2^7))) (Nat.cast_nonneg (α:=ℝ) (depth p)))
    rw [←Finset.sum_mul,Real.log_pow,←Nat.cast_sum] at hr
    rw [show (∑ p ∈ small,depth p)=72 by decide +kernel] at hr
    norm_num only [Nat.cast_ofNat] at hr
    linarith only [hr,Real.log_two_lt_d9]
  have hw : (743/1000:ℝ)≤∑ p ∈ small,primePowerTailWeight p (depth p)*Real.log p := by
    let w := fun p : ℕ => primePowerTailWeight p (depth p)*Real.log p
    have h2 : 2∉({3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79}:Finset ℕ) := by decide +kernel
    have h3 : 3∉({5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79}:Finset ℕ) := by decide +kernel
    have h5 : 5∉({7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79}:Finset ℕ) := by decide +kernel
    have h7 : 7∉({11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79}:Finset ℕ) := by decide +kernel
    have h11 : 11∉({13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79}:Finset ℕ) := by decide +kernel
    have h13 : 13∉({17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79}:Finset ℕ) := by decide +kernel
    have h17 : 17∉({19,23,29,31,37,41,43,47,53,59,61,67,71,73,79}:Finset ℕ) := by decide +kernel
    have h19 : 19∉({23,29,31,37,41,43,47,53,59,61,67,71,73,79}:Finset ℕ) := by decide +kernel
    have h23 : 23∉({29,31,37,41,43,47,53,59,61,67,71,73,79}:Finset ℕ) := by decide +kernel
    have h29 : 29∉({31,37,41,43,47,53,59,61,67,71,73,79}:Finset ℕ) := by decide +kernel
    have h31 : 31∉({37,41,43,47,53,59,61,67,71,73,79}:Finset ℕ) := by decide +kernel
    have h37 : 37∉({41,43,47,53,59,61,67,71,73,79}:Finset ℕ) := by decide +kernel
    have h41 : 41∉({43,47,53,59,61,67,71,73,79}:Finset ℕ) := by decide +kernel
    have h43 : 43∉({47,53,59,61,67,71,73,79}:Finset ℕ) := by decide +kernel
    have h47 : 47∉({53,59,61,67,71,73,79}:Finset ℕ) := by decide +kernel
    have h53 : 53∉({59,61,67,71,73,79}:Finset ℕ) := by decide +kernel
    have h59 : 59∉({61,67,71,73,79}:Finset ℕ) := by decide +kernel
    have h61 : 61∉({67,71,73,79}:Finset ℕ) := by decide +kernel
    have h67 : 67∉({71,73,79}:Finset ℕ) := by decide +kernel
    have h71 : 71∉({73,79}:Finset ℕ) := by decide +kernel
    have h73 : 73∉({79}:Finset ℕ) := by decide +kernel
    change _ ≤ ∑ p ∈ small,w p
    rw [small,Finset.sum_insert h2,Finset.sum_insert h3,Finset.sum_insert h5,Finset.sum_insert h7,Finset.sum_insert h11,Finset.sum_insert h13,Finset.sum_insert h17,Finset.sum_insert h19,Finset.sum_insert h23,Finset.sum_insert h29,Finset.sum_insert h31,Finset.sum_insert h37,Finset.sum_insert h41,Finset.sum_insert h43,Finset.sum_insert h47,Finset.sum_insert h53,Finset.sum_insert h59,Finset.sum_insert h61,Finset.sum_insert h67,Finset.sum_insert h71,Finset.sum_insert h73,Finset.sum_singleton]
    dsimp only [w]
    norm_num only [Nat.cast_ofNat]
    linarith only [term2,term3,term5,term7,term11,term13,term17,term19,term23,term29,term31,term37,term41,term43,term47,term53,term59,term61,term67,term71,term73,term79]
  have hmass := hw.trans hpw
  have htheta := weighted_rounding hN
  have hf := logfac_upper (N:=N) (by omega)
  have hbase := fractional_factorial N depth
  have hn : (4000000:ℝ)≤N := by exact_mod_cast hN
  have hlog := Real.log_le_sub_one_of_pos (div_pos (show (0:ℝ)<N by linarith) (by norm_num : (0:ℝ)<131072))
  rw [Real.log_div (by linarith) (by norm_num),show (131072:ℝ)=2^17 by norm_num,Real.log_pow] at hlog
  norm_num only [Nat.cast_ofNat] at hlog
  have hsav : Real.log N+601 ≤ (1/1000:ℝ)*N := by linarith [Real.log_two_lt_d9]
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<N by linarith)
  dsimp [P] at hmass hrd
  linarith only [mul_le_mul_of_nonneg_left hmass (by linarith : (0:ℝ)≤N),htheta,hrd,hbase,hf,hsav]

end
end TwinJacobsthal.Pass105
