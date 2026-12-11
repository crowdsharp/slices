import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.NormNum.Prime

namespace SharpBounds

/-- Landau Reciprocal-Totient Summatory Ratio max_{2≤N≤200} (∑_{n≤N} 1/φ(n)) / (log N + 1) ≤ C (`max_{2 <= N <= 200} (sum_{n=1}^N 1 / phi(n)) / (log N + 1) <= C  (1.626782...)`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ N : ℕ, 2 ≤ N ∧ N ≤ 200 → ((Finset.Icc 1 N).sum (fun n => (1 : ℝ) / (Nat.totient n : ℝ))) ≤ C * (Real.log (N : ℝ) + 1)

end SharpBounds

namespace SharpBounds
private noncomputable def S (n:ℕ) : ℝ := ∑ k ∈ Finset.Icc 1 n, (1:ℝ)/(k.totient:ℝ)

private theorem step (n:ℕ) : S (n+1) = S n + (1:ℝ)/((n+1).totient:ℝ) := Finset.sum_Icc_succ_top (by omega) _

private theorem lower (n k t:ℕ) (b u:ℝ) (hb : (2:ℝ)^k=b) (h0:0≤u) (h1:u<1)
    (hn : (n:ℝ) = b*((1+u)/(1-u))) :
    (k:ℝ)*0.6931471803 + 2*∑ i ∈ Finset.range t, u^(2*i+1)/(2*(i:ℝ)+1) ≤ Real.log n := by
  have ht := Real.sum_range_le_log_div h0 h1 t
  push_cast at ht
  have h2 := mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (Nat.cast_nonneg (α:=ℝ) k)
  have hv : 0 < (1+u)/(1-u) := div_pos (by linarith) (by linarith)
  rw [hn,Real.log_mul (by rw [← hb]; positivity) (ne_of_gt hv),← hb,Real.log_pow]
  linarith only [ht,h2]

private def Fits (n:ℕ) : Prop := S n ≤ (40669549/25000000:ℝ)*(Real.log n+1)
private theorem row (n:ℕ) (v l:ℝ) (hs:S n=v) (hl:l≤Real.log n)
    (a:v ≤ (40669549/25000000:ℝ)*(l+1)) : Fits n := by
  unfold Fits
  rw [hs]
  exact a.trans (mul_le_mul_of_nonneg_left (by linarith only [hl] : l+1 ≤ Real.log n+1) (by norm_num))

private theorem s0 : S 0=0 := by simp [S]

private theorem phi1 : (1:ℕ).totient = 1 := by
  simp

private theorem s1 : S 1=(1:ℝ) := by
  rw [step 0,s0,phi1] <;> norm_num

private theorem phi2 : (2:ℕ).totient = 1 := by
  exact Nat.totient_prime (by norm_num : Nat.Prime 2)

private theorem s2 : S 2=(2:ℝ) := by
  rw [step 1,s1,phi2] <;> norm_num

private theorem fit2 : Fits 2 := by
  refine row 2 (2) (6931471803/10000000000) s2 (le_trans ?_ (lower 2 1 0 2 (0) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi3 : (3:ℕ).totient = 2 := by
  exact Nat.totient_prime (by norm_num : Nat.Prime 3)

private theorem s3 : S 3=(5/2:ℝ) := by
  rw [step 2,s2,phi3] <;> norm_num

private theorem fit3 : Fits 3 := by
  refine row 3 (5/2) (6931471803/10000000000) s3 (le_trans ?_ (lower 3 1 0 2 (1/5) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi4 : (4:ℕ).totient = 2 := by
  rw [show (4:ℕ)=2^(1+1) by decide,Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 2)] <;> decide

private theorem s4 : S 4=(3:ℝ) := by
  rw [step 3,s3,phi4] <;> norm_num

private theorem fit4 : Fits 4 := by
  refine row 4 (3) (6931471803/5000000000) s4 (le_trans ?_ (lower 4 2 0 4 (0) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi5 : (5:ℕ).totient = 4 := by
  exact Nat.totient_prime (by norm_num : Nat.Prime 5)

private theorem s5 : S 5=(13/4:ℝ) := by
  rw [step 4,s4,phi5] <;> norm_num

private theorem fit5 : Fits 5 := by
  refine row 5 (13/4) (6931471803/5000000000) s5 (le_trans ?_ (lower 5 2 0 4 (1/9) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi6 : (6:ℕ).totient = 2 := by
  rw [show (6:ℕ)=2*3 by decide,Nat.totient_mul (by decide : Nat.Coprime 2 3),phi2,phi3]

private theorem s6 : S 6=(15/4:ℝ) := by
  rw [step 5,s5,phi6] <;> norm_num

private theorem fit6 : Fits 6 := by
  refine row 6 (15/4) (6931471803/5000000000) s6 (le_trans ?_ (lower 6 2 0 4 (1/5) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi7 : (7:ℕ).totient = 6 := by
  exact Nat.totient_prime (by norm_num : Nat.Prime 7)

private theorem s7 : S 7=(47/12:ℝ) := by
  rw [step 6,s6,phi7] <;> norm_num

private theorem fit7 : Fits 7 := by
  refine row 7 (47/12) (965874453027/500000000000) s7 (le_trans ?_ (lower 7 2 1 4 (3/11) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi8 : (8:ℕ).totient = 4 := by
  rw [show (8:ℕ)=2^(2+1) by decide,Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 2)] <;> decide

private theorem s8 : S 8=(25/6:ℝ) := by
  rw [step 7,s7,phi8] <;> norm_num

private theorem fit8 : Fits 8 := by
  refine row 8 (25/6) (20794415409/10000000000) s8 (le_trans ?_ (lower 8 3 0 8 (0) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi9 : (9:ℕ).totient = 6 := by
  rw [show (9:ℕ)=3^(1+1) by decide,Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 3)] <;> decide

private theorem s9 : S 9=(13/3:ℝ) := by
  rw [step 8,s8,phi9] <;> norm_num

private theorem fit9 : Fits 9 := by
  refine row 9 (13/3) (20794415409/10000000000) s9 (le_trans ?_ (lower 9 3 0 8 (1/17) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi10 : (10:ℕ).totient = 4 := by
  rw [show (10:ℕ)=2*5 by decide,Nat.totient_mul (by decide : Nat.Coprime 2 5),phi2,phi5]

private theorem s10 : S 10=(55/12:ℝ) := by
  rw [step 9,s9,phi10] <;> norm_num

private theorem fit10 : Fits 10 := by
  refine row 10 (55/12) (20794415409/10000000000) s10 (le_trans ?_ (lower 10 3 0 8 (1/9) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi11 : (11:ℕ).totient = 10 := by
  exact Nat.totient_prime (by norm_num : Nat.Prime 11)

private theorem s11 : S 11=(281/60:ℝ) := by
  rw [step 10,s10,phi11] <;> norm_num

private theorem fit11 : Fits 11 := by
  refine row 11 (281/60) (20794415409/10000000000) s11 (le_trans ?_ (lower 11 3 0 8 (3/19) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi12 : (12:ℕ).totient = 4 := by
  rw [show (12:ℕ)=4*3 by decide,Nat.totient_mul (by decide : Nat.Coprime 4 3),phi4,phi3]

private theorem s12 : S 12=(74/15:ℝ) := by
  rw [step 11,s11,phi12] <;> norm_num

private theorem fit12 : Fits 12 := by
  refine row 12 (74/15) (20794415409/10000000000) s12 (le_trans ?_ (lower 12 3 0 8 (1/5) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi13 : (13:ℕ).totient = 12 := by
  exact Nat.totient_prime (by norm_num : Nat.Prime 13)

private theorem s13 : S 13=(301/60:ℝ) := by
  rw [step 12,s12,phi13] <;> norm_num

private theorem fit13 : Fits 13 := by
  refine row 13 (301/60) (255563201709/100000000000) s13 (le_trans ?_ (lower 13 3 1 8 (5/21) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi14 : (14:ℕ).totient = 6 := by
  rw [show (14:ℕ)=2*7 by decide,Nat.totient_mul (by decide : Nat.Coprime 2 7),phi2,phi7]

private theorem s14 : S 14=(311/60:ℝ) := by
  rw [step 13,s13,phi14] <;> norm_num

private theorem fit14 : Fits 14 := by
  refine row 14 (311/60) (1312448043177/500000000000) s14 (le_trans ?_ (lower 14 3 1 8 (3/11) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi15 : (15:ℕ).totient = 8 := by
  rw [show (15:ℕ)=3*5 by decide,Nat.totient_mul (by decide : Nat.Coprime 3 5),phi3,phi5]

private theorem s15 : S 15=(637/120:ℝ) := by
  rw [step 14,s14,phi15] <;> norm_num

private theorem fit15 : Fits 15 := by
  refine row 15 (637/120) (2688137193073/1000000000000) s15 (le_trans ?_ (lower 15 3 1 8 (7/23) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi16 : (16:ℕ).totient = 8 := by
  rw [show (16:ℕ)=2^(3+1) by decide,Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 2)] <;> decide

private theorem s16 : S 16=(163/30:ℝ) := by
  rw [step 15,s15,phi16] <;> norm_num

private theorem fit16 : Fits 16 := by
  refine row 16 (163/30) (6931471803/2500000000) s16 (le_trans ?_ (lower 16 4 0 16 (0) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi17 : (17:ℕ).totient = 16 := by
  exact Nat.totient_prime (by norm_num : Nat.Prime 17)

private theorem s17 : S 17=(1319/240:ℝ) := by
  rw [step 16,s16,phi17] <;> norm_num

private theorem fit17 : Fits 17 := by
  refine row 17 (1319/240) (6931471803/2500000000) s17 (le_trans ?_ (lower 17 4 0 16 (1/33) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi18 : (18:ℕ).totient = 6 := by
  rw [show (18:ℕ)=2*9 by decide,Nat.totient_mul (by decide : Nat.Coprime 2 9),phi2,phi9]

private theorem s18 : S 18=(453/80:ℝ) := by
  rw [step 17,s17,phi18] <;> norm_num

private theorem fit18 : Fits 18 := by
  refine row 18 (453/80) (6931471803/2500000000) s18 (le_trans ?_ (lower 18 4 0 16 (1/17) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi19 : (19:ℕ).totient = 18 := by
  exact Nat.totient_prime (by norm_num : Nat.Prime 19)

private theorem s19 : S 19=(4117/720:ℝ) := by
  rw [step 18,s18,phi19] <;> norm_num

private theorem fit19 : Fits 19 := by
  refine row 19 (4117/720) (6931471803/2500000000) s19 (le_trans ?_ (lower 19 4 0 16 (3/35) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi20 : (20:ℕ).totient = 8 := by
  rw [show (20:ℕ)=4*5 by decide,Nat.totient_mul (by decide : Nat.Coprime 4 5),phi4,phi5]

private theorem s20 : S 20=(4207/720:ℝ) := by
  rw [step 19,s19,phi20] <;> norm_num

private theorem fit20 : Fits 20 := by
  refine row 20 (4207/720) (6931471803/2500000000) s20 (le_trans ?_ (lower 20 4 0 16 (1/9) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi21 : (21:ℕ).totient = 12 := by
  rw [show (21:ℕ)=3*7 by decide,Nat.totient_mul (by decide : Nat.Coprime 3 7),phi3,phi7]

private theorem s21 : S 21=(4267/720:ℝ) := by
  rw [step 20,s20,phi21] <;> norm_num

private theorem fit21 : Fits 21 := by
  refine row 21 (4267/720) (6931471803/2500000000) s21 (le_trans ?_ (lower 21 4 0 16 (5/37) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi22 : (22:ℕ).totient = 10 := by
  rw [show (22:ℕ)=2*11 by decide,Nat.totient_mul (by decide : Nat.Coprime 2 11),phi2,phi11]

private theorem s22 : S 22=(4339/720:ℝ) := by
  rw [step 21,s21,phi22] <;> norm_num

private theorem fit22 : Fits 22 := by
  refine row 22 (4339/720) (6931471803/2500000000) s22 (le_trans ?_ (lower 22 4 0 16 (3/19) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi23 : (23:ℕ).totient = 22 := by
  exact Nat.totient_prime (by norm_num : Nat.Prime 23)

private theorem s23 : S 23=(48089/7920:ℝ) := by
  rw [step 22,s22,phi23] <;> norm_num

private theorem fit23 : Fits 23 := by
  refine row 23 (48089/7920) (6931471803/2500000000) s23 (le_trans ?_ (lower 23 4 0 16 (7/39) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi24 : (24:ℕ).totient = 8 := by
  rw [show (24:ℕ)=8*3 by decide,Nat.totient_mul (by decide : Nat.Coprime 8 3),phi8,phi3]

private theorem s24 : S 24=(49079/7920:ℝ) := by
  rw [step 23,s23,phi24] <;> norm_num

private theorem fit24 : Fits 24 := by
  refine row 24 (49079/7920) (7931471803/2500000000) s24 (le_trans ?_ (lower 24 4 1 16 (1/5) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi25 : (25:ℕ).totient = 20 := by
  rw [show (25:ℕ)=5^(1+1) by decide,Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 5)] <;> decide

private theorem s25 : S 25=(9895/1584:ℝ) := by
  rw [step 24,s24,phi25] <;> norm_num

private theorem fit25 : Fits 25 := by
  refine row 25 (9895/1584) (3211613111443/1000000000000) s25 (le_trans ?_ (lower 25 4 1 16 (9/41) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi26 : (26:ℕ).totient = 12 := by
  rw [show (26:ℕ)=2*13 by decide,Nat.totient_mul (by decide : Nat.Coprime 2 13),phi2,phi13]

private theorem s26 : S 26=(10027/1584:ℝ) := by
  rw [step 25,s25,phi26] <;> norm_num

private theorem fit26 : Fits 26 := by
  refine row 26 (10027/1584) (324877919739/100000000000) s26 (le_trans ?_ (lower 26 4 1 16 (5/21) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi27 : (27:ℕ).totient = 18 := by
  rw [show (27:ℕ)=3^(2+1) by decide,Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 3)] <;> decide

private theorem s27 : S 27=(10115/1584:ℝ) := by
  rw [step 26,s26,phi27] <;> norm_num

private theorem fit27 : Fits 27 := by
  refine row 27 (10115/1584) (205263539261/62500000000) s27 (le_trans ?_ (lower 27 4 1 16 (11/43) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi28 : (28:ℕ).totient = 12 := by
  rw [show (28:ℕ)=4*7 by decide,Nat.totient_mul (by decide : Nat.Coprime 4 7),phi4,phi7]

private theorem s28 : S 28=(10247/1584:ℝ) := by
  rw [step 27,s27,phi28] <;> norm_num

private theorem fit28 : Fits 28 := by
  refine row 28 (10247/1584) (1659021633327/500000000000) s28 (le_trans ?_ (lower 28 4 1 16 (3/11) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi29 : (29:ℕ).totient = 28 := by
  exact Nat.totient_prime (by norm_num : Nat.Prime 29)

private theorem s29 : S 29=(72125/11088:ℝ) := by
  rw [step 28,s28,phi29] <;> norm_num

private theorem fit29 : Fits 29 := by
  refine row 29 (72125/11088) (3350366498977/1000000000000) s29 (le_trans ?_ (lower 29 4 1 16 (13/45) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi30 : (30:ℕ).totient = 8 := by
  rw [show (30:ℕ)=2*15 by decide,Nat.totient_mul (by decide : Nat.Coprime 2 15),phi2,phi15]

private theorem s30 : S 30=(73511/11088:ℝ) := by
  rw [step 29,s29,phi30] <;> norm_num

private theorem fit30 : Fits 30 := by
  refine row 30 (73511/11088) (3381284373373/1000000000000) s30 (le_trans ?_ (lower 30 4 1 16 (7/23) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi31 : (31:ℕ).totient = 30 := by
  exact Nat.totient_prime (by norm_num : Nat.Prime 31)

private theorem s31 : S 31=(369403/55440:ℝ) := by
  rw [step 30,s30,phi31] <;> norm_num

private theorem fit31 : Fits 31 := by
  refine row 31 (369403/55440) (170544329677/50000000000) s31 (le_trans ?_ (lower 31 4 1 16 (15/47) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi32 : (32:ℕ).totient = 16 := by
  rw [show (32:ℕ)=2^(4+1) by decide,Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 2)] <;> decide

private theorem s32 : S 32=(93217/13860:ℝ) := by
  rw [step 31,s31,phi32] <;> norm_num

private theorem fit32 : Fits 32 := by
  refine row 32 (93217/13860) (6931471803/2000000000) s32 (le_trans ?_ (lower 32 5 0 32 (0) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi33 : (33:ℕ).totient = 20 := by
  rw [show (33:ℕ)=3*11 by decide,Nat.totient_mul (by decide : Nat.Coprime 3 11),phi3,phi11]

private theorem s33 : S 33=(9391/1386:ℝ) := by
  rw [step 32,s32,phi33] <;> norm_num

private theorem fit33 : Fits 33 := by
  refine row 33 (9391/1386) (6931471803/2000000000) s33 (le_trans ?_ (lower 33 5 0 32 (1/65) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi34 : (34:ℕ).totient = 16 := by
  rw [show (34:ℕ)=2*17 by decide,Nat.totient_mul (by decide : Nat.Coprime 2 17),phi2,phi17]

private theorem s34 : S 34=(75821/11088:ℝ) := by
  rw [step 33,s33,phi34] <;> norm_num

private theorem fit34 : Fits 34 := by
  refine row 34 (75821/11088) (6931471803/2000000000) s34 (le_trans ?_ (lower 34 5 0 32 (1/33) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi35 : (35:ℕ).totient = 24 := by
  rw [show (35:ℕ)=5*7 by decide,Nat.totient_mul (by decide : Nat.Coprime 5 7),phi5,phi7]

private theorem s35 : S 35=(76283/11088:ℝ) := by
  rw [step 34,s34,phi35] <;> norm_num

private theorem fit35 : Fits 35 := by
  refine row 35 (76283/11088) (6931471803/2000000000) s35 (le_trans ?_ (lower 35 5 0 32 (3/67) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi36 : (36:ℕ).totient = 12 := by
  rw [show (36:ℕ)=4*9 by decide,Nat.totient_mul (by decide : Nat.Coprime 4 9),phi4,phi9]

private theorem s36 : S 36=(77207/11088:ℝ) := by
  rw [step 35,s35,phi36] <;> norm_num

private theorem fit36 : Fits 36 := by
  refine row 36 (77207/11088) (6931471803/2000000000) s36 (le_trans ?_ (lower 36 5 0 32 (1/17) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi37 : (37:ℕ).totient = 36 := by
  exact Nat.totient_prime (by norm_num : Nat.Prime 37)

private theorem s37 : S 37=(77515/11088:ℝ) := by
  rw [step 36,s36,phi37] <;> norm_num

private theorem fit37 : Fits 37 := by
  refine row 37 (77515/11088) (6931471803/2000000000) s37 (le_trans ?_ (lower 37 5 0 32 (5/69) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi38 : (38:ℕ).totient = 18 := by
  rw [show (38:ℕ)=2*19 by decide,Nat.totient_mul (by decide : Nat.Coprime 2 19),phi2,phi19]

private theorem s38 : S 38=(78131/11088:ℝ) := by
  rw [step 37,s37,phi38] <;> norm_num

private theorem fit38 : Fits 38 := by
  refine row 38 (78131/11088) (6931471803/2000000000) s38 (le_trans ?_ (lower 38 5 0 32 (3/35) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi39 : (39:ℕ).totient = 24 := by
  rw [show (39:ℕ)=3*13 by decide,Nat.totient_mul (by decide : Nat.Coprime 3 13),phi3,phi13]

private theorem s39 : S 39=(78593/11088:ℝ) := by
  rw [step 38,s38,phi39] <;> norm_num

private theorem fit39 : Fits 39 := by
  refine row 39 (78593/11088) (6931471803/2000000000) s39 (le_trans ?_ (lower 39 5 0 32 (7/71) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi40 : (40:ℕ).totient = 16 := by
  rw [show (40:ℕ)=8*5 by decide,Nat.totient_mul (by decide : Nat.Coprime 8 5),phi8,phi5]

private theorem s40 : S 40=(39643/5544:ℝ) := by
  rw [step 39,s39,phi40] <;> norm_num

private theorem fit40 : Fits 40 := by
  refine row 40 (39643/5544) (6931471803/2000000000) s40 (le_trans ?_ (lower 40 5 0 32 (1/9) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi41 : (41:ℕ).totient = 40 := by
  exact Nat.totient_prime (by norm_num : Nat.Prime 41)

private theorem s41 : S 41=(49727/6930:ℝ) := by
  rw [step 40,s40,phi41] <;> norm_num

private theorem fit41 : Fits 41 := by
  refine row 41 (49727/6930) (6931471803/2000000000) s41 (le_trans ?_ (lower 41 5 0 32 (9/73) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi42 : (42:ℕ).totient = 12 := by
  rw [show (42:ℕ)=2*21 by decide,Nat.totient_mul (by decide : Nat.Coprime 2 21),phi2,phi21]

private theorem s42 : S 42=(100609/13860:ℝ) := by
  rw [step 41,s41,phi42] <;> norm_num

private theorem fit42 : Fits 42 := by
  refine row 42 (100609/13860) (6931471803/2000000000) s42 (le_trans ?_ (lower 42 5 0 32 (5/37) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi43 : (43:ℕ).totient = 42 := by
  exact Nat.totient_prime (by norm_num : Nat.Prime 43)

private theorem s43 : S 43=(100939/13860:ℝ) := by
  rw [step 42,s42,phi43] <;> norm_num

private theorem fit43 : Fits 43 := by
  refine row 43 (100939/13860) (3759069234833/1000000000000) s43 (le_trans ?_ (lower 43 5 1 32 (11/75) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi44 : (44:ℕ).totient = 20 := by
  rw [show (44:ℕ)=4*11 by decide,Nat.totient_mul (by decide : Nat.Coprime 4 11),phi4,phi11]

private theorem s44 : S 44=(25408/3465:ℝ) := by
  rw [step 43,s43,phi44] <;> norm_num

private theorem fit44 : Fits 44 := by
  refine row 44 (25408/3465) (236345335949/62500000000) s44 (le_trans ?_ (lower 44 5 1 32 (3/19) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi45 : (45:ℕ).totient = 24 := by
  rw [show (45:ℕ)=9*5 by decide,Nat.totient_mul (by decide : Nat.Coprime 9 5),phi9,phi5]

private theorem s45 : S 45=(204419/27720:ℝ) := by
  rw [step 44,s44,phi45] <;> norm_num

private theorem fit45 : Fits 45 := by
  refine row 45 (204419/27720) (1901699119581/500000000000) s45 (le_trans ?_ (lower 45 5 1 32 (13/77) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi46 : (46:ℕ).totient = 22 := by
  rw [show (46:ℕ)=2*23 by decide,Nat.totient_mul (by decide : Nat.Coprime 2 23),phi2,phi23]

private theorem s46 : S 46=(205679/27720:ℝ) := by
  rw [step 45,s45,phi46] <;> norm_num

private theorem fit46 : Fits 46 := by
  refine row 46 (205679/27720) (1912355130237/500000000000) s46 (le_trans ?_ (lower 46 5 1 32 (7/39) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi47 : (47:ℕ).totient = 46 := by
  exact Nat.totient_prime (by norm_num : Nat.Prime 47)

private theorem s47 : S 47=(4744477/637560:ℝ) := by
  rw [step 46,s46,phi47] <;> norm_num

private theorem fit47 : Fits 47 := by
  refine row 47 (4744477/637560) (3845482736943/1000000000000) s47 (le_trans ?_ (lower 47 5 1 32 (15/79) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi48 : (48:ℕ).totient = 16 := by
  rw [show (48:ℕ)=16*3 by decide,Nat.totient_mul (by decide : Nat.Coprime 16 3),phi16,phi3]

private theorem s48 : S 48=(9568649/1275120:ℝ) := by
  rw [step 47,s47,phi48] <;> norm_num

private theorem fit48 : Fits 48 := by
  refine row 48 (9568649/1275120) (7731471803/2000000000) s48 (le_trans ?_ (lower 48 5 1 32 (1/5) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi49 : (49:ℕ).totient = 42 := by
  rw [show (49:ℕ)=7^(1+1) by decide,Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 7)] <;> decide

private theorem s49 : S 49=(1371287/182160:ℝ) := by
  rw [step 48,s48,phi49] <;> norm_num

private theorem fit49 : Fits 49 := by
  refine row 49 (1371287/182160) (3885488987919/1000000000000) s49 (le_trans ?_ (lower 49 5 1 32 (17/81) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi50 : (50:ℕ).totient = 20 := by
  rw [show (50:ℕ)=2*25 by decide,Nat.totient_mul (by decide : Nat.Coprime 2 25),phi2,phi25]

private theorem s50 : S 50=(276079/36432:ℝ) := by
  rw [step 49,s49,phi50] <;> norm_num

private theorem fit50 : Fits 50 := by
  refine row 50 (276079/36432) (3904760291743/1000000000000) s50 (le_trans ?_ (lower 50 5 1 32 (9/41) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi51 : (51:ℕ).totient = 32 := by
  rw [show (51:ℕ)=3*17 by decide,Nat.totient_mul (by decide : Nat.Coprime 3 17),phi3,phi17]

private theorem s51 : S 51=(554435/72864:ℝ) := by
  rw [step 50,s50,phi51] <;> norm_num

private theorem fit51 : Fits 51 := by
  refine row 51 (554435/72864) (3923567226801/1000000000000) s51 (le_trans ?_ (lower 51 5 1 32 (19/83) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi52 : (52:ℕ).totient = 24 := by
  rw [show (52:ℕ)=4*13 by decide,Nat.totient_mul (by decide : Nat.Coprime 4 13),phi4,phi13]

private theorem s52 : S 52=(557471/72864:ℝ) := by
  rw [step 51,s51,phi52] <;> norm_num

private theorem fit52 : Fits 52 := by
  refine row 52 (557471/72864) (394192637769/100000000000) s52 (le_trans ?_ (lower 52 5 1 32 (5/21) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi53 : (53:ℕ).totient = 52 := by
  exact Nat.totient_prime (by norm_num : Nat.Prime 53)

private theorem s53 : S 53=(7265339/947232:ℝ) := by
  rw [step 52,s52,phi53] <;> norm_num

private theorem fit53 : Fits 53 := by
  refine row 53 (7265339/947232) (1979926774279/500000000000) s53 (le_trans ?_ (lower 53 5 1 32 (21/85) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi54 : (54:ℕ).totient = 18 := by
  rw [show (54:ℕ)=2*27 by decide,Nat.totient_mul (by decide : Nat.Coprime 2 27),phi2,phi27]

private theorem s54 : S 54=(813107/105248:ℝ) := by
  rw [step 53,s53,phi54] <;> norm_num

private theorem fit54 : Fits 54 := by
  refine row 54 (813107/105248) (994340952119/250000000000) s54 (le_trans ?_ (lower 54 5 1 32 (11/43) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi55 : (55:ℕ).totient = 40 := by
  rw [show (55:ℕ)=5*11 by decide,Nat.totient_mul (by decide : Nat.Coprime 5 11),phi5,phi11]

private theorem s55 : S 55=(4078691/526240:ℝ) := by
  rw [step 54,s54,phi55] <;> norm_num

private theorem fit55 : Fits 55 := by
  refine row 55 (4078691/526240) (3994471533683/1000000000000) s55 (le_trans ?_ (lower 55 5 1 32 (23/87) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi56 : (56:ℕ).totient = 24 := by
  rw [show (56:ℕ)=8*7 by decide,Nat.totient_mul (by decide : Nat.Coprime 8 7),phi8,phi7]

private theorem s56 : S 56=(12301853/1578720:ℝ) := by
  rw [step 55,s55,phi56] <;> norm_num

private theorem fit56 : Fits 56 := by
  refine row 56 (12301853/1578720) (2005595223477/500000000000) s56 (le_trans ?_ (lower 56 5 1 32 (3/11) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi57 : (57:ℕ).totient = 36 := by
  rw [show (57:ℕ)=3*19 by decide,Nat.totient_mul (by decide : Nat.Coprime 3 19),phi3,phi19]

private theorem s57 : S 57=(37037119/4736160:ℝ) := by
  rw [step 56,s56,phi57] <;> norm_num

private theorem fit57 : Fits 57 := by
  refine row 57 (37037119/4736160) (1006883413577/250000000000) s57 (le_trans ?_ (lower 57 5 1 32 (25/89) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi58 : (58:ℕ).totient = 28 := by
  rw [show (58:ℕ)=2*29 by decide,Nat.totient_mul (by decide : Nat.Coprime 2 29),phi2,phi29]

private theorem s58 : S 58=(260443873/33153120:ℝ) := by
  rw [step 57,s57,phi58] <;> norm_num

private theorem fit58 : Fits 58 := by
  refine row 58 (260443873/33153120) (4043513679277/1000000000000) s58 (le_trans ?_ (lower 58 5 1 32 (13/45) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi59 : (59:ℕ).totient = 58 := by
  exact Nat.totient_prime (by norm_num : Nat.Prime 59)

private theorem s59 : S 59=(7569448877/961440480:ℝ) := by
  rw [step 58,s58,phi59] <;> norm_num

private theorem fit59 : Fits 59 := by
  refine row 59 (7569448877/961440480) (2029571247453/500000000000) s59 (le_trans ?_ (lower 59 5 1 32 (27/91) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi60 : (60:ℕ).totient = 16 := by
  rw [show (60:ℕ)=4*15 by decide,Nat.totient_mul (by decide : Nat.Coprime 4 15),phi4,phi15]

private theorem s60 : S 60=(7629538907/961440480:ℝ) := by
  rw [step 59,s59,phi60] <;> norm_num

private theorem fit60 : Fits 60 := by
  refine row 60 (7629538907/961440480) (4074431553673/1000000000000) s60 (le_trans ?_ (lower 60 5 1 32 (7/23) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi61 : (61:ℕ).totient = 60 := by
  exact Nat.totient_prime (by norm_num : Nat.Prime 61)

private theorem s61 : S 61=(1529112583/192288096:ℝ) := by
  rw [step 60,s60,phi61] <;> norm_num

private theorem fit61 : Fits 61 := by
  refine row 61 (1529112583/192288096) (2044695907739/500000000000) s61 (le_trans ?_ (lower 61 5 1 32 (29/93) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi62 : (62:ℕ).totient = 30 := by
  rw [show (62:ℕ)=2*31 by decide,Nat.totient_mul (by decide : Nat.Coprime 2 31),phi2,phi31]

private theorem s62 : S 62=(7677610931/961440480:ℝ) := by
  rw [step 61,s61,phi62] <;> norm_num

private theorem fit62 : Fits 62 := by
  refine row 62 (7677610931/961440480) (51300422173/12500000000) s62 (le_trans ?_ (lower 62 5 1 32 (15/47) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi63 : (63:ℕ).totient = 36 := by
  rw [show (63:ℕ)=9*7 by decide,Nat.totient_mul (by decide : Nat.Coprime 9 7),phi9,phi7]

private theorem s63 : S 63=(7704317611/961440480:ℝ) := by
  rw [step 62,s62,phi63] <;> norm_num

private theorem fit63 : Fits 63 := by
  refine row 63 (7704317611/961440480) (4118367480447/1000000000000) s63 (le_trans ?_ (lower 63 5 1 32 (31/95) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi64 : (64:ℕ).totient = 32 := by
  rw [show (64:ℕ)=2^(5+1) by decide,Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 2)] <;> decide

private theorem s64 : S 64=(3867181313/480720240:ℝ) := by
  rw [step 63,s63,phi64] <;> norm_num

private theorem fit64 : Fits 64 := by
  refine row 64 (3867181313/480720240) (20794415409/5000000000) s64 (le_trans ?_ (lower 64 6 0 64 (0) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi65 : (65:ℕ).totient = 48 := by
  rw [show (65:ℕ)=5*13 by decide,Nat.totient_mul (by decide : Nat.Coprime 5 13),phi5,phi13]

private theorem s65 : S 65=(1938598159/240360120:ℝ) := by
  rw [step 64,s64,phi65] <;> norm_num

private theorem fit65 : Fits 65 := by
  refine row 65 (1938598159/240360120) (20794415409/5000000000) s65 (le_trans ?_ (lower 65 6 0 64 (1/129) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi66 : (66:ℕ).totient = 20 := by
  rw [show (66:ℕ)=2*33 by decide,Nat.totient_mul (by decide : Nat.Coprime 2 33),phi2,phi33]

private theorem s66 : S 66=(390123233/48072024:ℝ) := by
  rw [step 65,s65,phi66] <;> norm_num

private theorem fit66 : Fits 66 := by
  refine row 66 (390123233/48072024) (20794415409/5000000000) s66 (le_trans ?_ (lower 66 6 0 64 (1/65) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi67 : (67:ℕ).totient = 66 := by
  exact Nat.totient_prime (by norm_num : Nat.Prime 67)

private theorem s67 : S 67=(390851597/48072024:ℝ) := by
  rw [step 66,s66,phi67] <;> norm_num

private theorem fit67 : Fits 67 := by
  refine row 67 (390851597/48072024) (20794415409/5000000000) s67 (le_trans ?_ (lower 67 6 0 64 (3/131) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi68 : (68:ℕ).totient = 32 := by
  rw [show (68:ℕ)=4*17 by decide,Nat.totient_mul (by decide : Nat.Coprime 4 17),phi4,phi17]

private theorem s68 : S 68=(1569415391/192288096:ℝ) := by
  rw [step 67,s67,phi68] <;> norm_num

private theorem fit68 : Fits 68 := by
  refine row 68 (1569415391/192288096) (20794415409/5000000000) s68 (le_trans ?_ (lower 68 6 0 64 (1/33) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi69 : (69:ℕ).totient = 44 := by
  rw [show (69:ℕ)=3*23 by decide,Nat.totient_mul (by decide : Nat.Coprime 3 23),phi3,phi23]

private theorem s69 : S 69=(1573785575/192288096:ℝ) := by
  rw [step 68,s68,phi69] <;> norm_num

private theorem fit69 : Fits 69 := by
  refine row 69 (1573785575/192288096) (20794415409/5000000000) s69 (le_trans ?_ (lower 69 6 0 64 (5/133) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi70 : (70:ℕ).totient = 24 := by
  rw [show (70:ℕ)=2*35 by decide,Nat.totient_mul (by decide : Nat.Coprime 2 35),phi2,phi35]

private theorem s70 : S 70=(1581797579/192288096:ℝ) := by
  rw [step 69,s69,phi70] <;> norm_num

private theorem fit70 : Fits 70 := by
  refine row 70 (1581797579/192288096) (20794415409/5000000000) s70 (le_trans ?_ (lower 70 6 0 64 (3/67) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi71 : (71:ℕ).totient = 70 := by
  exact Nat.totient_prime (by norm_num : Nat.Prime 71)

private theorem s71 : S 71=(1131817537/137348640:ℝ) := by
  rw [step 70,s70,phi71] <;> norm_num

private theorem fit71 : Fits 71 := by
  refine row 71 (1131817537/137348640) (20794415409/5000000000) s71 (le_trans ?_ (lower 71 6 0 64 (7/135) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi72 : (72:ℕ).totient = 24 := by
  rw [show (72:ℕ)=8*9 by decide,Nat.totient_mul (by decide : Nat.Coprime 8 9),phi8,phi9]

private theorem s72 : S 72=(1137540397/137348640:ℝ) := by
  rw [step 71,s71,phi72] <;> norm_num

private theorem fit72 : Fits 72 := by
  refine row 72 (1137540397/137348640) (20794415409/5000000000) s72 (le_trans ?_ (lower 72 6 0 64 (1/17) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi73 : (73:ℕ).totient = 72 := by
  exact Nat.totient_prime (by norm_num : Nat.Prime 73)

private theorem s73 : S 73=(1139448017/137348640:ℝ) := by
  rw [step 72,s72,phi73] <;> norm_num

private theorem fit73 : Fits 73 := by
  refine row 73 (1139448017/137348640) (20794415409/5000000000) s73 (le_trans ?_ (lower 73 6 0 64 (9/137) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi74 : (74:ℕ).totient = 36 := by
  rw [show (74:ℕ)=2*37 by decide,Nat.totient_mul (by decide : Nat.Coprime 2 37),phi2,phi37]

private theorem s74 : S 74=(1143263257/137348640:ℝ) := by
  rw [step 73,s73,phi74] <;> norm_num

private theorem fit74 : Fits 74 := by
  refine row 74 (1143263257/137348640) (20794415409/5000000000) s74 (le_trans ?_ (lower 74 6 0 64 (5/69) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi75 : (75:ℕ).totient = 40 := by
  rw [show (75:ℕ)=3*25 by decide,Nat.totient_mul (by decide : Nat.Coprime 3 25),phi3,phi25]

private theorem s75 : S 75=(1146696973/137348640:ℝ) := by
  rw [step 74,s74,phi75] <;> norm_num

private theorem fit75 : Fits 75 := by
  refine row 75 (1146696973/137348640) (20794415409/5000000000) s75 (le_trans ?_ (lower 75 6 0 64 (11/139) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi76 : (76:ℕ).totient = 36 := by
  rw [show (76:ℕ)=4*19 by decide,Nat.totient_mul (by decide : Nat.Coprime 4 19),phi4,phi19]

private theorem s76 : S 76=(383504071/45782880:ℝ) := by
  rw [step 75,s75,phi76] <;> norm_num

private theorem fit76 : Fits 76 := by
  refine row 76 (383504071/45782880) (20794415409/5000000000) s76 (le_trans ?_ (lower 76 6 0 64 (3/35) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi77 : (77:ℕ).totient = 60 := by
  rw [show (77:ℕ)=7*11 by decide,Nat.totient_mul (by decide : Nat.Coprime 7 11),phi7,phi11]

private theorem s77 : S 77=(384267119/45782880:ℝ) := by
  rw [step 76,s76,phi77] <;> norm_num

private theorem fit77 : Fits 77 := by
  refine row 77 (384267119/45782880) (108582006123/25000000000) s77 (le_trans ?_ (lower 77 6 1 64 (13/141) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi78 : (78:ℕ).totient = 24 := by
  rw [show (78:ℕ)=2*39 by decide,Nat.totient_mul (by decide : Nat.Coprime 2 39),phi2,phi39]

private theorem s78 : S 78=(128724913/15260960:ℝ) := by
  rw [step 77,s77,phi78] <;> norm_num

private theorem fit78 : Fits 78 := by
  refine row 78 (128724913/15260960) (4356066180391/1000000000000) s78 (le_trans ?_ (lower 78 6 1 64 (7/71) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi79 : (79:ℕ).totient = 78 := by
  exact Nat.totient_prime (by norm_num : Nat.Prime 79)

private theorem s79 : S 79=(386761699/45782880:ℝ) := by
  rw [step 78,s78,phi79] <;> norm_num

private theorem fit79 : Fits 79 := by
  refine row 79 (386761699/45782880) (436867329159/100000000000) s79 (le_trans ?_ (lower 79 6 1 64 (15/143) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi80 : (80:ℕ).totient = 32 := by
  rw [show (80:ℕ)=16*5 by decide,Nat.totient_mul (by decide : Nat.Coprime 16 5),phi16,phi5]

private theorem s80 : S 80=(194096207/22891440:ℝ) := by
  rw [step 79,s79,phi80] <;> norm_num

private theorem fit80 : Fits 80 := by
  refine row 80 (194096207/22891440) (2190552652011/500000000000) s80 (le_trans ?_ (lower 80 6 1 64 (1/9) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi81 : (81:ℕ).totient = 54 := by
  rw [show (81:ℕ)=3^(3+1) by decide,Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 3)] <;> decide

private theorem s81 : S 81=(1750681103/206022960:ℝ) := by
  rw [step 80,s80,phi81] <;> norm_num

private theorem fit81 : Fits 81 := by
  refine row 81 (1750681103/206022960) (219668292021/50000000000) s81 (le_trans ?_ (lower 81 6 1 64 (17/145) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi82 : (82:ℕ).totient = 40 := by
  rw [show (82:ℕ)=2*41 by decide,Nat.totient_mul (by decide : Nat.Coprime 2 41),phi2,phi41]

private theorem s82 : S 82=(1755831677/206022960:ℝ) := by
  rw [step 81,s81,phi82] <;> norm_num

private theorem fit82 : Fits 82 := by
  refine row 82 (1755831677/206022960) (881091684853/200000000000) s82 (le_trans ?_ (lower 82 6 1 64 (9/73) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi83 : (83:ℕ).totient = 82 := by
  exact Nat.totient_prime (by norm_num : Nat.Prime 83)

private theorem s83 : S 83=(72092110237/8446941360:ℝ) := by
  rw [step 82,s82,phi83] <;> norm_num

private theorem fit83 : Fits 83 := by
  refine row 83 (72092110237/8446941360) (110434662079/25000000000) s83 (le_trans ?_ (lower 83 6 1 64 (19/147) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi84 : (84:ℕ).totient = 24 := by
  rw [show (84:ℕ)=4*21 by decide,Nat.totient_mul (by decide : Nat.Coprime 4 21),phi4,phi21]

private theorem s84 : S 84=(72444066127/8446941360:ℝ) := by
  rw [step 83,s83,phi84] <;> norm_num

private theorem fit84 : Fits 84 := by
  refine row 84 (72444066127/8446941360) (442915335207/100000000000) s84 (le_trans ?_ (lower 84 6 1 64 (5/37) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi85 : (85:ℕ).totient = 64 := by
  rw [show (85:ℕ)=5*17 by decide,Nat.totient_mul (by decide : Nat.Coprime 5 17),phi5,phi17]

private theorem s85 : S 85=(290304198343/33787765440:ℝ) := by
  rw [step 84,s84,phi85] <;> norm_num

private theorem fit85 : Fits 85 := by
  refine row 85 (290304198343/33787765440) (444076227643/100000000000) s85 (le_trans ?_ (lower 85 6 1 64 (21/149) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi86 : (86:ℕ).totient = 42 := by
  rw [show (86:ℕ)=2*43 by decide,Nat.totient_mul (by decide : Nat.Coprime 2 43),phi2,phi43]

private theorem s86 : S 86=(2037760682641/236514358080:ℝ) := by
  rw [step 85,s85,phi86] <;> norm_num

private theorem fit86 : Fits 86 := by
  refine row 86 (2037760682641/236514358080) (4452216415133/1000000000000) s86 (le_trans ?_ (lower 86 6 1 64 (11/75) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi87 : (87:ℕ).totient = 56 := by
  rw [show (87:ℕ)=3*29 by decide,Nat.totient_mul (by decide : Nat.Coprime 3 29),phi3,phi29]

private theorem s87 : S 87=(291712021903/33787765440:ℝ) := by
  rw [step 86,s86,phi87] <;> norm_num

private theorem fit87 : Fits 87 := by
  refine row 87 (291712021903/33787765440) (4463518843389/1000000000000) s87 (le_trans ?_ (lower 87 6 1 64 (23/151) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi88 : (88:ℕ).totient = 40 := by
  rw [show (88:ℕ)=8*11 by decide,Nat.totient_mul (by decide : Nat.Coprime 8 11),phi8,phi11]

private theorem s88 : S 88=(292556716039/33787765440:ℝ) := by
  rw [step 87,s87,phi88] <;> norm_num

private theorem fit88 : Fits 88 := by
  refine row 88 (292556716039/33787765440) (1118668138871/250000000000) s88 (le_trans ?_ (lower 88 6 1 64 (3/19) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi89 : (89:ℕ).totient = 88 := by
  exact Nat.totient_prime (by norm_num : Nat.Prime 89)

private theorem s89 : S 89=(292940667919/33787765440:ℝ) := by
  rw [step 88,s88,phi89] <;> norm_num

private theorem fit89 : Fits 89 := by
  refine row 89 (292940667919/33787765440) (224284023371/50000000000) s89 (le_trans ?_ (lower 89 6 1 64 (25/153) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi90 : (90:ℕ).totient = 24 := by
  rw [show (90:ℕ)=2*45 by decide,Nat.totient_mul (by decide : Nat.Coprime 2 45),phi2,phi45]

private theorem s90 : S 90=(294348491479/33787765440:ℝ) := by
  rw [step 89,s89,phi90] <;> norm_num

private theorem fit90 : Fits 90 := by
  refine row 90 (294348491479/33787765440) (2248272709731/500000000000) s90 (le_trans ?_ (lower 90 6 1 64 (13/77) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi91 : (91:ℕ).totient = 72 := by
  rw [show (91:ℕ)=7*13 by decide,Nat.totient_mul (by decide : Nat.Coprime 7 13),phi7,phi13]

private theorem s91 : S 91=(294817765999/33787765440:ℝ) := by
  rw [step 90,s90,phi91] <;> norm_num

private theorem fit91 : Fits 91 := by
  refine row 91 (294817765999/33787765440) (2253635089287/500000000000) s91 (le_trans ?_ (lower 91 6 1 64 (27/155) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi92 : (92:ℕ).totient = 44 := by
  rw [show (92:ℕ)=4*23 by decide,Nat.totient_mul (by decide : Nat.Coprime 4 23),phi4,phi23]

private theorem s92 : S 92=(295585669759/33787765440:ℝ) := by
  rw [step 91,s91,phi92] <;> norm_num

private theorem fit92 : Fits 92 := by
  refine row 92 (295585669759/33787765440) (2258928720387/500000000000) s92 (le_trans ?_ (lower 92 6 1 64 (7/39) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi93 : (93:ℕ).totient = 60 := by
  rw [show (93:ℕ)=3*31 by decide,Nat.totient_mul (by decide : Nat.Coprime 3 31),phi3,phi31]

private theorem s93 : S 93=(296148799183/33787765440:ℝ) := by
  rw [step 92,s92,phi93] <;> norm_num

private theorem fit93 : Fits 93 := by
  refine row 93 (296148799183/33787765440) (283019364587/62500000000) s93 (le_trans ?_ (lower 93 6 1 64 (29/157) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi94 : (94:ℕ).totient = 46 := by
  rw [show (94:ℕ)=2*47 by decide,Nat.totient_mul (by decide : Nat.Coprime 2 47),phi2,phi47]

private theorem s94 : S 94=(296883315823/33787765440:ℝ) := by
  rw [step 93,s93,phi94] <;> norm_num

private theorem fit94 : Fits 94 := by
  refine row 94 (296883315823/33787765440) (4538629917243/1000000000000) s94 (le_trans ?_ (lower 94 6 1 64 (15/79) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi95 : (95:ℕ).totient = 72 := by
  rw [show (95:ℕ)=5*19 by decide,Nat.totient_mul (by decide : Nat.Coprime 5 19),phi5,phi19]

private theorem s95 : S 95=(297352590343/33787765440:ℝ) := by
  rw [step 94,s94,phi95] <;> norm_num

private theorem fit95 : Fits 95 := by
  refine row 95 (297352590343/33787765440) (2274410094359/500000000000) s95 (le_trans ?_ (lower 95 6 1 64 (31/159) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi96 : (96:ℕ).totient = 32 := by
  rw [show (96:ℕ)=32*3 by decide,Nat.totient_mul (by decide : Nat.Coprime 32 3),phi32,phi3]

private theorem s96 : S 96=(298408458013/33787765440:ℝ) := by
  rw [step 95,s95,phi96] <;> norm_num

private theorem fit96 : Fits 96 := by
  refine row 96 (298408458013/33787765440) (22794415409/5000000000) s96 (le_trans ?_ (lower 96 6 1 64 (1/5) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi97 : (97:ℕ).totient = 96 := by
  exact Nat.totient_prime (by norm_num : Nat.Prime 97)

private theorem s97 : S 97=(298760413903/33787765440:ℝ) := by
  rw [step 96,s96,phi97] <;> norm_num

private theorem fit97 : Fits 97 := by
  refine row 97 (298760413903/33787765440) (2284410484999/500000000000) s97 (le_trans ?_ (lower 97 6 1 64 (33/161) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi98 : (98:ℕ).totient = 42 := by
  rw [show (98:ℕ)=2*49 by decide,Nat.totient_mul (by decide : Nat.Coprime 2 49),phi2,phi49]

private theorem s98 : S 98=(2096954191561/236514358080:ℝ) := by
  rw [step 97,s97,phi98] <;> norm_num

private theorem fit98 : Fits 98 := by
  refine row 98 (2096954191561/236514358080) (4578636168219/1000000000000) s98 (le_trans ?_ (lower 98 6 1 64 (17/81) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi99 : (99:ℕ).totient = 60 := by
  rw [show (99:ℕ)=9*11 by decide,Nat.totient_mul (by decide : Nat.Coprime 9 11),phi9,phi11]

private theorem s99 : S 99=(2100896097529/236514358080:ℝ) := by
  rw [step 98,s98,phi99] <;> norm_num

private theorem fit99 : Fits 99 := by
  refine row 99 (2100896097529/236514358080) (28677068341/6250000000) s99 (le_trans ?_ (lower 99 6 1 64 (35/163) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi100 : (100:ℕ).totient = 40 := by
  rw [show (100:ℕ)=4*25 by decide,Nat.totient_mul (by decide : Nat.Coprime 4 25),phi4,phi25]

private theorem s100 : S 100=(2106808956481/236514358080:ℝ) := by
  rw [step 99,s99,phi100] <;> norm_num

private theorem fit100 : Fits 100 := by
  refine row 100 (2106808956481/236514358080) (4597907472043/1000000000000) s100 (le_trans ?_ (lower 100 6 1 64 (9/41) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi101 : (101:ℕ).totient = 100 := by
  exact Nat.totient_prime (by norm_num : Nat.Prime 101)

private theorem s101 : S 101=(10545870500309/1182571790400:ℝ) := by
  rw [step 100,s100,phi101] <;> norm_num

private theorem fit101 : Fits 101 := by
  refine row 101 (10545870500309/1182571790400) (1151841982571/250000000000) s101 (le_trans ?_ (lower 101 6 1 64 (37/165) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi102 : (102:ℕ).totient = 32 := by
  rw [show (102:ℕ)=2*51 by decide,Nat.totient_mul (by decide : Nat.Coprime 2 51),phi2,phi51]

private theorem s102 : S 102=(10582825868759/1182571790400:ℝ) := by
  rw [step 101,s101,phi102] <;> norm_num

private theorem fit102 : Fits 102 := by
  refine row 102 (10582825868759/1182571790400) (4616714407101/1000000000000) s102 (le_trans ?_ (lower 102 6 1 64 (19/83) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi103 : (103:ℕ).totient = 102 := by
  exact Nat.totient_prime (by norm_num : Nat.Prime 103)

private theorem s103 : S 103=(180105135067303/20103720436800:ℝ) := by
  rw [step 102,s102,phi103] <;> norm_num

private theorem fit103 : Fits 103 := by
  refine row 103 (180105135067303/20103720436800) (4625948950063/1000000000000) s103 (le_trans ?_ (lower 103 6 1 64 (39/167) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi104 : (104:ℕ).totient = 48 := by
  rw [show (104:ℕ)=8*13 by decide,Nat.totient_mul (by decide : Nat.Coprime 8 13),phi8,phi13]

private theorem s104 : S 104=(180523962576403/20103720436800:ℝ) := by
  rw [step 103,s103,phi104] <;> norm_num

private theorem fit104 : Fits 104 := by
  refine row 104 (180523962576403/20103720436800) (463507355799/100000000000) s104 (le_trans ?_ (lower 104 6 1 64 (5/21) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi105 : (105:ℕ).totient = 48 := by
  rw [show (105:ℕ)=3*35 by decide,Nat.totient_mul (by decide : Nat.Coprime 3 35),phi3,phi35]

private theorem s105 : S 105=(180942790085503/20103720436800:ℝ) := by
  rw [step 104,s104,phi105] <;> norm_num

private theorem fit105 : Fits 105 := by
  refine row 105 (180942790085503/20103720436800) (4644090182391/1000000000000) s105 (le_trans ?_ (lower 105 6 1 64 (41/169) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi106 : (106:ℕ).totient = 52 := by
  rw [show (106:ℕ)=2*53 by decide,Nat.totient_mul (by decide : Nat.Coprime 2 53),phi2,phi53]

private theorem s106 : S 106=(181329400093903/20103720436800:ℝ) := by
  rw [step 105,s105,phi106] <;> norm_num

private theorem fit106 : Fits 106 := by
  refine row 106 (181329400093903/20103720436800) (2326500364429/500000000000) s106 (le_trans ?_ (lower 106 6 1 64 (21/85) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi107 : (107:ℕ).totient = 106 := by
  exact Nat.totient_prime (by norm_num : Nat.Prime 107)

private theorem s107 : S 107=(9620510065195259/1065497183150400:ℝ) := by
  rw [step 106,s106,phi107] <;> norm_num

private theorem fit107 : Fits 107 := by
  refine row 107 (9620510065195259/1065497183150400) (582725882301/125000000000) s107 (le_trans ?_ (lower 107 6 1 64 (43/171) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi108 : (108:ℕ).totient = 36 := by
  rw [show (108:ℕ)=4*27 by decide,Nat.totient_mul (by decide : Nat.Coprime 4 27),phi4,phi27]

private theorem s108 : S 108=(9650107209171659/1065497183150400:ℝ) := by
  rw [step 107,s107,phi108] <;> norm_num

private theorem fit108 : Fits 108 := by
  refine row 108 (9650107209171659/1065497183150400) (583813873597/125000000000) s108 (le_trans ?_ (lower 108 6 1 64 (11/43) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi109 : (109:ℕ).totient = 108 := by
  exact Nat.totient_prime (by norm_num : Nat.Prime 109)

private theorem s109 : S 109=(1073330324870051/118388575905600:ℝ) := by
  rw [step 108,s108,phi109] <;> norm_num

private theorem fit109 : Fits 109 := by
  refine row 109 (1073330324870051/118388575905600) (584889286959/125000000000) s109 (le_trans ?_ (lower 109 6 1 64 (45/173) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi110 : (110:ℕ).totient = 40 := by
  rw [show (110:ℕ)=2*55 by decide,Nat.totient_mul (by decide : Nat.Coprime 2 55),phi2,phi55]

private theorem s110 : S 110=(1076290039267691/118388575905600:ℝ) := by
  rw [step 109,s109,phi110] <;> norm_num

private theorem fit110 : Fits 110 := by
  refine row 110 (1076290039267691/118388575905600) (4687618713983/1000000000000) s110 (le_trans ?_ (lower 110 6 1 64 (23/87) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi111 : (111:ℕ).totient = 72 := by
  rw [show (111:ℕ)=3*37 by decide,Nat.totient_mul (by decide : Nat.Coprime 3 37),phi3,phi37]

private theorem s111 : S 111=(3233802975132473/355165727716800:ℝ) := by
  rw [step 110,s110,phi111] <;> norm_num

private theorem fit111 : Fits 111 := by
  refine row 111 (3233802975132473/355165727716800) (2348012969471/500000000000) s111 (le_trans ?_ (lower 111 6 1 64 (47/175) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi112 : (112:ℕ).totient = 48 := by
  rw [show (112:ℕ)=16*7 by decide,Nat.totient_mul (by decide : Nat.Coprime 16 7),phi16,phi7]

private theorem s112 : S 112=(3241202261126573/355165727716800:ℝ) := by
  rw [step 111,s111,phi112] <;> norm_num

private theorem fit112 : Fits 112 := by
  refine row 112 (3241202261126573/355165727716800) (2352168813627/500000000000) s112 (le_trans ?_ (lower 112 6 1 64 (3/11) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi113 : (113:ℕ).totient = 112 := by
  exact Nat.totient_prime (by norm_num : Nat.Prime 113)

private theorem s113 : S 113=(3244373383695473/355165727716800:ℝ) := by
  rw [step 112,s112,phi113] <;> norm_num

private theorem fit113 : Fits 113 := by
  refine row 113 (3244373383695473/355165727716800) (589069424773/125000000000) s113 (le_trans ?_ (lower 113 6 1 64 (49/177) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi114 : (114:ℕ).totient = 36 := by
  rw [show (114:ℕ)=2*57 by decide,Nat.totient_mul (by decide : Nat.Coprime 2 57),phi2,phi57]

private theorem s114 : S 114=(1084746366118091/118388575905600:ℝ) := by
  rw [step 113,s113,phi114] <;> norm_num

private theorem fit114 : Fits 114 := by
  refine row 114 (1084746366118091/118388575905600) (295042552163/62500000000) s114 (le_trans ?_ (lower 114 6 1 64 (25/89) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi115 : (115:ℕ).totient = 88 := by
  rw [show (115:ℕ)=5*23 by decide,Nat.totient_mul (by decide : Nat.Coprime 5 23),phi5,phi23]

private theorem s115 : S 115=(1086091690844291/118388575905600:ℝ) := by
  rw [step 114,s114,phi115] <;> norm_num

private theorem fit115 : Fits 115 := by
  refine row 115 (1086091690844291/118388575905600) (2364357742017/500000000000) s115 (le_trans ?_ (lower 115 6 1 64 (51/179) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi116 : (116:ℕ).totient = 56 := by
  rw [show (116:ℕ)=4*29 by decide,Nat.totient_mul (by decide : Nat.Coprime 4 29),phi4,phi29]

private theorem s116 : S 116=(1088205772556891/118388575905600:ℝ) := by
  rw [step 115,s115,phi116] <;> norm_num

private theorem fit116 : Fits 116 := by
  refine row 116 (1088205772556891/118388575905600) (4736660859577/1000000000000) s116 (le_trans ?_ (lower 116 6 1 64 (13/45) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi117 : (117:ℕ).totient = 72 := by
  rw [show (117:ℕ)=9*13 by decide,Nat.totient_mul (by decide : Nat.Coprime 9 13),phi9,phi13]

private theorem s117 : S 117=(3269550175000073/355165727716800:ℝ) := by
  rw [step 116,s116,phi117] <;> norm_num

private theorem fit117 : Fits 117 := by
  refine row 117 (3269550175000073/355165727716800) (1186129610229/250000000000) s117 (le_trans ?_ (lower 117 6 1 64 (53/181) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi118 : (118:ℕ).totient = 58 := by
  rw [show (118:ℕ)=2*59 by decide,Nat.totient_mul (by decide : Nat.Coprime 2 59),phi2,phi59]

private theorem s118 : S 118=(3275673722029673/355165727716800:ℝ) := by
  rw [step 117,s117,phi118] <;> norm_num

private theorem fit118 : Fits 118 := by
  refine row 118 (3275673722029673/355165727716800) (2376144837603/500000000000) s118 (le_trans ?_ (lower 118 6 1 64 (27/91) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi119 : (119:ℕ).totient = 96 := by
  rw [show (119:ℕ)=7*17 by decide,Nat.totient_mul (by decide : Nat.Coprime 7 17),phi7,phi17]

private theorem s119 : S 119=(3279373365026723/355165727716800:ℝ) := by
  rw [step 118,s118,phi119] <;> norm_num

private theorem fit119 : Fits 119 := by
  refine row 119 (3279373365026723/355165727716800) (2379987988987/500000000000) s119 (le_trans ?_ (lower 119 6 1 64 (55/183) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi120 : (120:ℕ).totient = 32 := by
  rw [show (120:ℕ)=8*15 by decide,Nat.totient_mul (by decide : Nat.Coprime 8 15),phi8,phi15]

private theorem s120 : S 120=(3290472294017873/355165727716800:ℝ) := by
  rw [step 119,s119,phi120] <;> norm_num

private theorem fit120 : Fits 120 := by
  refine row 120 (3290472294017873/355165727716800) (4767578733973/1000000000000) s120 (le_trans ?_ (lower 120 6 1 64 (7/23) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi121 : (121:ℕ).totient = 110 := by
  rw [show (121:ℕ)=11^(1+1) by decide,Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 11)] <;> decide

private theorem s121 : S 121=(299427370305523/32287793428800:ℝ) := by
  rw [step 120,s120,phi121] <;> norm_num

private theorem fit121 : Fits 121 := by
  refine row 121 (299427370305523/32287793428800) (149221853063/31250000000) s121 (le_trans ?_ (lower 121 6 1 64 (57/185) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi122 : (122:ℕ).totient = 60 := by
  rw [show (122:ℕ)=2*61 by decide,Nat.totient_mul (by decide : Nat.Coprime 2 61),phi2,phi61]

private theorem s122 : S 122=(299965500196003/32287793428800:ℝ) := by
  rw [step 121,s121,phi122] <;> norm_num

private theorem fit122 : Fits 122 := by
  refine row 122 (299965500196003/32287793428800) (2391269497889/500000000000) s122 (le_trans ?_ (lower 122 6 1 64 (29/93) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi123 : (123:ℕ).totient = 80 := by
  rw [show (123:ℕ)=3*41 by decide,Nat.totient_mul (by decide : Nat.Coprime 3 41),phi3,phi41]

private theorem s123 : S 123=(300369097613863/32287793428800:ℝ) := by
  rw [step 122,s122,phi123] <;> norm_num

private theorem fit123 : Fits 123 := by
  refine row 123 (300369097613863/32287793428800) (239494956229/50000000000) s123 (le_trans ?_ (lower 123 6 1 64 (59/187) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi124 : (124:ℕ).totient = 60 := by
  rw [show (124:ℕ)=4*31 by decide,Nat.totient_mul (by decide : Nat.Coprime 4 31),phi4,phi31]

private theorem s124 : S 124=(300907227504343/32287793428800:ℝ) := by
  rw [step 123,s123,phi124] <;> norm_num

private theorem fit124 : Fits 124 := by
  refine row 124 (300907227504343/32287793428800) (239859047707/50000000000) s124 (le_trans ?_ (lower 124 6 1 64 (15/47) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi125 : (125:ℕ).totient = 100 := by
  rw [show (125:ℕ)=5^(2+1) by decide,Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 5)] <;> decide

private theorem s125 : S 125=(301230105438631/32287793428800:ℝ) := by
  rw [step 124,s124,phi125] <;> norm_num

private theorem fit125 : Fits 125 := by
  refine row 125 (301230105438631/32287793428800) (2402192863651/500000000000) s125 (le_trans ?_ (lower 125 6 1 64 (61/189) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi126 : (126:ℕ).totient = 36 := by
  rw [show (126:ℕ)=2*63 by decide,Nat.totient_mul (by decide : Nat.Coprime 2 63),phi2,phi63]

private theorem s126 : S 126=(100708996196477/10762597809600:ℝ) := by
  rw [step 125,s125,phi126] <;> norm_num

private theorem fit126 : Fits 126 := by
  refine row 126 (100708996196477/10762597809600) (4811514660747/1000000000000) s126 (le_trans ?_ (lower 126 6 1 64 (31/95) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi127 : (127:ℕ).totient = 126 := by
  exact Nat.totient_prime (by norm_num : Nat.Prime 127)

private theorem s127 : S 127=(302383240918231/32287793428800:ℝ) := by
  rw [step 126,s126,phi127] <;> norm_num

private theorem fit127 : Fits 127 := by
  refine row 127 (302383240918231/32287793428800) (2409284472837/500000000000) s127 (le_trans ?_ (lower 127 6 1 64 (63/191) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi128 : (128:ℕ).totient = 64 := by
  rw [show (128:ℕ)=2^(6+1) by decide,Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 2)] <;> decide

private theorem s128 : S 128=(75721934422639/8071948357200:ℝ) := by
  rw [step 127,s127,phi128] <;> norm_num

private theorem fit128 : Fits 128 := by
  refine row 128 (75721934422639/8071948357200) (48520302621/10000000000) s128 (le_trans ?_ (lower 128 7 0 128 (0) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi129 : (129:ℕ).totient = 84 := by
  rw [show (129:ℕ)=3*43 by decide,Nat.totient_mul (by decide : Nat.Coprime 3 43),phi3,phi43]

private theorem s129 : S 129=(75818029045939/8071948357200:ℝ) := by
  rw [step 128,s128,phi129] <;> norm_num

private theorem fit129 : Fits 129 := by
  refine row 129 (75818029045939/8071948357200) (48520302621/10000000000) s129 (le_trans ?_ (lower 129 7 0 128 (1/257) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi130 : (130:ℕ).totient = 48 := by
  rw [show (130:ℕ)=2*65 by decide,Nat.totient_mul (by decide : Nat.Coprime 2 65),phi2,phi65]

private theorem s130 : S 130=(37993097318357/4035974178600:ℝ) := by
  rw [step 129,s129,phi130] <;> norm_num

private theorem fit130 : Fits 130 := by
  refine row 130 (37993097318357/4035974178600) (48520302621/10000000000) s130 (le_trans ?_ (lower 130 7 0 128 (1/129) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi131 : (131:ℕ).totient = 130 := by
  exact Nat.totient_prime (by norm_num : Nat.Prime 131)

private theorem s131 : S 131=(38024143273577/4035974178600:ℝ) := by
  rw [step 130,s130,phi131] <;> norm_num

private theorem fit131 : Fits 131 := by
  refine row 131 (38024143273577/4035974178600) (48520302621/10000000000) s131 (le_trans ?_ (lower 131 7 0 128 (3/259) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi132 : (132:ℕ).totient = 40 := by
  rw [show (132:ℕ)=4*33 by decide,Nat.totient_mul (by decide : Nat.Coprime 4 33),phi4,phi33]

private theorem s132 : S 132=(19062521314021/2017987089300:ℝ) := by
  rw [step 131,s131,phi132] <;> norm_num

private theorem fit132 : Fits 132 := by
  refine row 132 (19062521314021/2017987089300) (48520302621/10000000000) s132 (le_trans ?_ (lower 132 7 0 128 (1/65) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi133 : (133:ℕ).totient = 108 := by
  rw [show (133:ℕ)=7*19 by decide,Nat.totient_mul (by decide : Nat.Coprime 7 19),phi7,phi19]

private theorem s133 : S 133=(14310904784747/1513490316975:ℝ) := by
  rw [step 132,s132,phi133] <;> norm_num

private theorem fit133 : Fits 133 := by
  refine row 133 (14310904784747/1513490316975) (48520302621/10000000000) s133 (le_trans ?_ (lower 133 7 0 128 (5/261) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi134 : (134:ℕ).totient = 66 := by
  rw [show (134:ℕ)=2*67 by decide,Nat.totient_mul (by decide : Nat.Coprime 2 67),phi2,phi67]

private theorem s134 : S 134=(315344402036759/33296786973450:ℝ) := by
  rw [step 133,s133,phi134] <;> norm_num

private theorem fit134 : Fits 134 := by
  refine row 134 (315344402036759/33296786973450) (48520302621/10000000000) s134 (le_trans ?_ (lower 134 7 0 128 (3/131) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi135 : (135:ℕ).totient = 72 := by
  rw [show (135:ℕ)=27*5 by decide,Nat.totient_mul (by decide : Nat.Coprime 27 5),phi27,phi5]

private theorem s135 : S 135=(1263227429645561/133187147893800:ℝ) := by
  rw [step 134,s134,phi135] <;> norm_num

private theorem fit135 : Fits 135 := by
  refine row 135 (1263227429645561/133187147893800) (48520302621/10000000000) s135 (le_trans ?_ (lower 135 7 0 128 (7/263) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi136 : (136:ℕ).totient = 64 := by
  rw [show (136:ℕ)=8*17 by decide,Nat.totient_mul (by decide : Nat.Coprime 8 17),phi8,phi17]

private theorem s136 : S 136=(10122467830651213/1065497183150400:ℝ) := by
  rw [step 135,s135,phi136] <;> norm_num

private theorem fit136 : Fits 136 := by
  refine row 136 (10122467830651213/1065497183150400) (48520302621/10000000000) s136 (le_trans ?_ (lower 136 7 0 128 (1/33) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi137 : (137:ℕ).totient = 136 := by
  exact Nat.totient_prime (by norm_num : Nat.Prime 137)

private theorem s137 : S 137=(10130302368762613/1065497183150400:ℝ) := by
  rw [step 136,s136,phi137] <;> norm_num

private theorem fit137 : Fits 137 := by
  refine row 137 (10130302368762613/1065497183150400) (48520302621/10000000000) s137 (le_trans ?_ (lower 137 7 0 128 (9/265) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi138 : (138:ℕ).totient = 44 := by
  rw [show (138:ℕ)=2*69 by decide,Nat.totient_mul (by decide : Nat.Coprime 2 69),phi2,phi69]

private theorem s138 : S 138=(10154518213834213/1065497183150400:ℝ) := by
  rw [step 137,s137,phi138] <;> norm_num

private theorem fit138 : Fits 138 := by
  refine row 138 (10154518213834213/1065497183150400) (615902279003/125000000000) s138 (le_trans ?_ (lower 138 7 1 128 (5/133) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi139 : (139:ℕ).totient = 138 := by
  exact Nat.totient_prime (by norm_num : Nat.Prime 139)

private theorem s139 : S 139=(10162239207915013/1065497183150400:ℝ) := by
  rw [step 138,s138,phi139] <;> norm_num

private theorem fit139 : Fits 139 := by
  refine row 139 (10162239207915013/1065497183150400) (986885453169/200000000000) s139 (le_trans ?_ (lower 139 7 1 128 (11/267) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi140 : (140:ℕ).totient = 48 := by
  rw [show (140:ℕ)=4*35 by decide,Nat.totient_mul (by decide : Nat.Coprime 4 35),phi4,phi35]

private theorem s140 : S 140=(10184437065897313/1065497183150400:ℝ) := by
  rw [step 139,s139,phi140] <;> norm_num

private theorem fit140 : Fits 140 := by
  refine row 140 (10184437065897313/1065497183150400) (988316500181/200000000000) s140 (le_trans ?_ (lower 140 7 1 128 (3/67) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi141 : (141:ℕ).totient = 92 := by
  rw [show (141:ℕ)=3*47 by decide,Nat.totient_mul (by decide : Nat.Coprime 3 47),phi3,phi47]

private theorem s141 : S 141=(10196018557018513/1065497183150400:ℝ) := by
  rw [step 140,s140,phi141] <;> norm_num

private theorem fit141 : Fits 141 := by
  refine row 141 (10196018557018513/1065497183150400) (618585567149/125000000000) s141 (le_trans ?_ (lower 141 7 1 128 (13/269) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi142 : (142:ℕ).totient = 70 := by
  rw [show (142:ℕ)=2*71 by decide,Nat.totient_mul (by decide : Nat.Coprime 2 71),phi2,phi71]

private theorem s142 : S 142=(1458748563621319/152213883307200:ℝ) := by
  rw [step 141,s141,phi142] <;> norm_num

private theorem fit142 : Fits 142 := by
  refine row 142 (1458748563621319/152213883307200) (4955733965803/1000000000000) s142 (le_trans ?_ (lower 142 7 1 128 (7/135) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi143 : (143:ℕ).totient = 120 := by
  rw [show (143:ℕ)=11*13 by decide,Nat.totient_mul (by decide : Nat.Coprime 11 13),phi11,phi13]

private theorem s143 : S 143=(1460017012648879/152213883307200:ℝ) := by
  rw [step 142,s142,phi143] <;> norm_num

private theorem fit143 : Fits 143 := by
  refine row 143 (1460017012648879/152213883307200) (4962731369111/1000000000000) s143 (le_trans ?_ (lower 143 7 1 128 (15/271) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi144 : (144:ℕ).totient = 48 := by
  rw [show (144:ℕ)=16*9 by decide,Nat.totient_mul (by decide : Nat.Coprime 16 9),phi16,phi9]

private theorem s144 : S 144=(1463188135217779/152213883307200:ℝ) := by
  rw [step 143,s143,phi144] <;> norm_num

private theorem fit144 : Fits 144 := by
  refine row 144 (1463188135217779/152213883307200) (4969677320923/1000000000000) s144 (le_trans ?_ (lower 144 7 1 128 (1/17) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi145 : (145:ℕ).totient = 112 := by
  rw [show (145:ℕ)=5*29 by decide,Nat.totient_mul (by decide : Nat.Coprime 5 29),phi5,phi29]

private theorem s145 : S 145=(10251830314231153/1065497183150400:ℝ) := by
  rw [step 144,s144,phi145] <;> norm_num

private theorem fit145 : Fits 145 := by
  refine row 145 (10251830314231153/1065497183150400) (2488286193321/500000000000) s145 (le_trans ?_ (lower 145 7 1 128 (17/273) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi146 : (146:ℕ).totient = 72 := by
  rw [show (146:ℕ)=2*73 by decide,Nat.totient_mul (by decide : Nat.Coprime 2 73),phi2,phi73]

private theorem s146 : S 146=(10266628886219353/1065497183150400:ℝ) := by
  rw [step 145,s145,phi146] <;> norm_num

private theorem fit146 : Fits 146 := by
  refine row 146 (10266628886219353/1065497183150400) (4983417123413/1000000000000) s146 (le_trans ?_ (lower 146 7 1 128 (9/137) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi147 : (147:ℕ).totient = 84 := by
  rw [show (147:ℕ)=3*49 by decide,Nat.totient_mul (by decide : Nat.Coprime 3 49),phi3,phi49]

private theorem s147 : S 147=(1468473339499279/152213883307200:ℝ) := by
  rw [step 146,s146,phi147] <;> norm_num

private theorem fit147 : Fits 147 := by
  refine row 147 (1468473339499279/152213883307200) (4990212080281/1000000000000) s147 (le_trans ?_ (lower 147 7 1 128 (19/275) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi148 : (148:ℕ).totient = 72 := by
  rw [show (148:ℕ)=4*37 by decide,Nat.totient_mul (by decide : Nat.Coprime 4 37),phi4,phi37]

private theorem s148 : S 148=(1470587421211879/152213883307200:ℝ) := by
  rw [step 147,s147,phi148] <;> norm_num

private theorem fit148 : Fits 148 := by
  refine row 148 (1470587421211879/152213883307200) (4996957798331/1000000000000) s148 (le_trans ?_ (lower 148 7 1 128 (5/69) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi149 : (149:ℕ).totient = 148 := by
  exact Nat.totient_prime (by norm_num : Nat.Prime 149)

private theorem s149 : S 149=(54449788055666323/5631913682366400:ℝ) := by
  rw [step 148,s148,phi149] <;> norm_num

private theorem fit149 : Fits 149 := by
  refine row 149 (54449788055666323/5631913682366400) (1250913702709/250000000000) s149 (le_trans ?_ (lower 149 7 1 128 (21/277) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi150 : (150:ℕ).totient = 40 := by
  rw [show (150:ℕ)=2*75 by decide,Nat.totient_mul (by decide : Nat.Coprime 2 75),phi2,phi75]

private theorem s150 : S 150=(54590585897725483/5631913682366400:ℝ) := by
  rw [step 149,s149,phi150] <;> norm_num

private theorem fit150 : Fits 150 := by
  refine row 150 (54590585897725483/5631913682366400) (2505151821697/500000000000) s150 (le_trans ?_ (lower 150 7 1 128 (11/139) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi151 : (151:ℕ).totient = 150 := by
  exact Nat.totient_prime (by norm_num : Nat.Prime 151)

private theorem s151 : S 151=(54628131988941259/5631913682366400:ℝ) := by
  rw [step 150,s150,phi151] <;> norm_num

private theorem fit151 : Fits 151 := by
  refine row 151 (54628131988941259/5631913682366400) (5016904814071/1000000000000) s151 (le_trans ?_ (lower 151 7 1 128 (23/279) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi152 : (152:ℕ).totient = 72 := by
  rw [show (152:ℕ)=8*19 by decide,Nat.totient_mul (by decide : Nat.Coprime 8 19),phi8,phi19]

private theorem s152 : S 152=(54706353012307459/5631913682366400:ℝ) := by
  rw [step 151,s151,phi152] <;> norm_num

private theorem fit152 : Fits 152 := by
  refine row 152 (54706353012307459/5631913682366400) (627932354191/125000000000) s152 (le_trans ?_ (lower 152 7 1 128 (3/35) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi153 : (153:ℕ).totient = 96 := by
  rw [show (153:ℕ)=9*17 by decide,Nat.totient_mul (by decide : Nat.Coprime 9 17),phi9,phi17]

private theorem s153 : S 153=(54765018779832109/5631913682366400:ℝ) := by
  rw [step 152,s152,phi153] <;> norm_num

private theorem fit153 : Fits 153 := by
  refine row 153 (54765018779832109/5631913682366400) (125749155129/25000000000) s153 (le_trans ?_ (lower 153 7 1 128 (25/281) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi154 : (154:ℕ).totient = 60 := by
  rw [show (154:ℕ)=2*77 by decide,Nat.totient_mul (by decide : Nat.Coprime 2 77),phi2,phi77]

private theorem s154 : S 154=(54858884007871549/5631913682366400:ℝ) := by
  rw [step 153,s153,phi154] <;> norm_num

private theorem fit154 : Fits 154 := by
  refine row 154 (54858884007871549/5631913682366400) (251821371261/50000000000) s154 (le_trans ?_ (lower 154 7 1 128 (13/141) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi155 : (155:ℕ).totient = 120 := by
  rw [show (155:ℕ)=5*31 by decide,Nat.totient_mul (by decide : Nat.Coprime 5 31),phi5,phi31]

private theorem s155 : S 155=(54905816621891269/5631913682366400:ℝ) := by
  rw [step 154,s154,phi155] <;> norm_num

private theorem fit155 : Fits 155 := by
  refine row 155 (54905816621891269/5631913682366400) (1260710745737/250000000000) s155 (le_trans ?_ (lower 155 7 1 128 (27/283) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi156 : (156:ℕ).totient = 48 := by
  rw [show (156:ℕ)=4*39 by decide,Nat.totient_mul (by decide : Nat.Coprime 4 39),phi4,phi39]

private theorem s156 : S 156=(55023148156940569/5631913682366400:ℝ) := by
  rw [step 155,s155,phi156] <;> norm_num

private theorem fit156 : Fits 156 := by
  refine row 156 (55023148156940569/5631913682366400) (5049213360691/1000000000000) s156 (le_trans ?_ (lower 156 7 1 128 (7/71) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi157 : (157:ℕ).totient = 156 := by
  exact Nat.totient_prime (by norm_num : Nat.Prime 157)

private theorem s157 : S 157=(55059250167724969/5631913682366400:ℝ) := by
  rw [step 156,s156,phi157] <;> norm_num

private theorem fit157 : Fits 157 := by
  refine row 157 (55059250167724969/5631913682366400) (5055539034029/1000000000000) s157 (le_trans ?_ (lower 157 7 1 128 (29/285) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi158 : (158:ℕ).totient = 78 := by
  rw [show (158:ℕ)=2*79 by decide,Nat.totient_mul (by decide : Nat.Coprime 2 79),phi2,phi79]

private theorem s158 : S 158=(55131454189293769/5631913682366400:ℝ) := by
  rw [step 157,s157,phi158] <;> norm_num

private theorem fit158 : Fits 158 := by
  refine row 158 (55131454189293769/5631913682366400) (506182047189/100000000000) s158 (le_trans ?_ (lower 158 7 1 128 (15/143) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi159 : (159:ℕ).totient = 104 := by
  rw [show (159:ℕ)=3*53 by decide,Nat.totient_mul (by decide : Nat.Coprime 3 53),phi3,phi53]

private theorem s159 : S 159=(55185607205470369/5631913682366400:ℝ) := by
  rw [step 158,s158,phi159] <;> norm_num

private theorem fit159 : Fits 159 := by
  refine row 159 (55185607205470369/5631913682366400) (633507267083/125000000000) s159 (le_trans ?_ (lower 159 7 1 128 (31/287) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi160 : (160:ℕ).totient = 64 := by
  rw [show (160:ℕ)=32*5 by decide,Nat.totient_mul (by decide : Nat.Coprime 32 5),phi32,phi5]

private theorem s160 : S 160=(1727300183023667/175997302573950:ℝ) := by
  rw [step 159,s159,phi160] <;> norm_num

private theorem fit160 : Fits 160 := by
  refine row 160 (1727300183023667/175997302573950) (2537126242161/500000000000) s160 (le_trans ?_ (lower 160 7 1 128 (1/9) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi161 : (161:ℕ).totient = 132 := by
  rw [show (161:ℕ)=7*23 by decide,Nat.totient_mul (by decide : Nat.Coprime 7 23),phi7,phi23]

private theorem s161 : S 161=(3457266991843909/351994605147900:ℝ) := by
  rw [step 160,s160,phi161] <;> norm_num

private theorem fit161 : Fits 161 := by
  refine row 161 (3457266991843909/351994605147900) (2540201982261/500000000000) s161 (le_trans ?_ (lower 161 7 1 128 (33/289) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi162 : (162:ℕ).totient = 54 := by
  rw [show (162:ℕ)=2*81 by decide,Nat.totient_mul (by decide : Nat.Coprime 2 81),phi2,phi81]

private theorem s162 : S 162=(1154595136819253/117331535049300:ℝ) := by
  rw [step 161,s161,phi162] <;> norm_num

private theorem fit162 : Fits 162 := by
  refine row 162 (1154595136819253/117331535049300) (63581412759/12500000000) s162 (le_trans ?_ (lower 162 7 1 128 (17/145) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi163 : (163:ℕ).totient = 162 := by
  exact Nat.totient_prime (by norm_num : Nat.Prime 163)

private theorem s163 : S 163=(10397874649987127/1055983815443700:ℝ) := by
  rw [step 162,s162,phi163] <;> norm_num

private theorem fit163 : Fits 163 := by
  refine row 163 (10397874649987127/1055983815443700) (2546290045139/500000000000) s163 (le_trans ?_ (lower 163 7 1 128 (35/291) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi164 : (164:ℕ).totient = 80 := by
  rw [show (164:ℕ)=4*41 by decide,Nat.totient_mul (by decide : Nat.Coprime 4 41),phi4,phi41]

private theorem s164 : S 164=(41644297790720693/4223935261774800:ℝ) := by
  rw [step 163,s163,phi164] <;> norm_num

private theorem fit164 : Fits 164 := by
  refine row 164 (41644297790720693/4223935261774800) (1019721120913/200000000000) s164 (le_trans ?_ (lower 164 7 1 128 (9/73) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi165 : (165:ℕ).totient = 80 := by
  rw [show (165:ℕ)=3*55 by decide,Nat.totient_mul (by decide : Nat.Coprime 3 55),phi3,phi55]

private theorem s165 : S 165=(20848548490746439/2111967630887400:ℝ) := by
  rw [step 164,s164,phi165] <;> norm_num

private theorem fit165 : Fits 165 := by
  refine row 165 (20848548490746439/2111967630887400) (2552294994531/500000000000) s165 (le_trans ?_ (lower 165 7 1 128 (37/293) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi166 : (166:ℕ).totient = 82 := by
  rw [show (166:ℕ)=2*83 by decide,Nat.totient_mul (by decide : Nat.Coprime 2 83),phi2,phi83]

private theorem s166 : S 166=(20874304193562139/2111967630887400:ℝ) := by
  rw [step 165,s165,phi166] <;> norm_num

private theorem fit166 : Fits 166 := by
  refine row 166 (20874304193562139/2111967630887400) (255526683173/50000000000) s166 (le_trans ?_ (lower 166 7 1 128 (19/147) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi167 : (167:ℕ).totient = 166 := by
  exact Nat.totient_prime (by norm_num : Nat.Prime 167)

private theorem s167 : S 167=(1733623231881101237/175293313363654200:ℝ) := by
  rw [step 166,s166,phi167] <;> norm_num

private theorem fit167 : Fits 167 := by
  refine row 167 (1733623231881101237/175293313363654200) (5116437041761/1000000000000) s167 (le_trans ?_ (lower 167 7 1 128 (39/295) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi168 : (168:ℕ).totient = 48 := by
  rw [show (168:ℕ)=8*21 by decide,Nat.totient_mul (by decide : Nat.Coprime 8 21),phi8,phi21]

private theorem s168 : S 168=(3474550351819021399/350586626727308400:ℝ) := by
  rw [step 167,s167,phi168] <;> norm_num

private theorem fit168 : Fits 168 := by
  refine row 168 (3474550351819021399/350586626727308400) (512230053237/100000000000) s168 (le_trans ?_ (lower 168 7 1 128 (5/37) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi169 : (169:ℕ).totient = 156 := by
  rw [show (169:ℕ)=13^(1+1) by decide,Nat.totient_prime_pow_succ (by norm_num : Nat.Prime 13)] <;> decide

private theorem s169 : S 169=(3476797701990350299/350586626727308400:ℝ) := by
  rw [step 168,s168,phi169] <;> norm_num

private theorem fit169 : Fits 169 := by
  refine row 169 (3476797701990350299/350586626727308400) (2564062269097/500000000000) s169 (le_trans ?_ (lower 169 7 1 128 (41/297) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi170 : (170:ℕ).totient = 64 := by
  rw [show (170:ℕ)=2*85 by decide,Nat.totient_mul (by decide : Nat.Coprime 2 85),phi2,phi85]

private theorem s170 : S 170=(13929102472131857971/1402346506909233600:ℝ) := by
  rw [step 169,s169,phi170] <;> norm_num

private theorem fit170 : Fits 170 := by
  refine row 170 (13929102472131857971/1402346506909233600) (513390945673/100000000000) s170 (le_trans ?_ (lower 170 7 1 128 (21/149) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi171 : (171:ℕ).totient = 108 := by
  rw [show (171:ℕ)=9*19 by decide,Nat.totient_mul (by decide : Nat.Coprime 9 19),phi9,phi19]

private theorem s171 : S 171=(13942087162010647171/1402346506909233600:ℝ) := by
  rw [step 170,s170,phi171] <;> norm_num

private theorem fit171 : Fits 171 := by
  refine row 171 (13942087162010647171/1402346506909233600) (32122848001/6250000000) s171 (le_trans ?_ (lower 171 7 1 128 (43/299) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi172 : (172:ℕ).totient = 84 := by
  rw [show (172:ℕ)=4*43 by decide,Nat.totient_mul (by decide : Nat.Coprime 4 43),phi4,phi43]

private theorem s172 : S 172=(97711472342983632997/9816425548364635200:ℝ) := by
  rw [step 171,s171,phi172] <;> norm_num

private theorem fit172 : Fits 172 := by
  refine row 172 (97711472342983632997/9816425548364635200) (5145363595433/1000000000000) s172 (le_trans ?_ (lower 172 7 1 128 (11/75) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi173 : (173:ℕ).totient = 172 := by
  exact Nat.totient_prime (by norm_num : Nat.Prime 173)

private theorem s173 : S 173=(4204047417135387377671/422106298579679313600:ℝ) := by
  rw [step 172,s172,phi173] <;> norm_num

private theorem fit173 : Fits 173 := by
  refine row 173 (4204047417135387377671/422106298579679313600) (5151033584359/1000000000000) s173 (le_trans ?_ (lower 173 7 1 128 (45/301) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi174 : (174:ℕ).totient = 56 := by
  rw [show (174:ℕ)=2*87 by decide,Nat.totient_mul (by decide : Nat.Coprime 2 87),phi2,phi87]

private theorem s174 : S 174=(4211585029610024508271/422106298579679313600:ℝ) := by
  rw [step 173,s173,phi174] <;> norm_num

private theorem fit174 : Fits 174 := by
  refine row 174 (4211585029610024508271/422106298579679313600) (5156666023689/1000000000000) s174 (le_trans ?_ (lower 174 7 1 128 (23/151) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi175 : (175:ℕ).totient = 120 := by
  rw [show (175:ℕ)=25*7 by decide,Nat.totient_mul (by decide : Nat.Coprime 25 7),phi25,phi7]

private theorem s175 : S 175=(4215102582098188502551/422106298579679313600:ℝ) := by
  rw [step 174,s174,phi175] <;> norm_num

private theorem fit175 : Fits 175 := by
  refine row 175 (4215102582098188502551/422106298579679313600) (2581130642601/500000000000) s175 (le_trans ?_ (lower 175 7 1 128 (47/303) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi176 : (176:ℕ).totient = 80 := by
  rw [show (176:ℕ)=16*11 by decide,Nat.totient_mul (by decide : Nat.Coprime 16 11),phi16,phi11]

private theorem s176 : S 176=(4220378910830434493971/422106298579679313600:ℝ) := by
  rw [step 175,s175,phi176] <;> norm_num

private theorem fit176 : Fits 176 := by
  refine row 176 (4220378910830434493971/422106298579679313600) (645977466973/125000000000) s176 (le_trans ?_ (lower 176 7 1 128 (3/19) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi177 : (177:ℕ).totient = 116 := by
  rw [show (177:ℕ)=3*59 by decide,Nat.totient_mul (by decide : Nat.Coprime 3 59),phi3,phi59]

private theorem s177 : S 177=(4224017758231983453571/422106298579679313600:ℝ) := by
  rw [step 176,s176,phi177] <;> norm_num

private theorem fit177 : Fits 177 := by
  refine row 177 (4224017758231983453571/422106298579679313600) (5173341737509/1000000000000) s177 (le_trans ?_ (lower 177 7 1 128 (49/305) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi178 : (178:ℕ).totient = 88 := by
  rw [show (178:ℕ)=2*89 by decide,Nat.totient_mul (by decide : Nat.Coprime 2 89),phi2,phi89]

private theorem s178 : S 178=(4228814420715843445771/422106298579679313600:ℝ) := by
  rw [step 177,s177,phi178] <;> norm_num

private theorem fit178 : Fits 178 := by
  refine row 178 (4228814420715843445771/422106298579679313600) (129470691193/25000000000) s178 (le_trans ?_ (lower 178 7 1 128 (25/153) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi179 : (179:ℕ).totient = 178 := by
  exact Nat.totient_prime (by norm_num : Nat.Prime 179)

private theorem s179 : S 179=(376575536592999906330419/37567460573591458910400:ℝ) := by
  rw [step 178,s178,phi179] <;> norm_num

private theorem fit179 : Fits 179 := by
  refine row 179 (376575536592999906330419/37567460573591458910400) (5184277819103/1000000000000) s179 (le_trans ?_ (lower 179 7 1 128 (51/307) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi180 : (180:ℕ).totient = 48 := by
  rw [show (180:ℕ)=4*45 by decide,Nat.totient_mul (by decide : Nat.Coprime 4 45),phi4,phi45]

private theorem s180 : S 180=(377358192021616395057719/37567460573591458910400:ℝ) := by
  rw [step 179,s179,phi180] <;> norm_num

private theorem fit180 : Fits 180 := by
  refine row 180 (377358192021616395057719/37567460573591458910400) (2594846299881/500000000000) s180 (le_trans ?_ (lower 180 7 1 128 (13/77) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi181 : (181:ℕ).totient = 180 := by
  exact Nat.totient_prime (by norm_num : Nat.Prime 181)

private theorem s181 : S 181=(377566900135914125384999/37567460573591458910400:ℝ) := by
  rw [step 180,s180,phi181] <;> norm_num

private theorem fit181 : Fits 181 := by
  refine row 181 (377566900135914125384999/37567460573591458910400) (5195072333297/1000000000000) s181 (le_trans ?_ (lower 181 7 1 128 (53/309) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi182 : (182:ℕ).totient = 72 := by
  rw [show (182:ℕ)=2*91 by decide,Nat.totient_mul (by decide : Nat.Coprime 2 91),phi2,phi91]

private theorem s182 : S 182=(378088670421658451203199/37567460573591458910400:ℝ) := by
  rw [step 181,s181,phi182] <;> norm_num

private theorem fit182 : Fits 182 := by
  refine row 182 (378088670421658451203199/37567460573591458910400) (2600208679437/500000000000) s182 (le_trans ?_ (lower 182 7 1 128 (27/155) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi183 : (183:ℕ).totient = 120 := by
  rw [show (183:ℕ)=3*61 by decide,Nat.totient_mul (by decide : Nat.Coprime 3 61),phi3,phi61]

private theorem s183 : S 183=(378401732593105046694119/37567460573591458910400:ℝ) := by
  rw [step 182,s182,phi183] <;> norm_num

private theorem fit183 : Fits 183 := by
  refine row 183 (378401732593105046694119/37567460573591458910400) (162679000353/31250000000) s183 (le_trans ?_ (lower 183 7 1 128 (55/311) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi184 : (184:ℕ).totient = 88 := by
  rw [show (184:ℕ)=8*23 by decide,Nat.totient_mul (by decide : Nat.Coprime 8 23),phi8,phi23]

private theorem s184 : S 184=(378828635554168585999919/37567460573591458910400:ℝ) := by
  rw [step 183,s183,phi184] <;> norm_num

private theorem fit184 : Fits 184 := by
  refine row 184 (378828635554168585999919/37567460573591458910400) (2605502310537/500000000000) s184 (le_trans ?_ (lower 184 7 1 128 (7/39) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi185 : (185:ℕ).totient = 144 := by
  rw [show (185:ℕ)=5*37 by decide,Nat.totient_mul (by decide : Nat.Coprime 5 37),phi5,phi37]

private theorem s185 : S 185=(379089520697040748909019/37567460573591458910400:ℝ) := by
  rw [step 184,s184,phi185] <;> norm_num

private theorem fit185 : Fits 185 := by
  refine row 185 (379089520697040748909019/37567460573591458910400) (40751933707/7812500000) s185 (le_trans ?_ (lower 185 7 1 128 (57/313) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi186 : (186:ℕ).totient = 60 := by
  rw [show (186:ℕ)=2*93 by decide,Nat.totient_mul (by decide : Nat.Coprime 2 93),phi2,phi93]

private theorem s186 : S 186=(379715645039933939890859/37567460573591458910400:ℝ) := by
  rw [step 185,s185,phi186] <;> norm_num

private theorem fit186 : Fits 186 := by
  refine row 186 (379715645039933939890859/37567460573591458910400) (1305364253423/250000000000) s186 (le_trans ?_ (lower 186 7 1 128 (29/157) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi187 : (187:ℕ).totient = 160 := by
  rw [show (187:ℕ)=11*17 by decide,Nat.totient_mul (by decide : Nat.Coprime 11 17),phi11,phi17]

private theorem s187 : S 187=(379950441668518886509049/37567460573591458910400:ℝ) := by
  rw [step 186,s186,phi187] <;> norm_num

private theorem fit187 : Fits 187 := by
  refine row 187 (379950441668518886509049/37567460573591458910400) (5226633436703/1000000000000) s187 (le_trans ?_ (lower 187 7 1 128 (59/315) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi188 : (188:ℕ).totient = 92 := by
  rw [show (188:ℕ)=4*47 by decide,Nat.totient_mul (by decide : Nat.Coprime 4 47),phi4,phi47]

private theorem s188 : S 188=(380358783631275315410249/37567460573591458910400:ℝ) := by
  rw [step 187,s187,phi188] <;> norm_num

private theorem fit188 : Fits 188 := by
  refine row 188 (380358783631275315410249/37567460573591458910400) (5231777097543/1000000000000) s188 (le_trans ?_ (lower 188 7 1 128 (15/79) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi189 : (189:ℕ).totient = 108 := by
  rw [show (189:ℕ)=27*7 by decide,Nat.totient_mul (by decide : Nat.Coprime 27 7),phi27,phi7]

private theorem s189 : S 189=(380706630488438199289049/37567460573591458910400:ℝ) := by
  rw [step 188,s188,phi189] <;> norm_num

private theorem fit189 : Fits 189 := by
  refine row 189 (380706630488438199289049/37567460573591458910400) (654611038283/125000000000) s189 (le_trans ?_ (lower 189 7 1 128 (61/317) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi190 : (190:ℕ).totient = 72 := by
  rw [show (190:ℕ)=2*95 by decide,Nat.totient_mul (by decide : Nat.Coprime 2 95),phi2,phi95]

private theorem s190 : S 190=(381228400774182525107249/37567460573591458910400:ℝ) := by
  rw [step 189,s189,phi190] <;> norm_num

private theorem fit190 : Fits 190 := by
  refine row 190 (381228400774182525107249/37567460573591458910400) (2620983684509/500000000000) s190 (le_trans ?_ (lower 190 7 1 128 (31/159) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi191 : (191:ℕ).totient = 190 := by
  exact Nat.totient_prime (by norm_num : Nat.Prime 191)

private theorem s191 : S 191=(7247096360766827122928771/713781750898237719297600:ℝ) := by
  rw [step 190,s190,phi191] <;> norm_num

private theorem fit191 : Fits 191 := by
  refine row 191 (7247096360766827122928771/713781750898237719297600) (2623507294059/500000000000) s191 (le_trans ?_ (lower 191 7 1 128 (63/319) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi192 : (192:ℕ).totient = 64 := by
  rw [show (192:ℕ)=64*3 by decide,Nat.totient_mul (by decide : Nat.Coprime 64 3),phi64,phi3]

private theorem s192 : S 192=(1814562300156153021823199/178445437724559429824400:ℝ) := by
  rw [step 191,s191,phi192] <;> norm_num

private theorem fit192 : Fits 192 := by
  refine row 192 (1814562300156153021823199/178445437724559429824400) (52520302621/10000000000) s192 (le_trans ?_ (lower 192 7 1 128 (1/5) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi193 : (193:ℕ).totient = 192 := by
  exact Nat.totient_prime (by norm_num : Nat.Prime 193)

private theorem s193 : S 193=(7261966813910540408747471/713781750898237719297600:ℝ) := by
  rw [step 192,s192,phi193] <;> norm_num

private theorem fit193 : Fits 193 := by
  refine row 193 (7261966813910540408747471/713781750898237719297600) (328563417861/62500000000) s193 (le_trans ?_ (lower 193 7 1 128 (65/321) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi194 : (194:ℕ).totient = 96 := by
  rw [show (194:ℕ)=2*97 by decide,Nat.totient_mul (by decide : Nat.Coprime 2 97),phi2,phi97]

private theorem s194 : S 194=(7269402040482397051656821/713781750898237719297600:ℝ) := by
  rw [step 193,s193,phi194] <;> norm_num

private theorem fit194 : Fits 194 := by
  refine row 194 (7269402040482397051656821/713781750898237719297600) (2630984075149/500000000000) s194 (le_trans ?_ (lower 194 7 1 128 (33/161) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi195 : (195:ℕ).totient = 96 := by
  rw [show (195:ℕ)=3*65 by decide,Nat.totient_mul (by decide : Nat.Coprime 3 65),phi3,phi65]

private theorem s195 : S 195=(7276837267054253694566171/713781750898237719297600:ℝ) := by
  rw [step 194,s194,phi195] <;> norm_num

private theorem fit195 : Fits 195 := by
  refine row 195 (7276837267054253694566171/713781750898237719297600) (2633445471607/500000000000) s195 (le_trans ?_ (lower 195 7 1 128 (67/323) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi196 : (196:ℕ).totient = 84 := by
  rw [show (196:ℕ)=4*49 by decide,Nat.totient_mul (by decide : Nat.Coprime 4 49),phi4,phi49]

private theorem s196 : S 196=(1040762095550094469494653/101968821556891102756800:ℝ) := by
  rw [step 195,s195,phi196] <;> norm_num

private theorem fit196 : Fits 196 := by
  refine row 196 (1040762095550094469494653/101968821556891102756800) (5277946466031/1000000000000) s196 (le_trans ?_ (lower 196 7 2 128 (17/81) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi197 : (197:ℕ).totient = 196 := by
  exact Nat.totient_prime (by norm_num : Nat.Prime 197)

private theorem s197 : S 197=(51022834887343851780927197/4996472256287664035083200:ℝ) := by
  rw [step 196,s196,phi197] <;> norm_num

private theorem fit197 : Fits 197 := by
  refine row 197 (51022834887343851780927197/4996472256287664035083200) (660378178757/125000000000) s197 (le_trans ?_ (lower 197 7 2 128 (69/325) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi198 : (198:ℕ).totient = 60 := by
  rw [show (198:ℕ)=2*99 by decide,Nat.totient_mul (by decide : Nat.Coprime 2 99),phi2,phi99]

private theorem s198 : S 198=(51106109424948646181511917/4996472256287664035083200:ℝ) := by
  rw [step 197,s197,phi198] <;> norm_num

private theorem fit198 : Fits 198 := by
  refine row 198 (51106109424948646181511917/4996472256287664035083200) (5288078207947/1000000000000) s198 (le_trans ?_ (lower 198 7 2 128 (35/163) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi199 : (199:ℕ).totient = 198 := by
  exact Nat.totient_prime (by norm_num : Nat.Prime 199)

private theorem s199 : S 199=(51131344133313735393810317/4996472256287664035083200:ℝ) := by
  rw [step 198,s198,phi199] <;> norm_num

private theorem fit199 : Fits 199 := by
  refine row 199 (51131344133313735393810317/4996472256287664035083200) (5293105050367/1000000000000) s199 (le_trans ?_ (lower 199 7 2 128 (71/327) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem phi200 : (200:ℕ).totient = 80 := by
  rw [show (200:ℕ)=8*25 by decide,Nat.totient_mul (by decide : Nat.Coprime 8 25),phi8,phi25]

private theorem s200 : S 200=(51193800036517331194248857/4996472256287664035083200:ℝ) := by
  rw [step 199,s199,phi200] <;> norm_num

private theorem fit200 : Fits 200 := by
  refine row 200 (51193800036517331194248857/4996472256287664035083200) (5298317364287/1000000000000) s200 (le_trans ?_ (lower 200 7 6 128 (9/41) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) (by norm_num)
  norm_num [Finset.sum_range_succ]

private theorem g2 (n:ℕ) (a:2≤n) (b:n≤9) : Fits n := by
  have cs : n=2 ∨ n=3 ∨ n=4 ∨ n=5 ∨ n=6 ∨ n=7 ∨ n=8 ∨ n=9 := by omega
  rcases cs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact fit2
  · exact fit3
  · exact fit4
  · exact fit5
  · exact fit6
  · exact fit7
  · exact fit8
  · exact fit9

private theorem g10 (n:ℕ) (a:10≤n) (b:n≤17) : Fits n := by
  have cs : n=10 ∨ n=11 ∨ n=12 ∨ n=13 ∨ n=14 ∨ n=15 ∨ n=16 ∨ n=17 := by omega
  rcases cs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact fit10
  · exact fit11
  · exact fit12
  · exact fit13
  · exact fit14
  · exact fit15
  · exact fit16
  · exact fit17

private theorem g18 (n:ℕ) (a:18≤n) (b:n≤25) : Fits n := by
  have cs : n=18 ∨ n=19 ∨ n=20 ∨ n=21 ∨ n=22 ∨ n=23 ∨ n=24 ∨ n=25 := by omega
  rcases cs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact fit18
  · exact fit19
  · exact fit20
  · exact fit21
  · exact fit22
  · exact fit23
  · exact fit24
  · exact fit25

private theorem g26 (n:ℕ) (a:26≤n) (b:n≤33) : Fits n := by
  have cs : n=26 ∨ n=27 ∨ n=28 ∨ n=29 ∨ n=30 ∨ n=31 ∨ n=32 ∨ n=33 := by omega
  rcases cs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact fit26
  · exact fit27
  · exact fit28
  · exact fit29
  · exact fit30
  · exact fit31
  · exact fit32
  · exact fit33

private theorem g34 (n:ℕ) (a:34≤n) (b:n≤41) : Fits n := by
  have cs : n=34 ∨ n=35 ∨ n=36 ∨ n=37 ∨ n=38 ∨ n=39 ∨ n=40 ∨ n=41 := by omega
  rcases cs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact fit34
  · exact fit35
  · exact fit36
  · exact fit37
  · exact fit38
  · exact fit39
  · exact fit40
  · exact fit41

private theorem g42 (n:ℕ) (a:42≤n) (b:n≤49) : Fits n := by
  have cs : n=42 ∨ n=43 ∨ n=44 ∨ n=45 ∨ n=46 ∨ n=47 ∨ n=48 ∨ n=49 := by omega
  rcases cs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact fit42
  · exact fit43
  · exact fit44
  · exact fit45
  · exact fit46
  · exact fit47
  · exact fit48
  · exact fit49

private theorem g50 (n:ℕ) (a:50≤n) (b:n≤57) : Fits n := by
  have cs : n=50 ∨ n=51 ∨ n=52 ∨ n=53 ∨ n=54 ∨ n=55 ∨ n=56 ∨ n=57 := by omega
  rcases cs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact fit50
  · exact fit51
  · exact fit52
  · exact fit53
  · exact fit54
  · exact fit55
  · exact fit56
  · exact fit57

private theorem g58 (n:ℕ) (a:58≤n) (b:n≤65) : Fits n := by
  have cs : n=58 ∨ n=59 ∨ n=60 ∨ n=61 ∨ n=62 ∨ n=63 ∨ n=64 ∨ n=65 := by omega
  rcases cs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact fit58
  · exact fit59
  · exact fit60
  · exact fit61
  · exact fit62
  · exact fit63
  · exact fit64
  · exact fit65

private theorem g66 (n:ℕ) (a:66≤n) (b:n≤73) : Fits n := by
  have cs : n=66 ∨ n=67 ∨ n=68 ∨ n=69 ∨ n=70 ∨ n=71 ∨ n=72 ∨ n=73 := by omega
  rcases cs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact fit66
  · exact fit67
  · exact fit68
  · exact fit69
  · exact fit70
  · exact fit71
  · exact fit72
  · exact fit73

private theorem g74 (n:ℕ) (a:74≤n) (b:n≤81) : Fits n := by
  have cs : n=74 ∨ n=75 ∨ n=76 ∨ n=77 ∨ n=78 ∨ n=79 ∨ n=80 ∨ n=81 := by omega
  rcases cs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact fit74
  · exact fit75
  · exact fit76
  · exact fit77
  · exact fit78
  · exact fit79
  · exact fit80
  · exact fit81

private theorem g82 (n:ℕ) (a:82≤n) (b:n≤89) : Fits n := by
  have cs : n=82 ∨ n=83 ∨ n=84 ∨ n=85 ∨ n=86 ∨ n=87 ∨ n=88 ∨ n=89 := by omega
  rcases cs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact fit82
  · exact fit83
  · exact fit84
  · exact fit85
  · exact fit86
  · exact fit87
  · exact fit88
  · exact fit89

private theorem g90 (n:ℕ) (a:90≤n) (b:n≤97) : Fits n := by
  have cs : n=90 ∨ n=91 ∨ n=92 ∨ n=93 ∨ n=94 ∨ n=95 ∨ n=96 ∨ n=97 := by omega
  rcases cs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact fit90
  · exact fit91
  · exact fit92
  · exact fit93
  · exact fit94
  · exact fit95
  · exact fit96
  · exact fit97

private theorem g98 (n:ℕ) (a:98≤n) (b:n≤105) : Fits n := by
  have cs : n=98 ∨ n=99 ∨ n=100 ∨ n=101 ∨ n=102 ∨ n=103 ∨ n=104 ∨ n=105 := by omega
  rcases cs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact fit98
  · exact fit99
  · exact fit100
  · exact fit101
  · exact fit102
  · exact fit103
  · exact fit104
  · exact fit105

private theorem g106 (n:ℕ) (a:106≤n) (b:n≤113) : Fits n := by
  have cs : n=106 ∨ n=107 ∨ n=108 ∨ n=109 ∨ n=110 ∨ n=111 ∨ n=112 ∨ n=113 := by omega
  rcases cs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact fit106
  · exact fit107
  · exact fit108
  · exact fit109
  · exact fit110
  · exact fit111
  · exact fit112
  · exact fit113

private theorem g114 (n:ℕ) (a:114≤n) (b:n≤121) : Fits n := by
  have cs : n=114 ∨ n=115 ∨ n=116 ∨ n=117 ∨ n=118 ∨ n=119 ∨ n=120 ∨ n=121 := by omega
  rcases cs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact fit114
  · exact fit115
  · exact fit116
  · exact fit117
  · exact fit118
  · exact fit119
  · exact fit120
  · exact fit121

private theorem g122 (n:ℕ) (a:122≤n) (b:n≤129) : Fits n := by
  have cs : n=122 ∨ n=123 ∨ n=124 ∨ n=125 ∨ n=126 ∨ n=127 ∨ n=128 ∨ n=129 := by omega
  rcases cs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact fit122
  · exact fit123
  · exact fit124
  · exact fit125
  · exact fit126
  · exact fit127
  · exact fit128
  · exact fit129

private theorem g130 (n:ℕ) (a:130≤n) (b:n≤137) : Fits n := by
  have cs : n=130 ∨ n=131 ∨ n=132 ∨ n=133 ∨ n=134 ∨ n=135 ∨ n=136 ∨ n=137 := by omega
  rcases cs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact fit130
  · exact fit131
  · exact fit132
  · exact fit133
  · exact fit134
  · exact fit135
  · exact fit136
  · exact fit137

private theorem g138 (n:ℕ) (a:138≤n) (b:n≤145) : Fits n := by
  have cs : n=138 ∨ n=139 ∨ n=140 ∨ n=141 ∨ n=142 ∨ n=143 ∨ n=144 ∨ n=145 := by omega
  rcases cs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact fit138
  · exact fit139
  · exact fit140
  · exact fit141
  · exact fit142
  · exact fit143
  · exact fit144
  · exact fit145

private theorem g146 (n:ℕ) (a:146≤n) (b:n≤153) : Fits n := by
  have cs : n=146 ∨ n=147 ∨ n=148 ∨ n=149 ∨ n=150 ∨ n=151 ∨ n=152 ∨ n=153 := by omega
  rcases cs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact fit146
  · exact fit147
  · exact fit148
  · exact fit149
  · exact fit150
  · exact fit151
  · exact fit152
  · exact fit153

private theorem g154 (n:ℕ) (a:154≤n) (b:n≤161) : Fits n := by
  have cs : n=154 ∨ n=155 ∨ n=156 ∨ n=157 ∨ n=158 ∨ n=159 ∨ n=160 ∨ n=161 := by omega
  rcases cs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact fit154
  · exact fit155
  · exact fit156
  · exact fit157
  · exact fit158
  · exact fit159
  · exact fit160
  · exact fit161

private theorem g162 (n:ℕ) (a:162≤n) (b:n≤169) : Fits n := by
  have cs : n=162 ∨ n=163 ∨ n=164 ∨ n=165 ∨ n=166 ∨ n=167 ∨ n=168 ∨ n=169 := by omega
  rcases cs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact fit162
  · exact fit163
  · exact fit164
  · exact fit165
  · exact fit166
  · exact fit167
  · exact fit168
  · exact fit169

private theorem g170 (n:ℕ) (a:170≤n) (b:n≤177) : Fits n := by
  have cs : n=170 ∨ n=171 ∨ n=172 ∨ n=173 ∨ n=174 ∨ n=175 ∨ n=176 ∨ n=177 := by omega
  rcases cs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact fit170
  · exact fit171
  · exact fit172
  · exact fit173
  · exact fit174
  · exact fit175
  · exact fit176
  · exact fit177

private theorem g178 (n:ℕ) (a:178≤n) (b:n≤185) : Fits n := by
  have cs : n=178 ∨ n=179 ∨ n=180 ∨ n=181 ∨ n=182 ∨ n=183 ∨ n=184 ∨ n=185 := by omega
  rcases cs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact fit178
  · exact fit179
  · exact fit180
  · exact fit181
  · exact fit182
  · exact fit183
  · exact fit184
  · exact fit185

private theorem g186 (n:ℕ) (a:186≤n) (b:n≤193) : Fits n := by
  have cs : n=186 ∨ n=187 ∨ n=188 ∨ n=189 ∨ n=190 ∨ n=191 ∨ n=192 ∨ n=193 := by omega
  rcases cs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact fit186
  · exact fit187
  · exact fit188
  · exact fit189
  · exact fit190
  · exact fit191
  · exact fit192
  · exact fit193

private theorem g194 (n:ℕ) (a:194≤n) (b:n≤200) : Fits n := by
  have cs : n=194 ∨ n=195 ∨ n=196 ∨ n=197 ∨ n=198 ∨ n=199 ∨ n=200 := by omega
  rcases cs with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact fit194
  · exact fit195
  · exact fit196
  · exact fit197
  · exact fit198
  · exact fit199
  · exact fit200

theorem target_bound : target_pred (40669549/25000000) := by
  intro n hn
  obtain ⟨ha,hb⟩ := hn
  change Fits n
  by_cases h9 : n≤9
  · exact g2 n (by omega) h9
  by_cases h17 : n≤17
  · exact g10 n (by omega) h17
  by_cases h25 : n≤25
  · exact g18 n (by omega) h25
  by_cases h33 : n≤33
  · exact g26 n (by omega) h33
  by_cases h41 : n≤41
  · exact g34 n (by omega) h41
  by_cases h49 : n≤49
  · exact g42 n (by omega) h49
  by_cases h57 : n≤57
  · exact g50 n (by omega) h57
  by_cases h65 : n≤65
  · exact g58 n (by omega) h65
  by_cases h73 : n≤73
  · exact g66 n (by omega) h73
  by_cases h81 : n≤81
  · exact g74 n (by omega) h81
  by_cases h89 : n≤89
  · exact g82 n (by omega) h89
  by_cases h97 : n≤97
  · exact g90 n (by omega) h97
  by_cases h105 : n≤105
  · exact g98 n (by omega) h105
  by_cases h113 : n≤113
  · exact g106 n (by omega) h113
  by_cases h121 : n≤121
  · exact g114 n (by omega) h121
  by_cases h129 : n≤129
  · exact g122 n (by omega) h129
  by_cases h137 : n≤137
  · exact g130 n (by omega) h137
  by_cases h145 : n≤145
  · exact g138 n (by omega) h145
  by_cases h153 : n≤153
  · exact g146 n (by omega) h153
  by_cases h161 : n≤161
  · exact g154 n (by omega) h161
  by_cases h169 : n≤169
  · exact g162 n (by omega) h169
  by_cases h177 : n≤177
  · exact g170 n (by omega) h177
  by_cases h185 : n≤185
  · exact g178 n (by omega) h185
  by_cases h193 : n≤193
  · exact g186 n (by omega) h193
  exact g194 n (by omega) hb
end SharpBounds

#print axioms SharpBounds.target_bound
