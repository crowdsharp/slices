import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.NumberTheory.Divisors
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

namespace SharpBounds

/-- Lagarias (2002) RH inequality verified on `[1, 60]`: `σ(n) ≤ C * (H_n + exp(H_n) * log(H_n))` (`C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ n : ℕ, 1 ≤ n → n ≤ 60 →
    let Hn : ℝ := ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (k : ℝ)
    ((∑ d ∈ Nat.divisors n, d) : ℝ) ≤ C * (Hn + Real.exp Hn * Real.log Hn)

end SharpBounds

namespace SharpBounds

private noncomputable def harmonic (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 n, (1:ℝ) / (k:ℝ)

private theorem harmonicStep (n : ℕ) :
    harmonic (n+1) = harmonic n + (1:ℝ)/((n+1:ℕ):ℝ) := by
  unfold harmonic
  exact Finset.sum_Icc_succ_top (by omega) _

private theorem harmonic0 : harmonic 0 = 0 := by simp [harmonic]

private theorem harmonicMono {m n : ℕ} (hmn : m ≤ n) : harmonic m ≤ harmonic n := by
  unfold harmonic
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · exact Finset.Icc_subset_Icc_right hmn
  · intro k _ _
    positivity

private theorem expressionMono {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    a + Real.exp a * Real.log a ≤ b + Real.exp b * Real.log b :=
  add_le_add hab (mul_le_mul (Real.exp_le_exp.mpr hab)
    (Real.log_le_log (zero_lt_one.trans_le ha) hab) (Real.log_nonneg ha) (Real.exp_pos b).le)
private theorem harmonic1 : harmonic 1 = (1/1:ℝ) := by
  rw [show harmonic 1 = _ from harmonicStep 0, harmonic0] <;> norm_num

private theorem harmonic2 : harmonic 2 = (3/2:ℝ) := by
  rw [show harmonic 2 = _ from harmonicStep 1, harmonic1] <;> norm_num

private theorem harmonic3 : harmonic 3 = (11/6:ℝ) := by
  rw [show harmonic 3 = _ from harmonicStep 2, harmonic2] <;> norm_num

private theorem harmonic4 : harmonic 4 = (25/12:ℝ) := by
  rw [show harmonic 4 = _ from harmonicStep 3, harmonic3] <;> norm_num

private theorem harmonic5 : harmonic 5 = (137/60:ℝ) := by
  rw [show harmonic 5 = _ from harmonicStep 4, harmonic4] <;> norm_num

private theorem harmonic6 : harmonic 6 = (49/20:ℝ) := by
  rw [show harmonic 6 = _ from harmonicStep 5, harmonic5] <;> norm_num

private theorem harmonic7 : harmonic 7 = (363/140:ℝ) := by
  rw [show harmonic 7 = _ from harmonicStep 6, harmonic6] <;> norm_num

private theorem harmonic8 : harmonic 8 = (761/280:ℝ) := by
  rw [show harmonic 8 = _ from harmonicStep 7, harmonic7] <;> norm_num

private theorem harmonic9 : harmonic 9 = (7129/2520:ℝ) := by
  rw [show harmonic 9 = _ from harmonicStep 8, harmonic8] <;> norm_num

private theorem harmonic10 : harmonic 10 = (7381/2520:ℝ) := by
  rw [show harmonic 10 = _ from harmonicStep 9, harmonic9] <;> norm_num

private theorem harmonic11 : harmonic 11 = (83711/27720:ℝ) := by
  rw [show harmonic 11 = _ from harmonicStep 10, harmonic10] <;> norm_num

private theorem harmonic12 : harmonic 12 = (86021/27720:ℝ) := by
  rw [show harmonic 12 = _ from harmonicStep 11, harmonic11] <;> norm_num

private theorem harmonic13 : harmonic 13 = (1145993/360360:ℝ) := by
  rw [show harmonic 13 = _ from harmonicStep 12, harmonic12] <;> norm_num

private theorem harmonic14 : harmonic 14 = (1171733/360360:ℝ) := by
  rw [show harmonic 14 = _ from harmonicStep 13, harmonic13] <;> norm_num

private theorem harmonic15 : harmonic 15 = (1195757/360360:ℝ) := by
  rw [show harmonic 15 = _ from harmonicStep 14, harmonic14] <;> norm_num

private theorem harmonic16 : harmonic 16 = (2436559/720720:ℝ) := by
  rw [show harmonic 16 = _ from harmonicStep 15, harmonic15] <;> norm_num

private theorem harmonic17 : harmonic 17 = (42142223/12252240:ℝ) := by
  rw [show harmonic 17 = _ from harmonicStep 16, harmonic16] <;> norm_num

private theorem harmonic18 : harmonic 18 = (14274301/4084080:ℝ) := by
  rw [show harmonic 18 = _ from harmonicStep 17, harmonic17] <;> norm_num

private theorem harmonic19 : harmonic 19 = (275295799/77597520:ℝ) := by
  rw [show harmonic 19 = _ from harmonicStep 18, harmonic18] <;> norm_num

private theorem harmonic20 : harmonic 20 = (55835135/15519504:ℝ) := by
  rw [show harmonic 20 = _ from harmonicStep 19, harmonic19] <;> norm_num

private theorem harmonic21 : harmonic 21 = (18858053/5173168:ℝ) := by
  rw [show harmonic 21 = _ from harmonicStep 20, harmonic20] <;> norm_num

private theorem harmonic22 : harmonic 22 = (19093197/5173168:ℝ) := by
  rw [show harmonic 22 = _ from harmonicStep 21, harmonic21] <;> norm_num

private theorem harmonic23 : harmonic 23 = (444316699/118982864:ℝ) := by
  rw [show harmonic 23 = _ from harmonicStep 22, harmonic22] <;> norm_num

private theorem harmonic24 : harmonic 24 = (1347822955/356948592:ℝ) := by
  rw [show harmonic 24 = _ from harmonicStep 23, harmonic23] <;> norm_num

private theorem harmonic25 : harmonic 25 = (34052522467/8923714800:ℝ) := by
  rw [show harmonic 25 = _ from harmonicStep 24, harmonic24] <;> norm_num

private theorem harmonic26 : harmonic 26 = (34395742267/8923714800:ℝ) := by
  rw [show harmonic 26 = _ from harmonicStep 25, harmonic25] <;> norm_num

private theorem harmonic27 : harmonic 27 = (312536252003/80313433200:ℝ) := by
  rw [show harmonic 27 = _ from harmonicStep 26, harmonic26] <;> norm_num

private theorem harmonic28 : harmonic 28 = (315404588903/80313433200:ℝ) := by
  rw [show harmonic 28 = _ from harmonicStep 27, harmonic27] <;> norm_num

private theorem harmonic29 : harmonic 29 = (9227046511387/2329089562800:ℝ) := by
  rw [show harmonic 29 = _ from harmonicStep 28, harmonic28] <;> norm_num

private theorem harmonic30 : harmonic 30 = (9304682830147/2329089562800:ℝ) := by
  rw [show harmonic 30 = _ from harmonicStep 29, harmonic29] <;> norm_num

private theorem harmonic31 : harmonic 31 = (290774257297357/72201776446800:ℝ) := by
  rw [show harmonic 31 = _ from harmonicStep 30, harmonic30] <;> norm_num

private theorem harmonic32 : harmonic 32 = (586061125622639/144403552893600:ℝ) := by
  rw [show harmonic 32 = _ from harmonicStep 31, harmonic31] <;> norm_num

private theorem harmonic33 : harmonic 33 = (53676090078349/13127595717600:ℝ) := by
  rw [show harmonic 33 = _ from harmonicStep 32, harmonic32] <;> norm_num

private theorem harmonic34 : harmonic 34 = (54062195834749/13127595717600:ℝ) := by
  rw [show harmonic 34 = _ from harmonicStep 33, harmonic33] <;> norm_num

private theorem harmonic35 : harmonic 35 = (54437269998109/13127595717600:ℝ) := by
  rw [show harmonic 35 = _ from harmonicStep 34, harmonic34] <;> norm_num

private theorem harmonic36 : harmonic 36 = (54801925434709/13127595717600:ℝ) := by
  rw [show harmonic 36 = _ from harmonicStep 35, harmonic35] <;> norm_num

private theorem harmonic37 : harmonic 37 = (2040798836801833/485721041551200:ℝ) := by
  rw [show harmonic 37 = _ from harmonicStep 36, harmonic36] <;> norm_num

private theorem harmonic38 : harmonic 38 = (2053580969474233/485721041551200:ℝ) := by
  rw [show harmonic 38 = _ from harmonicStep 37, harmonic37] <;> norm_num

private theorem harmonic39 : harmonic 39 = (2066035355155033/485721041551200:ℝ) := by
  rw [show harmonic 39 = _ from harmonicStep 38, harmonic38] <;> norm_num

private theorem harmonic40 : harmonic 40 = (2078178381193813/485721041551200:ℝ) := by
  rw [show harmonic 40 = _ from harmonicStep 39, harmonic39] <;> norm_num

private theorem harmonic41 : harmonic 41 = (85691034670497533/19914562703599200:ℝ) := by
  rw [show harmonic 41 = _ from harmonicStep 40, harmonic40] <;> norm_num

private theorem harmonic42 : harmonic 42 = (12309312989335019/2844937529085600:ℝ) := by
  rw [show harmonic 42 = _ from harmonicStep 41, harmonic41] <;> norm_num

private theorem harmonic43 : harmonic 43 = (532145396070491417/122332313750680800:ℝ) := by
  rw [show harmonic 43 = _ from harmonicStep 42, harmonic42] <;> norm_num

private theorem harmonic44 : harmonic 44 = (5884182435213075787/1345655451257488800:ℝ) := by
  rw [show harmonic 44 = _ from harmonicStep 43, harmonic43] <;> norm_num

private theorem harmonic45 : harmonic 45 = (5914085889685464427/1345655451257488800:ℝ) := by
  rw [show harmonic 45 = _ from harmonicStep 44, harmonic44] <;> norm_num

private theorem harmonic46 : harmonic 46 = (5943339269060627227/1345655451257488800:ℝ) := by
  rw [show harmonic 46 = _ from harmonicStep 45, harmonic45] <;> norm_num

private theorem harmonic47 : harmonic 47 = (280682601097106968469/63245806209101973600:ℝ) := by
  rw [show harmonic 47 = _ from harmonicStep 46, harmonic46] <;> norm_num

private theorem harmonic48 : harmonic 48 = (282000222059796592919/63245806209101973600:ℝ) := by
  rw [show harmonic 48 = _ from harmonicStep 47, harmonic47] <;> norm_num

private theorem harmonic49 : harmonic 49 = (13881256687139135026631/3099044504245996706400:ℝ) := by
  rw [show harmonic 49 = _ from harmonicStep 48, harmonic48] <;> norm_num

private theorem harmonic50 : harmonic 50 = (13943237577224054960759/3099044504245996706400:ℝ) := by
  rw [show harmonic 50 = _ from harmonicStep 49, harmonic49] <;> norm_num

private theorem harmonic51 : harmonic 51 = (14004003155738682347159/3099044504245996706400:ℝ) := by
  rw [show harmonic 51 = _ from harmonicStep 50, harmonic50] <;> norm_num

private theorem harmonic52 : harmonic 52 = (14063600165435720745359/3099044504245996706400:ℝ) := by
  rw [show harmonic 52 = _ from harmonicStep 51, harmonic51] <;> norm_num

private theorem harmonic53 : harmonic 53 = (748469853272339196210427/164249358725037825439200:ℝ) := by
  rw [show harmonic 53 = _ from harmonicStep 52, harmonic52] <;> norm_num

private theorem harmonic54 : harmonic 54 = (250503836021181200128409/54749786241679275146400:ℝ) := by
  rw [show harmonic 54 = _ from harmonicStep 53, harmonic53] <;> norm_num

private theorem harmonic55 : harmonic 55 = (251499286680120823312889/54749786241679275146400:ℝ) := by
  rw [show harmonic 55 = _ from harmonicStep 54, harmonic54] <;> norm_num

private theorem harmonic56 : harmonic 56 = (252476961434436524654789/54749786241679275146400:ℝ) := by
  rw [show harmonic 56 = _ from harmonicStep 55, harmonic55] <;> norm_num

private theorem harmonic57 : harmonic 57 = (253437484000080020709989/54749786241679275146400:ℝ) := by
  rw [show harmonic 57 = _ from harmonicStep 56, harmonic56] <;> norm_num

private theorem harmonic58 : harmonic 58 = (254381445831833111660789/54749786241679275146400:ℝ) := by
  rw [show harmonic 58 = _ from harmonicStep 57, harmonic57] <;> norm_num

private theorem harmonic59 : harmonic 59 = (15063255090319832863132951/3230237388259077233637600:ℝ) := by
  rw [show harmonic 59 = _ from harmonicStep 58, harmonic58] <;> norm_num

private theorem harmonic60 : harmonic 60 = (15117092380124150817026911/3230237388259077233637600:ℝ) := by
  rw [show harmonic 60 = _ from harmonicStep 59, harmonic59] <;> norm_num


private theorem threshold1 : (1:ℝ) ≤ harmonic 1 + Real.exp (harmonic 1) * Real.log (harmonic 1) := by
  norm_num [harmonic1]


private theorem threshold2 : (3:ℝ) ≤ harmonic 2 + Real.exp (harmonic 2) * Real.log (harmonic 2) := by
  have hExp := Real.sum_le_exp_of_nonneg (x := (3/2:ℝ)) (by norm_num) 13
  have hLog := Real.sum_range_le_log_div (x := (1/5:ℝ)) (by norm_num) (by norm_num) 8
  rw [show (1+(1/5:ℝ))/(1-(1/5:ℝ)) = (3/2:ℝ) by norm_num] at hLog
  norm_num [Finset.sum_range_succ, Nat.factorial_succ] at hExp hLog
  have hE : (4481/1000:ℝ) ≤ Real.exp (3/2:ℝ) := by linarith only [hExp]
  have hL : (81/200:ℝ) ≤ Real.log (3/2:ℝ) := by linarith only [hLog]
  calc
    (3:ℝ) ≤ (3/2:ℝ) + (4481/1000:ℝ) * (81/200:ℝ) := by norm_num
    _ ≤ (3/2:ℝ) + Real.exp (3/2:ℝ) * Real.log (3/2:ℝ) :=
      add_le_add le_rfl (mul_le_mul hE hL (by norm_num) (Real.exp_pos _).le)
    _ ≤ _ := expressionMono (by norm_num) (by rw [harmonic2] <;> norm_num)


private theorem threshold3 : (4:ℝ) ≤ harmonic 3 + Real.exp (harmonic 3) * Real.log (harmonic 3) := by
  have hExp := Real.sum_le_exp_of_nonneg (x := (18333/10000:ℝ)) (by norm_num) 13
  have hLog := Real.sum_range_le_log_div (x := (8333/28333:ℝ)) (by norm_num) (by norm_num) 8
  rw [show (1+(8333/28333:ℝ))/(1-(8333/28333:ℝ)) = (18333/10000:ℝ) by norm_num] at hLog
  norm_num [Finset.sum_range_succ, Nat.factorial_succ] at hExp hLog
  have hE : (3127/500:ℝ) ≤ Real.exp (18333/10000:ℝ) := by linarith only [hExp]
  have hL : (303/500:ℝ) ≤ Real.log (18333/10000:ℝ) := by linarith only [hLog]
  calc
    (4:ℝ) ≤ (18333/10000:ℝ) + (3127/500:ℝ) * (303/500:ℝ) := by norm_num
    _ ≤ (18333/10000:ℝ) + Real.exp (18333/10000:ℝ) * Real.log (18333/10000:ℝ) :=
      add_le_add le_rfl (mul_le_mul hE hL (by norm_num) (Real.exp_pos _).le)
    _ ≤ _ := expressionMono (by norm_num) (by rw [harmonic3] <;> norm_num)


private theorem threshold4 : (7:ℝ) ≤ harmonic 4 + Real.exp (harmonic 4) * Real.log (harmonic 4) := by
  have hExp := Real.sum_le_exp_of_nonneg (x := (20833/10000:ℝ)) (by norm_num) 13
  have hLog := Real.sum_range_le_log_div (x := (10833/30833:ℝ)) (by norm_num) (by norm_num) 8
  rw [show (1+(10833/30833:ℝ))/(1-(10833/30833:ℝ)) = (20833/10000:ℝ) by norm_num] at hLog
  norm_num [Finset.sum_range_succ, Nat.factorial_succ] at hExp hLog
  have hE : (803/100:ℝ) ≤ Real.exp (20833/10000:ℝ) := by linarith only [hExp]
  have hL : (733/1000:ℝ) ≤ Real.log (20833/10000:ℝ) := by linarith only [hLog]
  calc
    (7:ℝ) ≤ (20833/10000:ℝ) + (803/100:ℝ) * (733/1000:ℝ) := by norm_num
    _ ≤ (20833/10000:ℝ) + Real.exp (20833/10000:ℝ) * Real.log (20833/10000:ℝ) :=
      add_le_add le_rfl (mul_le_mul hE hL (by norm_num) (Real.exp_pos _).le)
    _ ≤ _ := expressionMono (by norm_num) (by rw [harmonic4] <;> norm_num)


private theorem threshold6 : (12:ℝ) ≤ harmonic 6 + Real.exp (harmonic 6) * Real.log (harmonic 6) := by
  have hExp := Real.sum_le_exp_of_nonneg (x := (49/20:ℝ)) (by norm_num) 13
  have hLog := Real.sum_range_le_log_div (x := (29/69:ℝ)) (by norm_num) (by norm_num) 8
  rw [show (1+(29/69:ℝ))/(1-(29/69:ℝ)) = (49/20:ℝ) by norm_num] at hLog
  norm_num [Finset.sum_range_succ, Nat.factorial_succ] at hExp hLog
  have hE : (2897/250:ℝ) ≤ Real.exp (49/20:ℝ) := by linarith only [hExp]
  have hL : (112/125:ℝ) ≤ Real.log (49/20:ℝ) := by linarith only [hLog]
  calc
    (12:ℝ) ≤ (49/20:ℝ) + (2897/250:ℝ) * (112/125:ℝ) := by norm_num
    _ ≤ (49/20:ℝ) + Real.exp (49/20:ℝ) * Real.log (49/20:ℝ) :=
      add_le_add le_rfl (mul_le_mul hE hL (by norm_num) (Real.exp_pos _).le)
    _ ≤ _ := expressionMono (by norm_num) (by rw [harmonic6] <;> norm_num)


private theorem threshold8 : (15:ℝ) ≤ harmonic 8 + Real.exp (harmonic 8) * Real.log (harmonic 8) := by
  have hExp := Real.sum_le_exp_of_nonneg (x := (13589/5000:ℝ)) (by norm_num) 13
  have hLog := Real.sum_range_le_log_div (x := (8589/18589:ℝ)) (by norm_num) (by norm_num) 8
  rw [show (1+(8589/18589:ℝ))/(1-(8589/18589:ℝ)) = (13589/5000:ℝ) by norm_num] at hLog
  norm_num [Finset.sum_range_succ, Nat.factorial_succ] at hExp hLog
  have hE : (7573/500:ℝ) ≤ Real.exp (13589/5000:ℝ) := by linarith only [hExp]
  have hL : (999/1000:ℝ) ≤ Real.log (13589/5000:ℝ) := by linarith only [hLog]
  calc
    (15:ℝ) ≤ (13589/5000:ℝ) + (7573/500:ℝ) * (999/1000:ℝ) := by norm_num
    _ ≤ (13589/5000:ℝ) + Real.exp (13589/5000:ℝ) * Real.log (13589/5000:ℝ) :=
      add_le_add le_rfl (mul_le_mul hE hL (by norm_num) (Real.exp_pos _).le)
    _ ≤ _ := expressionMono (by norm_num) (by rw [harmonic8] <;> norm_num)


private theorem threshold10 : (18:ℝ) ≤ harmonic 10 + Real.exp (harmonic 10) * Real.log (harmonic 10) := by
  have hExp := Real.sum_le_exp_of_nonneg (x := (29289/10000:ℝ)) (by norm_num) 13
  have hLog := Real.sum_range_le_log_div (x := (19289/39289:ℝ)) (by norm_num) (by norm_num) 8
  rw [show (1+(19289/39289:ℝ))/(1-(19289/39289:ℝ)) = (29289/10000:ℝ) by norm_num] at hLog
  norm_num [Finset.sum_range_succ, Nat.factorial_succ] at hExp hLog
  have hE : (9353/500:ℝ) ≤ Real.exp (29289/10000:ℝ) := by linarith only [hExp]
  have hL : (537/500:ℝ) ≤ Real.log (29289/10000:ℝ) := by linarith only [hLog]
  calc
    (18:ℝ) ≤ (29289/10000:ℝ) + (9353/500:ℝ) * (537/500:ℝ) := by norm_num
    _ ≤ (29289/10000:ℝ) + Real.exp (29289/10000:ℝ) * Real.log (29289/10000:ℝ) :=
      add_le_add le_rfl (mul_le_mul hE hL (by norm_num) (Real.exp_pos _).le)
    _ ≤ _ := expressionMono (by norm_num) (by rw [harmonic10] <;> norm_num)


private theorem threshold12 : (28:ℝ) ≤ harmonic 12 + Real.exp (harmonic 12) * Real.log (harmonic 12) := by
  have hExp := Real.sum_le_exp_of_nonneg (x := (3879/1250:ℝ)) (by norm_num) 13
  have hLog := Real.sum_range_le_log_div (x := (2629/5129:ℝ)) (by norm_num) (by norm_num) 8
  rw [show (1+(2629/5129:ℝ))/(1-(2629/5129:ℝ)) = (3879/1250:ℝ) by norm_num] at hLog
  norm_num [Finset.sum_range_succ, Nat.factorial_succ] at hExp hLog
  have hE : (5567/250:ℝ) ≤ Real.exp (3879/1250:ℝ) := by linarith only [hExp]
  have hL : (283/250:ℝ) ≤ Real.log (3879/1250:ℝ) := by linarith only [hLog]
  calc
    (28:ℝ) ≤ (3879/1250:ℝ) + (5567/250:ℝ) * (283/250:ℝ) := by norm_num
    _ ≤ (3879/1250:ℝ) + Real.exp (3879/1250:ℝ) * Real.log (3879/1250:ℝ) :=
      add_le_add le_rfl (mul_le_mul hE hL (by norm_num) (Real.exp_pos _).le)
    _ ≤ _ := expressionMono (by norm_num) (by rw [harmonic12] <;> norm_num)


private theorem threshold16 : (31:ℝ) ≤ harmonic 16 + Real.exp (harmonic 16) * Real.log (harmonic 16) := by
  have hExp := Real.sum_le_exp_of_nonneg (x := (33807/10000:ℝ)) (by norm_num) 13
  have hLog := Real.sum_range_le_log_div (x := (23807/43807:ℝ)) (by norm_num) (by norm_num) 8
  rw [show (1+(23807/43807:ℝ))/(1-(23807/43807:ℝ)) = (33807/10000:ℝ) by norm_num] at hLog
  norm_num [Finset.sum_range_succ, Nat.factorial_succ] at hExp hLog
  have hE : (29389/1000:ℝ) ≤ Real.exp (33807/10000:ℝ) := by linarith only [hExp]
  have hL : (609/500:ℝ) ≤ Real.log (33807/10000:ℝ) := by linarith only [hLog]
  calc
    (31:ℝ) ≤ (33807/10000:ℝ) + (29389/1000:ℝ) * (609/500:ℝ) := by norm_num
    _ ≤ (33807/10000:ℝ) + Real.exp (33807/10000:ℝ) * Real.log (33807/10000:ℝ) :=
      add_le_add le_rfl (mul_le_mul hE hL (by norm_num) (Real.exp_pos _).le)
    _ ≤ _ := expressionMono (by norm_num) (by rw [harmonic16] <;> norm_num)


private theorem threshold18 : (39:ℝ) ≤ harmonic 18 + Real.exp (harmonic 18) * Real.log (harmonic 18) := by
  have hExp := Real.sum_le_exp_of_nonneg (x := (34951/10000:ℝ)) (by norm_num) 13
  have hLog := Real.sum_range_le_log_div (x := (24951/44951:ℝ)) (by norm_num) (by norm_num) 8
  rw [show (1+(24951/44951:ℝ))/(1-(24951/44951:ℝ)) = (34951/10000:ℝ) by norm_num] at hLog
  norm_num [Finset.sum_range_succ, Nat.factorial_succ] at hExp hLog
  have hE : (32951/1000:ℝ) ≤ Real.exp (34951/10000:ℝ) := by linarith only [hExp]
  have hL : (1251/1000:ℝ) ≤ Real.log (34951/10000:ℝ) := by linarith only [hLog]
  calc
    (39:ℝ) ≤ (34951/10000:ℝ) + (32951/1000:ℝ) * (1251/1000:ℝ) := by norm_num
    _ ≤ (34951/10000:ℝ) + Real.exp (34951/10000:ℝ) * Real.log (34951/10000:ℝ) :=
      add_le_add le_rfl (mul_le_mul hE hL (by norm_num) (Real.exp_pos _).le)
    _ ≤ _ := expressionMono (by norm_num) (by rw [harmonic18] <;> norm_num)


private theorem threshold20 : (42:ℝ) ≤ harmonic 20 + Real.exp (harmonic 20) * Real.log (harmonic 20) := by
  have hExp := Real.sum_le_exp_of_nonneg (x := (35977/10000:ℝ)) (by norm_num) 13
  have hLog := Real.sum_range_le_log_div (x := (25977/45977:ℝ)) (by norm_num) (by norm_num) 8
  rw [show (1+(25977/45977:ℝ))/(1-(25977/45977:ℝ)) = (35977/10000:ℝ) by norm_num] at hLog
  norm_num [Finset.sum_range_succ, Nat.factorial_succ] at hExp hLog
  have hE : (3651/100:ℝ) ≤ Real.exp (35977/10000:ℝ) := by linarith only [hExp]
  have hL : (32/25:ℝ) ≤ Real.log (35977/10000:ℝ) := by linarith only [hLog]
  calc
    (42:ℝ) ≤ (35977/10000:ℝ) + (3651/100:ℝ) * (32/25:ℝ) := by norm_num
    _ ≤ (35977/10000:ℝ) + Real.exp (35977/10000:ℝ) * Real.log (35977/10000:ℝ) :=
      add_le_add le_rfl (mul_le_mul hE hL (by norm_num) (Real.exp_pos _).le)
    _ ≤ _ := expressionMono (by norm_num) (by rw [harmonic20] <;> norm_num)


private theorem threshold24 : (60:ℝ) ≤ harmonic 24 + Real.exp (harmonic 24) * Real.log (harmonic 24) := by
  have hExp := Real.sum_le_exp_of_nonneg (x := (37759/10000:ℝ)) (by norm_num) 13
  have hLog := Real.sum_range_le_log_div (x := (27759/47759:ℝ)) (by norm_num) (by norm_num) 8
  rw [show (1+(27759/47759:ℝ))/(1-(27759/47759:ℝ)) = (37759/10000:ℝ) by norm_num] at hLog
  norm_num [Finset.sum_range_succ, Nat.factorial_succ] at hExp hLog
  have hE : (43629/1000:ℝ) ≤ Real.exp (37759/10000:ℝ) := by linarith only [hExp]
  have hL : (166/125:ℝ) ≤ Real.log (37759/10000:ℝ) := by linarith only [hLog]
  calc
    (60:ℝ) ≤ (37759/10000:ℝ) + (43629/1000:ℝ) * (166/125:ℝ) := by norm_num
    _ ≤ (37759/10000:ℝ) + Real.exp (37759/10000:ℝ) * Real.log (37759/10000:ℝ) :=
      add_le_add le_rfl (mul_le_mul hE hL (by norm_num) (Real.exp_pos _).le)
    _ ≤ _ := expressionMono (by norm_num) (by rw [harmonic24] <;> norm_num)


private theorem threshold30 : (72:ℝ) ≤ harmonic 30 + Real.exp (harmonic 30) * Real.log (harmonic 30) := by
  have hExp := Real.sum_le_exp_of_nonneg (x := (39949/10000:ℝ)) (by norm_num) 13
  have hLog := Real.sum_range_le_log_div (x := (29949/49949:ℝ)) (by norm_num) (by norm_num) 8
  rw [show (1+(29949/49949:ℝ))/(1-(29949/49949:ℝ)) = (39949/10000:ℝ) by norm_num] at hLog
  norm_num [Finset.sum_range_succ, Nat.factorial_succ] at hExp hLog
  have hE : (10861/200:ℝ) ≤ Real.exp (39949/10000:ℝ) := by linarith only [hExp]
  have hL : (173/125:ℝ) ≤ Real.log (39949/10000:ℝ) := by linarith only [hLog]
  calc
    (72:ℝ) ≤ (39949/10000:ℝ) + (10861/200:ℝ) * (173/125:ℝ) := by norm_num
    _ ≤ (39949/10000:ℝ) + Real.exp (39949/10000:ℝ) * Real.log (39949/10000:ℝ) :=
      add_le_add le_rfl (mul_le_mul hE hL (by norm_num) (Real.exp_pos _).le)
    _ ≤ _ := expressionMono (by norm_num) (by rw [harmonic30] <;> norm_num)


private theorem threshold36 : (91:ℝ) ≤ harmonic 36 + Real.exp (harmonic 36) * Real.log (harmonic 36) := by
  have hExp := Real.sum_le_exp_of_nonneg (x := (8349/2000:ℝ)) (by norm_num) 13
  have hLog := Real.sum_range_le_log_div (x := (6349/10349:ℝ)) (by norm_num) (by norm_num) 8
  rw [show (1+(6349/10349:ℝ))/(1-(6349/10349:ℝ)) = (8349/2000:ℝ) by norm_num] at hLog
  norm_num [Finset.sum_range_succ, Nat.factorial_succ] at hExp hLog
  have hE : (3249/50:ℝ) ≤ Real.exp (8349/2000:ℝ) := by linarith only [hExp]
  have hL : (357/250:ℝ) ≤ Real.log (8349/2000:ℝ) := by linarith only [hLog]
  calc
    (91:ℝ) ≤ (8349/2000:ℝ) + (3249/50:ℝ) * (357/250:ℝ) := by norm_num
    _ ≤ (8349/2000:ℝ) + Real.exp (8349/2000:ℝ) * Real.log (8349/2000:ℝ) :=
      add_le_add le_rfl (mul_le_mul hE hL (by norm_num) (Real.exp_pos _).le)
    _ ≤ _ := expressionMono (by norm_num) (by rw [harmonic36] <;> norm_num)


private theorem threshold42 : (96:ℝ) ≤ harmonic 42 + Real.exp (harmonic 42) * Real.log (harmonic 42) := by
  have hExp := Real.sum_le_exp_of_nonneg (x := (43267/10000:ℝ)) (by norm_num) 13
  have hLog := Real.sum_range_le_log_div (x := (33267/53267:ℝ)) (by norm_num) (by norm_num) 8
  rw [show (1+(33267/53267:ℝ))/(1-(33267/53267:ℝ)) = (43267/10000:ℝ) by norm_num] at hLog
  norm_num [Finset.sum_range_succ, Nat.factorial_succ] at hExp hLog
  have hE : (75651/1000:ℝ) ≤ Real.exp (43267/10000:ℝ) := by linarith only [hExp]
  have hL : (183/125:ℝ) ≤ Real.log (43267/10000:ℝ) := by linarith only [hLog]
  calc
    (96:ℝ) ≤ (43267/10000:ℝ) + (75651/1000:ℝ) * (183/125:ℝ) := by norm_num
    _ ≤ (43267/10000:ℝ) + Real.exp (43267/10000:ℝ) * Real.log (43267/10000:ℝ) :=
      add_le_add le_rfl (mul_le_mul hE hL (by norm_num) (Real.exp_pos _).le)
    _ ≤ _ := expressionMono (by norm_num) (by rw [harmonic42] <;> norm_num)


private theorem threshold48 : (124:ℝ) ≤ harmonic 48 + Real.exp (harmonic 48) * Real.log (harmonic 48) := by
  have hExp := Real.sum_le_exp_of_nonneg (x := (44587/10000:ℝ)) (by norm_num) 13
  have hLog := Real.sum_range_le_log_div (x := (34587/54587:ℝ)) (by norm_num) (by norm_num) 8
  rw [show (1+(34587/54587:ℝ))/(1-(34587/54587:ℝ)) = (44587/10000:ℝ) by norm_num] at hLog
  norm_num [Finset.sum_range_succ, Nat.factorial_succ] at hExp hLog
  have hE : (86311/1000:ℝ) ≤ Real.exp (44587/10000:ℝ) := by linarith only [hExp]
  have hL : (747/500:ℝ) ≤ Real.log (44587/10000:ℝ) := by linarith only [hLog]
  calc
    (124:ℝ) ≤ (44587/10000:ℝ) + (86311/1000:ℝ) * (747/500:ℝ) := by norm_num
    _ ≤ (44587/10000:ℝ) + Real.exp (44587/10000:ℝ) * Real.log (44587/10000:ℝ) :=
      add_le_add le_rfl (mul_le_mul hE hL (by norm_num) (Real.exp_pos _).le)
    _ ≤ _ := expressionMono (by norm_num) (by rw [harmonic48] <;> norm_num)


private theorem threshold60 : (168:ℝ) ≤ harmonic 60 + Real.exp (harmonic 60) * Real.log (harmonic 60) := by
  have hExp := Real.sum_le_exp_of_nonneg (x := (23399/5000:ℝ)) (by norm_num) 13
  have hLog := Real.sum_range_le_log_div (x := (18399/28399:ℝ)) (by norm_num) (by norm_num) 8
  rw [show (1+(18399/28399:ℝ))/(1-(18399/28399:ℝ)) = (23399/5000:ℝ) by norm_num] at hLog
  norm_num [Finset.sum_range_succ, Nat.factorial_succ] at hExp hLog
  have hE : (861/8:ℝ) ≤ Real.exp (23399/5000:ℝ) := by linarith only [hExp]
  have hL : (1543/1000:ℝ) ≤ Real.log (23399/5000:ℝ) := by linarith only [hLog]
  calc
    (168:ℝ) ≤ (23399/5000:ℝ) + (861/8:ℝ) * (1543/1000:ℝ) := by norm_num
    _ ≤ (23399/5000:ℝ) + Real.exp (23399/5000:ℝ) * Real.log (23399/5000:ℝ) :=
      add_le_add le_rfl (mul_le_mul hE hL (by norm_num) (Real.exp_pos _).le)
    _ ≤ _ := expressionMono (by norm_num) (by rw [harmonic60] <;> norm_num)

set_option maxHeartbeats 1600000 in
theorem target_bound : target_pred (1) := by
  refine ⟨by norm_num,?_⟩
  intro n hn hmax
  dsimp only
  rw [← Nat.cast_sum]
  show (↑(∑ d ∈ Nat.divisors n, d):ℝ) ≤ 1 * (harmonic n + Real.exp (harmonic n) * Real.log (harmonic n))
  rw [one_mul]
  interval_cases n
  · rw [show (∑ d ∈ Nat.divisors 1, d) = 1 by decide]
    exact (by norm_num : ((1:ℕ):ℝ) ≤ 1).trans (threshold1.trans
      (expressionMono (by rw [harmonic1] <;> norm_num) (harmonicMono (by decide))))
  · rw [show (∑ d ∈ Nat.divisors 2, d) = 3 by decide]
    exact (by norm_num : ((3:ℕ):ℝ) ≤ 3).trans (threshold2.trans
      (expressionMono (by rw [harmonic2] <;> norm_num) (harmonicMono (by decide))))
  · rw [show (∑ d ∈ Nat.divisors 3, d) = 4 by decide]
    exact (by norm_num : ((4:ℕ):ℝ) ≤ 4).trans (threshold3.trans
      (expressionMono (by rw [harmonic3] <;> norm_num) (harmonicMono (by decide))))
  · rw [show (∑ d ∈ Nat.divisors 4, d) = 7 by decide]
    exact (by norm_num : ((7:ℕ):ℝ) ≤ 7).trans (threshold4.trans
      (expressionMono (by rw [harmonic4] <;> norm_num) (harmonicMono (by decide))))
  · rw [show (∑ d ∈ Nat.divisors 5, d) = 6 by decide]
    exact (by norm_num : ((6:ℕ):ℝ) ≤ 7).trans (threshold4.trans
      (expressionMono (by rw [harmonic4] <;> norm_num) (harmonicMono (by decide))))
  · rw [show (∑ d ∈ Nat.divisors 6, d) = 12 by decide]
    exact (by norm_num : ((12:ℕ):ℝ) ≤ 12).trans (threshold6.trans
      (expressionMono (by rw [harmonic6] <;> norm_num) (harmonicMono (by decide))))
  · rw [show (∑ d ∈ Nat.divisors 7, d) = 8 by decide]
    exact (by norm_num : ((8:ℕ):ℝ) ≤ 12).trans (threshold6.trans
      (expressionMono (by rw [harmonic6] <;> norm_num) (harmonicMono (by decide))))
  · rw [show (∑ d ∈ Nat.divisors 8, d) = 15 by decide]
    exact (by norm_num : ((15:ℕ):ℝ) ≤ 15).trans (threshold8.trans
      (expressionMono (by rw [harmonic8] <;> norm_num) (harmonicMono (by decide))))
  · rw [show (∑ d ∈ Nat.divisors 9, d) = 13 by decide]
    exact (by norm_num : ((13:ℕ):ℝ) ≤ 15).trans (threshold8.trans
      (expressionMono (by rw [harmonic8] <;> norm_num) (harmonicMono (by decide))))
  · rw [show (∑ d ∈ Nat.divisors 10, d) = 18 by decide]
    exact (by norm_num : ((18:ℕ):ℝ) ≤ 18).trans (threshold10.trans
      (expressionMono (by rw [harmonic10] <;> norm_num) (harmonicMono (by decide))))
  · rw [show (∑ d ∈ Nat.divisors 11, d) = 12 by decide]
    exact (by norm_num : ((12:ℕ):ℝ) ≤ 18).trans (threshold10.trans
      (expressionMono (by rw [harmonic10] <;> norm_num) (harmonicMono (by decide))))
  · rw [show (∑ d ∈ Nat.divisors 12, d) = 28 by decide]
    exact (by norm_num : ((28:ℕ):ℝ) ≤ 28).trans (threshold12.trans
      (expressionMono (by rw [harmonic12] <;> norm_num) (harmonicMono (by decide))))
  · rw [show (∑ d ∈ Nat.divisors 13, d) = 14 by decide]
    exact (by norm_num : ((14:ℕ):ℝ) ≤ 28).trans (threshold12.trans
      (expressionMono (by rw [harmonic12] <;> norm_num) (harmonicMono (by decide))))
  · rw [show (∑ d ∈ Nat.divisors 14, d) = 24 by decide]
    exact (by norm_num : ((24:ℕ):ℝ) ≤ 28).trans (threshold12.trans
      (expressionMono (by rw [harmonic12] <;> norm_num) (harmonicMono (by decide))))
  · rw [show (∑ d ∈ Nat.divisors 15, d) = 24 by decide]
    exact (by norm_num : ((24:ℕ):ℝ) ≤ 28).trans (threshold12.trans
      (expressionMono (by rw [harmonic12] <;> norm_num) (harmonicMono (by decide))))
  · rw [show (∑ d ∈ Nat.divisors 16, d) = 31 by decide]
    exact (by norm_num : ((31:ℕ):ℝ) ≤ 31).trans (threshold16.trans
      (expressionMono (by rw [harmonic16] <;> norm_num) (harmonicMono (by decide))))
  · rw [show (∑ d ∈ Nat.divisors 17, d) = 18 by decide]
    exact (by norm_num : ((18:ℕ):ℝ) ≤ 31).trans (threshold16.trans
      (expressionMono (by rw [harmonic16] <;> norm_num) (harmonicMono (by decide))))
  · rw [show (∑ d ∈ Nat.divisors 18, d) = 39 by decide]
    exact (by norm_num : ((39:ℕ):ℝ) ≤ 39).trans (threshold18.trans
      (expressionMono (by rw [harmonic18] <;> norm_num) (harmonicMono (by decide))))
  · rw [show (∑ d ∈ Nat.divisors 19, d) = 20 by decide]
    exact (by norm_num : ((20:ℕ):ℝ) ≤ 39).trans (threshold18.trans
      (expressionMono (by rw [harmonic18] <;> norm_num) (harmonicMono (by decide))))
  · rw [show (∑ d ∈ Nat.divisors 20, d) = 42 by decide]
    exact (by norm_num : ((42:ℕ):ℝ) ≤ 42).trans (threshold20.trans
      (expressionMono (by rw [harmonic20] <;> norm_num) (harmonicMono (by decide))))
  · rw [show (∑ d ∈ Nat.divisors 21, d) = 32 by decide]
    exact (by norm_num : ((32:ℕ):ℝ) ≤ 42).trans (threshold20.trans
      (expressionMono (by rw [harmonic20] <;> norm_num) (harmonicMono (by decide))))
  · rw [show (∑ d ∈ Nat.divisors 22, d) = 36 by decide]
    exact (by norm_num : ((36:ℕ):ℝ) ≤ 42).trans (threshold20.trans
      (expressionMono (by rw [harmonic20] <;> norm_num) (harmonicMono (by decide))))
  · rw [show (∑ d ∈ Nat.divisors 23, d) = 24 by decide]
    exact (by norm_num : ((24:ℕ):ℝ) ≤ 42).trans (threshold20.trans
      (expressionMono (by rw [harmonic20] <;> norm_num) (harmonicMono (by decide))))
  · rw [show (∑ d ∈ Nat.divisors 24, d) = 60 by decide]
    exact (by norm_num : ((60:ℕ):ℝ) ≤ 60).trans (threshold24.trans
      (expressionMono (by rw [harmonic24] <;> norm_num) (harmonicMono (by decide))))
  · rw [show (∑ d ∈ Nat.divisors 25, d) = 31 by decide]
    exact (by norm_num : ((31:ℕ):ℝ) ≤ 60).trans (threshold24.trans
      (expressionMono (by rw [harmonic24] <;> norm_num) (harmonicMono (by decide))))
  · rw [show (∑ d ∈ Nat.divisors 26, d) = 42 by decide]
    exact (by norm_num : ((42:ℕ):ℝ) ≤ 60).trans (threshold24.trans
      (expressionMono (by rw [harmonic24] <;> norm_num) (harmonicMono (by decide))))
  · rw [show (∑ d ∈ Nat.divisors 27, d) = 40 by decide]
    exact (by norm_num : ((40:ℕ):ℝ) ≤ 60).trans (threshold24.trans
      (expressionMono (by rw [harmonic24] <;> norm_num) (harmonicMono (by decide))))
  · rw [show (∑ d ∈ Nat.divisors 28, d) = 56 by decide]
    exact (by norm_num : ((56:ℕ):ℝ) ≤ 60).trans (threshold24.trans
      (expressionMono (by rw [harmonic24] <;> norm_num) (harmonicMono (by decide))))
  · rw [show (∑ d ∈ Nat.divisors 29, d) = 30 by decide]
    exact (by norm_num : ((30:ℕ):ℝ) ≤ 60).trans (threshold24.trans
      (expressionMono (by rw [harmonic24] <;> norm_num) (harmonicMono (by decide))))
  · rw [show (∑ d ∈ Nat.divisors 30, d) = 72 by decide]
    exact (by norm_num : ((72:ℕ):ℝ) ≤ 72).trans (threshold30.trans
      (expressionMono (by rw [harmonic30] <;> norm_num) (harmonicMono (by decide))))
  · rw [show (∑ d ∈ Nat.divisors 31, d) = 32 by decide]
    exact (by norm_num : ((32:ℕ):ℝ) ≤ 72).trans (threshold30.trans
      (expressionMono (by rw [harmonic30] <;> norm_num) (harmonicMono (by decide))))
  · rw [show (∑ d ∈ Nat.divisors 32, d) = 63 by decide]
    exact (by norm_num : ((63:ℕ):ℝ) ≤ 72).trans (threshold30.trans
      (expressionMono (by rw [harmonic30] <;> norm_num) (harmonicMono (by decide))))
  · rw [show (∑ d ∈ Nat.divisors 33, d) = 48 by decide]
    exact (by norm_num : ((48:ℕ):ℝ) ≤ 72).trans (threshold30.trans
      (expressionMono (by rw [harmonic30] <;> norm_num) (harmonicMono (by decide))))
  · rw [show (∑ d ∈ Nat.divisors 34, d) = 54 by decide]
    exact (by norm_num : ((54:ℕ):ℝ) ≤ 72).trans (threshold30.trans
      (expressionMono (by rw [harmonic30] <;> norm_num) (harmonicMono (by decide))))
  · rw [show (∑ d ∈ Nat.divisors 35, d) = 48 by decide]
    exact (by norm_num : ((48:ℕ):ℝ) ≤ 72).trans (threshold30.trans
      (expressionMono (by rw [harmonic30] <;> norm_num) (harmonicMono (by decide))))
  · rw [show (∑ d ∈ Nat.divisors 36, d) = 91 by decide]
    exact (by norm_num : ((91:ℕ):ℝ) ≤ 91).trans (threshold36.trans
      (expressionMono (by rw [harmonic36] <;> norm_num) (harmonicMono (by decide))))
  · rw [show (∑ d ∈ Nat.divisors 37, d) = 38 by decide]
    exact (by norm_num : ((38:ℕ):ℝ) ≤ 91).trans (threshold36.trans
      (expressionMono (by rw [harmonic36] <;> norm_num) (harmonicMono (by decide))))
  · rw [show (∑ d ∈ Nat.divisors 38, d) = 60 by decide]
    exact (by norm_num : ((60:ℕ):ℝ) ≤ 91).trans (threshold36.trans
      (expressionMono (by rw [harmonic36] <;> norm_num) (harmonicMono (by decide))))
  · rw [show (∑ d ∈ Nat.divisors 39, d) = 56 by decide]
    exact (by norm_num : ((56:ℕ):ℝ) ≤ 91).trans (threshold36.trans
      (expressionMono (by rw [harmonic36] <;> norm_num) (harmonicMono (by decide))))
  · rw [show (∑ d ∈ Nat.divisors 40, d) = 90 by decide]
    exact (by norm_num : ((90:ℕ):ℝ) ≤ 91).trans (threshold36.trans
      (expressionMono (by rw [harmonic36] <;> norm_num) (harmonicMono (by decide))))
  · rw [show (∑ d ∈ Nat.divisors 41, d) = 42 by decide]
    exact (by norm_num : ((42:ℕ):ℝ) ≤ 91).trans (threshold36.trans
      (expressionMono (by rw [harmonic36] <;> norm_num) (harmonicMono (by decide))))
  · rw [show (∑ d ∈ Nat.divisors 42, d) = 96 by decide]
    exact (by norm_num : ((96:ℕ):ℝ) ≤ 96).trans (threshold42.trans
      (expressionMono (by rw [harmonic42] <;> norm_num) (harmonicMono (by decide))))
  · rw [show (∑ d ∈ Nat.divisors 43, d) = 44 by decide]
    exact (by norm_num : ((44:ℕ):ℝ) ≤ 96).trans (threshold42.trans
      (expressionMono (by rw [harmonic42] <;> norm_num) (harmonicMono (by decide))))
  · rw [show (∑ d ∈ Nat.divisors 44, d) = 84 by decide]
    exact (by norm_num : ((84:ℕ):ℝ) ≤ 96).trans (threshold42.trans
      (expressionMono (by rw [harmonic42] <;> norm_num) (harmonicMono (by decide))))
  · rw [show (∑ d ∈ Nat.divisors 45, d) = 78 by decide]
    exact (by norm_num : ((78:ℕ):ℝ) ≤ 96).trans (threshold42.trans
      (expressionMono (by rw [harmonic42] <;> norm_num) (harmonicMono (by decide))))
  · rw [show (∑ d ∈ Nat.divisors 46, d) = 72 by decide]
    exact (by norm_num : ((72:ℕ):ℝ) ≤ 96).trans (threshold42.trans
      (expressionMono (by rw [harmonic42] <;> norm_num) (harmonicMono (by decide))))
  · rw [show (∑ d ∈ Nat.divisors 47, d) = 48 by decide]
    exact (by norm_num : ((48:ℕ):ℝ) ≤ 96).trans (threshold42.trans
      (expressionMono (by rw [harmonic42] <;> norm_num) (harmonicMono (by decide))))
  · rw [show (∑ d ∈ Nat.divisors 48, d) = 124 by decide]
    exact (by norm_num : ((124:ℕ):ℝ) ≤ 124).trans (threshold48.trans
      (expressionMono (by rw [harmonic48] <;> norm_num) (harmonicMono (by decide))))
  · rw [show (∑ d ∈ Nat.divisors 49, d) = 57 by decide]
    exact (by norm_num : ((57:ℕ):ℝ) ≤ 124).trans (threshold48.trans
      (expressionMono (by rw [harmonic48] <;> norm_num) (harmonicMono (by decide))))
  · rw [show (∑ d ∈ Nat.divisors 50, d) = 93 by decide]
    exact (by norm_num : ((93:ℕ):ℝ) ≤ 124).trans (threshold48.trans
      (expressionMono (by rw [harmonic48] <;> norm_num) (harmonicMono (by decide))))
  · rw [show (∑ d ∈ Nat.divisors 51, d) = 72 by decide]
    exact (by norm_num : ((72:ℕ):ℝ) ≤ 124).trans (threshold48.trans
      (expressionMono (by rw [harmonic48] <;> norm_num) (harmonicMono (by decide))))
  · rw [show (∑ d ∈ Nat.divisors 52, d) = 98 by decide]
    exact (by norm_num : ((98:ℕ):ℝ) ≤ 124).trans (threshold48.trans
      (expressionMono (by rw [harmonic48] <;> norm_num) (harmonicMono (by decide))))
  · rw [show (∑ d ∈ Nat.divisors 53, d) = 54 by decide]
    exact (by norm_num : ((54:ℕ):ℝ) ≤ 124).trans (threshold48.trans
      (expressionMono (by rw [harmonic48] <;> norm_num) (harmonicMono (by decide))))
  · rw [show (∑ d ∈ Nat.divisors 54, d) = 120 by decide]
    exact (by norm_num : ((120:ℕ):ℝ) ≤ 124).trans (threshold48.trans
      (expressionMono (by rw [harmonic48] <;> norm_num) (harmonicMono (by decide))))
  · rw [show (∑ d ∈ Nat.divisors 55, d) = 72 by decide]
    exact (by norm_num : ((72:ℕ):ℝ) ≤ 124).trans (threshold48.trans
      (expressionMono (by rw [harmonic48] <;> norm_num) (harmonicMono (by decide))))
  · rw [show (∑ d ∈ Nat.divisors 56, d) = 120 by decide]
    exact (by norm_num : ((120:ℕ):ℝ) ≤ 124).trans (threshold48.trans
      (expressionMono (by rw [harmonic48] <;> norm_num) (harmonicMono (by decide))))
  · rw [show (∑ d ∈ Nat.divisors 57, d) = 80 by decide]
    exact (by norm_num : ((80:ℕ):ℝ) ≤ 124).trans (threshold48.trans
      (expressionMono (by rw [harmonic48] <;> norm_num) (harmonicMono (by decide))))
  · rw [show (∑ d ∈ Nat.divisors 58, d) = 90 by decide]
    exact (by norm_num : ((90:ℕ):ℝ) ≤ 124).trans (threshold48.trans
      (expressionMono (by rw [harmonic48] <;> norm_num) (harmonicMono (by decide))))
  · rw [show (∑ d ∈ Nat.divisors 59, d) = 60 by decide]
    exact (by norm_num : ((60:ℕ):ℝ) ≤ 124).trans (threshold48.trans
      (expressionMono (by rw [harmonic48] <;> norm_num) (harmonicMono (by decide))))
  · rw [show (∑ d ∈ Nat.divisors 60, d) = 168 by decide]
    exact (by norm_num : ((168:ℕ):ℝ) ≤ 168).trans (threshold60.trans
      (expressionMono (by rw [harmonic60] <;> norm_num) (harmonicMono (by decide))))

end SharpBounds

#print axioms SharpBounds.target_bound
