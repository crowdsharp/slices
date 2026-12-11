import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.NumberTheory.ArithmeticFunction.Misc

namespace SharpBounds

/-- Pólya Liouville summatory bound on `[2, 100]`: `∑_{k=1}^n (-1)^(Ω(k)) ≤ C` (`C = 0`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ n : ℕ, 2 ≤ n → n ≤ 100 →
    (∑ k ∈ Finset.Icc 1 n, ((-1 : ℝ) ^ (Nat.primeFactorsList k).length)) ≤ C

end SharpBounds

namespace SharpBounds
private theorem omega2 : ArithmeticFunction.cardFactors 2 = 1 := by
  rw [ArithmeticFunction.cardFactors_apply_prime (by decide : Nat.Prime 2)]

private theorem omega3 : ArithmeticFunction.cardFactors 3 = 1 := by
  rw [ArithmeticFunction.cardFactors_apply_prime (by decide : Nat.Prime 3)]

private theorem omega4 : ArithmeticFunction.cardFactors 4 = 2 := by
  rw [show (4:ℕ) = 2*2 by decide, ArithmeticFunction.cardFactors_mul (by decide) (by decide)]
  simp only [omega2, omega2]

private theorem omega5 : ArithmeticFunction.cardFactors 5 = 1 := by
  rw [ArithmeticFunction.cardFactors_apply_prime (by decide : Nat.Prime 5)]

private theorem omega6 : ArithmeticFunction.cardFactors 6 = 2 := by
  rw [show (6:ℕ) = 2*3 by decide, ArithmeticFunction.cardFactors_mul (by decide) (by decide)]
  simp only [omega2, omega3]

private theorem omega7 : ArithmeticFunction.cardFactors 7 = 1 := by
  rw [ArithmeticFunction.cardFactors_apply_prime (by decide : Nat.Prime 7)]

private theorem omega8 : ArithmeticFunction.cardFactors 8 = 3 := by
  rw [show (8:ℕ) = 2*4 by decide, ArithmeticFunction.cardFactors_mul (by decide) (by decide)]
  simp only [omega2, omega4]

private theorem omega9 : ArithmeticFunction.cardFactors 9 = 2 := by
  rw [show (9:ℕ) = 3*3 by decide, ArithmeticFunction.cardFactors_mul (by decide) (by decide)]
  simp only [omega3, omega3]

private theorem omega10 : ArithmeticFunction.cardFactors 10 = 2 := by
  rw [show (10:ℕ) = 2*5 by decide, ArithmeticFunction.cardFactors_mul (by decide) (by decide)]
  simp only [omega2, omega5]

private theorem omega11 : ArithmeticFunction.cardFactors 11 = 1 := by
  rw [ArithmeticFunction.cardFactors_apply_prime (by decide : Nat.Prime 11)]

private theorem omega12 : ArithmeticFunction.cardFactors 12 = 3 := by
  rw [show (12:ℕ) = 2*6 by decide, ArithmeticFunction.cardFactors_mul (by decide) (by decide)]
  simp only [omega2, omega6]

private theorem omega13 : ArithmeticFunction.cardFactors 13 = 1 := by
  rw [ArithmeticFunction.cardFactors_apply_prime (by decide : Nat.Prime 13)]

private theorem omega14 : ArithmeticFunction.cardFactors 14 = 2 := by
  rw [show (14:ℕ) = 2*7 by decide, ArithmeticFunction.cardFactors_mul (by decide) (by decide)]
  simp only [omega2, omega7]

private theorem omega15 : ArithmeticFunction.cardFactors 15 = 2 := by
  rw [show (15:ℕ) = 3*5 by decide, ArithmeticFunction.cardFactors_mul (by decide) (by decide)]
  simp only [omega3, omega5]

private theorem omega16 : ArithmeticFunction.cardFactors 16 = 4 := by
  rw [show (16:ℕ) = 2*8 by decide, ArithmeticFunction.cardFactors_mul (by decide) (by decide)]
  simp only [omega2, omega8]

private theorem omega17 : ArithmeticFunction.cardFactors 17 = 1 := by
  rw [ArithmeticFunction.cardFactors_apply_prime (by decide : Nat.Prime 17)]

private theorem omega18 : ArithmeticFunction.cardFactors 18 = 3 := by
  rw [show (18:ℕ) = 2*9 by decide, ArithmeticFunction.cardFactors_mul (by decide) (by decide)]
  simp only [omega2, omega9]

private theorem omega19 : ArithmeticFunction.cardFactors 19 = 1 := by
  rw [ArithmeticFunction.cardFactors_apply_prime (by decide : Nat.Prime 19)]

private theorem omega20 : ArithmeticFunction.cardFactors 20 = 3 := by
  rw [show (20:ℕ) = 2*10 by decide, ArithmeticFunction.cardFactors_mul (by decide) (by decide)]
  simp only [omega2, omega10]

private theorem omega21 : ArithmeticFunction.cardFactors 21 = 2 := by
  rw [show (21:ℕ) = 3*7 by decide, ArithmeticFunction.cardFactors_mul (by decide) (by decide)]
  simp only [omega3, omega7]

private theorem omega22 : ArithmeticFunction.cardFactors 22 = 2 := by
  rw [show (22:ℕ) = 2*11 by decide, ArithmeticFunction.cardFactors_mul (by decide) (by decide)]
  simp only [omega2, omega11]

private theorem omega23 : ArithmeticFunction.cardFactors 23 = 1 := by
  rw [ArithmeticFunction.cardFactors_apply_prime (by decide : Nat.Prime 23)]

private theorem omega24 : ArithmeticFunction.cardFactors 24 = 4 := by
  rw [show (24:ℕ) = 2*12 by decide, ArithmeticFunction.cardFactors_mul (by decide) (by decide)]
  simp only [omega2, omega12]

private theorem omega25 : ArithmeticFunction.cardFactors 25 = 2 := by
  rw [show (25:ℕ) = 5*5 by decide, ArithmeticFunction.cardFactors_mul (by decide) (by decide)]
  simp only [omega5, omega5]

private theorem omega26 : ArithmeticFunction.cardFactors 26 = 2 := by
  rw [show (26:ℕ) = 2*13 by decide, ArithmeticFunction.cardFactors_mul (by decide) (by decide)]
  simp only [omega2, omega13]

private theorem omega27 : ArithmeticFunction.cardFactors 27 = 3 := by
  rw [show (27:ℕ) = 3*9 by decide, ArithmeticFunction.cardFactors_mul (by decide) (by decide)]
  simp only [omega3, omega9]

private theorem omega28 : ArithmeticFunction.cardFactors 28 = 3 := by
  rw [show (28:ℕ) = 2*14 by decide, ArithmeticFunction.cardFactors_mul (by decide) (by decide)]
  simp only [omega2, omega14]

private theorem omega29 : ArithmeticFunction.cardFactors 29 = 1 := by
  rw [ArithmeticFunction.cardFactors_apply_prime (by decide : Nat.Prime 29)]

private theorem omega30 : ArithmeticFunction.cardFactors 30 = 3 := by
  rw [show (30:ℕ) = 2*15 by decide, ArithmeticFunction.cardFactors_mul (by decide) (by decide)]
  simp only [omega2, omega15]

private theorem omega31 : ArithmeticFunction.cardFactors 31 = 1 := by
  rw [ArithmeticFunction.cardFactors_apply_prime (by decide : Nat.Prime 31)]

private theorem omega32 : ArithmeticFunction.cardFactors 32 = 5 := by
  rw [show (32:ℕ) = 2*16 by decide, ArithmeticFunction.cardFactors_mul (by decide) (by decide)]
  simp only [omega2, omega16]

private theorem omega33 : ArithmeticFunction.cardFactors 33 = 2 := by
  rw [show (33:ℕ) = 3*11 by decide, ArithmeticFunction.cardFactors_mul (by decide) (by decide)]
  simp only [omega3, omega11]

private theorem omega34 : ArithmeticFunction.cardFactors 34 = 2 := by
  rw [show (34:ℕ) = 2*17 by decide, ArithmeticFunction.cardFactors_mul (by decide) (by decide)]
  simp only [omega2, omega17]

private theorem omega35 : ArithmeticFunction.cardFactors 35 = 2 := by
  rw [show (35:ℕ) = 5*7 by decide, ArithmeticFunction.cardFactors_mul (by decide) (by decide)]
  simp only [omega5, omega7]

private theorem omega36 : ArithmeticFunction.cardFactors 36 = 4 := by
  rw [show (36:ℕ) = 2*18 by decide, ArithmeticFunction.cardFactors_mul (by decide) (by decide)]
  simp only [omega2, omega18]

private theorem omega37 : ArithmeticFunction.cardFactors 37 = 1 := by
  rw [ArithmeticFunction.cardFactors_apply_prime (by decide : Nat.Prime 37)]

private theorem omega38 : ArithmeticFunction.cardFactors 38 = 2 := by
  rw [show (38:ℕ) = 2*19 by decide, ArithmeticFunction.cardFactors_mul (by decide) (by decide)]
  simp only [omega2, omega19]

private theorem omega39 : ArithmeticFunction.cardFactors 39 = 2 := by
  rw [show (39:ℕ) = 3*13 by decide, ArithmeticFunction.cardFactors_mul (by decide) (by decide)]
  simp only [omega3, omega13]

private theorem omega40 : ArithmeticFunction.cardFactors 40 = 4 := by
  rw [show (40:ℕ) = 2*20 by decide, ArithmeticFunction.cardFactors_mul (by decide) (by decide)]
  simp only [omega2, omega20]

private theorem omega41 : ArithmeticFunction.cardFactors 41 = 1 := by
  rw [ArithmeticFunction.cardFactors_apply_prime (by decide : Nat.Prime 41)]

private theorem omega42 : ArithmeticFunction.cardFactors 42 = 3 := by
  rw [show (42:ℕ) = 2*21 by decide, ArithmeticFunction.cardFactors_mul (by decide) (by decide)]
  simp only [omega2, omega21]

private theorem omega43 : ArithmeticFunction.cardFactors 43 = 1 := by
  rw [ArithmeticFunction.cardFactors_apply_prime (by decide : Nat.Prime 43)]

private theorem omega44 : ArithmeticFunction.cardFactors 44 = 3 := by
  rw [show (44:ℕ) = 2*22 by decide, ArithmeticFunction.cardFactors_mul (by decide) (by decide)]
  simp only [omega2, omega22]

private theorem omega45 : ArithmeticFunction.cardFactors 45 = 3 := by
  rw [show (45:ℕ) = 3*15 by decide, ArithmeticFunction.cardFactors_mul (by decide) (by decide)]
  simp only [omega3, omega15]

private theorem omega46 : ArithmeticFunction.cardFactors 46 = 2 := by
  rw [show (46:ℕ) = 2*23 by decide, ArithmeticFunction.cardFactors_mul (by decide) (by decide)]
  simp only [omega2, omega23]

private theorem omega47 : ArithmeticFunction.cardFactors 47 = 1 := by
  rw [ArithmeticFunction.cardFactors_apply_prime (by decide : Nat.Prime 47)]

private theorem omega48 : ArithmeticFunction.cardFactors 48 = 5 := by
  rw [show (48:ℕ) = 2*24 by decide, ArithmeticFunction.cardFactors_mul (by decide) (by decide)]
  simp only [omega2, omega24]

private theorem omega49 : ArithmeticFunction.cardFactors 49 = 2 := by
  rw [show (49:ℕ) = 7*7 by decide, ArithmeticFunction.cardFactors_mul (by decide) (by decide)]
  simp only [omega7, omega7]

private theorem omega50 : ArithmeticFunction.cardFactors 50 = 3 := by
  rw [show (50:ℕ) = 2*25 by decide, ArithmeticFunction.cardFactors_mul (by decide) (by decide)]
  simp only [omega2, omega25]

private theorem omega51 : ArithmeticFunction.cardFactors 51 = 2 := by
  rw [show (51:ℕ) = 3*17 by decide, ArithmeticFunction.cardFactors_mul (by decide) (by decide)]
  simp only [omega3, omega17]

private theorem omega52 : ArithmeticFunction.cardFactors 52 = 3 := by
  rw [show (52:ℕ) = 2*26 by decide, ArithmeticFunction.cardFactors_mul (by decide) (by decide)]
  simp only [omega2, omega26]

private theorem omega53 : ArithmeticFunction.cardFactors 53 = 1 := by
  rw [ArithmeticFunction.cardFactors_apply_prime (by decide : Nat.Prime 53)]

private theorem omega54 : ArithmeticFunction.cardFactors 54 = 4 := by
  rw [show (54:ℕ) = 2*27 by decide, ArithmeticFunction.cardFactors_mul (by decide) (by decide)]
  simp only [omega2, omega27]

private theorem omega55 : ArithmeticFunction.cardFactors 55 = 2 := by
  rw [show (55:ℕ) = 5*11 by decide, ArithmeticFunction.cardFactors_mul (by decide) (by decide)]
  simp only [omega5, omega11]

private theorem omega56 : ArithmeticFunction.cardFactors 56 = 4 := by
  rw [show (56:ℕ) = 2*28 by decide, ArithmeticFunction.cardFactors_mul (by decide) (by decide)]
  simp only [omega2, omega28]

private theorem omega57 : ArithmeticFunction.cardFactors 57 = 2 := by
  rw [show (57:ℕ) = 3*19 by decide, ArithmeticFunction.cardFactors_mul (by decide) (by decide)]
  simp only [omega3, omega19]

private theorem omega58 : ArithmeticFunction.cardFactors 58 = 2 := by
  rw [show (58:ℕ) = 2*29 by decide, ArithmeticFunction.cardFactors_mul (by decide) (by decide)]
  simp only [omega2, omega29]

private theorem omega59 : ArithmeticFunction.cardFactors 59 = 1 := by
  rw [ArithmeticFunction.cardFactors_apply_prime (by decide : Nat.Prime 59)]

private theorem omega60 : ArithmeticFunction.cardFactors 60 = 4 := by
  rw [show (60:ℕ) = 2*30 by decide, ArithmeticFunction.cardFactors_mul (by decide) (by decide)]
  simp only [omega2, omega30]

private theorem omega61 : ArithmeticFunction.cardFactors 61 = 1 := by
  rw [ArithmeticFunction.cardFactors_apply_prime (by decide : Nat.Prime 61)]

private theorem omega62 : ArithmeticFunction.cardFactors 62 = 2 := by
  rw [show (62:ℕ) = 2*31 by decide, ArithmeticFunction.cardFactors_mul (by decide) (by decide)]
  simp only [omega2, omega31]

private theorem omega63 : ArithmeticFunction.cardFactors 63 = 3 := by
  rw [show (63:ℕ) = 3*21 by decide, ArithmeticFunction.cardFactors_mul (by decide) (by decide)]
  simp only [omega3, omega21]

private theorem omega64 : ArithmeticFunction.cardFactors 64 = 6 := by
  rw [show (64:ℕ) = 2*32 by decide, ArithmeticFunction.cardFactors_mul (by decide) (by decide)]
  simp only [omega2, omega32]

private theorem omega65 : ArithmeticFunction.cardFactors 65 = 2 := by
  rw [show (65:ℕ) = 5*13 by decide, ArithmeticFunction.cardFactors_mul (by decide) (by decide)]
  simp only [omega5, omega13]

private theorem omega66 : ArithmeticFunction.cardFactors 66 = 3 := by
  rw [show (66:ℕ) = 2*33 by decide, ArithmeticFunction.cardFactors_mul (by decide) (by decide)]
  simp only [omega2, omega33]

private theorem omega67 : ArithmeticFunction.cardFactors 67 = 1 := by
  rw [ArithmeticFunction.cardFactors_apply_prime (by decide : Nat.Prime 67)]

private theorem omega68 : ArithmeticFunction.cardFactors 68 = 3 := by
  rw [show (68:ℕ) = 2*34 by decide, ArithmeticFunction.cardFactors_mul (by decide) (by decide)]
  simp only [omega2, omega34]

private theorem omega69 : ArithmeticFunction.cardFactors 69 = 2 := by
  rw [show (69:ℕ) = 3*23 by decide, ArithmeticFunction.cardFactors_mul (by decide) (by decide)]
  simp only [omega3, omega23]

private theorem omega70 : ArithmeticFunction.cardFactors 70 = 3 := by
  rw [show (70:ℕ) = 2*35 by decide, ArithmeticFunction.cardFactors_mul (by decide) (by decide)]
  simp only [omega2, omega35]

private theorem omega71 : ArithmeticFunction.cardFactors 71 = 1 := by
  rw [ArithmeticFunction.cardFactors_apply_prime (by decide : Nat.Prime 71)]

private theorem omega72 : ArithmeticFunction.cardFactors 72 = 5 := by
  rw [show (72:ℕ) = 2*36 by decide, ArithmeticFunction.cardFactors_mul (by decide) (by decide)]
  simp only [omega2, omega36]

private theorem omega73 : ArithmeticFunction.cardFactors 73 = 1 := by
  rw [ArithmeticFunction.cardFactors_apply_prime (by decide : Nat.Prime 73)]

private theorem omega74 : ArithmeticFunction.cardFactors 74 = 2 := by
  rw [show (74:ℕ) = 2*37 by decide, ArithmeticFunction.cardFactors_mul (by decide) (by decide)]
  simp only [omega2, omega37]

private theorem omega75 : ArithmeticFunction.cardFactors 75 = 3 := by
  rw [show (75:ℕ) = 3*25 by decide, ArithmeticFunction.cardFactors_mul (by decide) (by decide)]
  simp only [omega3, omega25]

private theorem omega76 : ArithmeticFunction.cardFactors 76 = 3 := by
  rw [show (76:ℕ) = 2*38 by decide, ArithmeticFunction.cardFactors_mul (by decide) (by decide)]
  simp only [omega2, omega38]

private theorem omega77 : ArithmeticFunction.cardFactors 77 = 2 := by
  rw [show (77:ℕ) = 7*11 by decide, ArithmeticFunction.cardFactors_mul (by decide) (by decide)]
  simp only [omega7, omega11]

private theorem omega78 : ArithmeticFunction.cardFactors 78 = 3 := by
  rw [show (78:ℕ) = 2*39 by decide, ArithmeticFunction.cardFactors_mul (by decide) (by decide)]
  simp only [omega2, omega39]

private theorem omega79 : ArithmeticFunction.cardFactors 79 = 1 := by
  rw [ArithmeticFunction.cardFactors_apply_prime (by decide : Nat.Prime 79)]

private theorem omega80 : ArithmeticFunction.cardFactors 80 = 5 := by
  rw [show (80:ℕ) = 2*40 by decide, ArithmeticFunction.cardFactors_mul (by decide) (by decide)]
  simp only [omega2, omega40]

private theorem omega81 : ArithmeticFunction.cardFactors 81 = 4 := by
  rw [show (81:ℕ) = 3*27 by decide, ArithmeticFunction.cardFactors_mul (by decide) (by decide)]
  simp only [omega3, omega27]

private theorem omega82 : ArithmeticFunction.cardFactors 82 = 2 := by
  rw [show (82:ℕ) = 2*41 by decide, ArithmeticFunction.cardFactors_mul (by decide) (by decide)]
  simp only [omega2, omega41]

private theorem omega83 : ArithmeticFunction.cardFactors 83 = 1 := by
  rw [ArithmeticFunction.cardFactors_apply_prime (by decide : Nat.Prime 83)]

private theorem omega84 : ArithmeticFunction.cardFactors 84 = 4 := by
  rw [show (84:ℕ) = 2*42 by decide, ArithmeticFunction.cardFactors_mul (by decide) (by decide)]
  simp only [omega2, omega42]

private theorem omega85 : ArithmeticFunction.cardFactors 85 = 2 := by
  rw [show (85:ℕ) = 5*17 by decide, ArithmeticFunction.cardFactors_mul (by decide) (by decide)]
  simp only [omega5, omega17]

private theorem omega86 : ArithmeticFunction.cardFactors 86 = 2 := by
  rw [show (86:ℕ) = 2*43 by decide, ArithmeticFunction.cardFactors_mul (by decide) (by decide)]
  simp only [omega2, omega43]

private theorem omega87 : ArithmeticFunction.cardFactors 87 = 2 := by
  rw [show (87:ℕ) = 3*29 by decide, ArithmeticFunction.cardFactors_mul (by decide) (by decide)]
  simp only [omega3, omega29]

private theorem omega88 : ArithmeticFunction.cardFactors 88 = 4 := by
  rw [show (88:ℕ) = 2*44 by decide, ArithmeticFunction.cardFactors_mul (by decide) (by decide)]
  simp only [omega2, omega44]

private theorem omega89 : ArithmeticFunction.cardFactors 89 = 1 := by
  rw [ArithmeticFunction.cardFactors_apply_prime (by decide : Nat.Prime 89)]

private theorem omega90 : ArithmeticFunction.cardFactors 90 = 4 := by
  rw [show (90:ℕ) = 2*45 by decide, ArithmeticFunction.cardFactors_mul (by decide) (by decide)]
  simp only [omega2, omega45]

private theorem omega91 : ArithmeticFunction.cardFactors 91 = 2 := by
  rw [show (91:ℕ) = 7*13 by decide, ArithmeticFunction.cardFactors_mul (by decide) (by decide)]
  simp only [omega7, omega13]

private theorem omega92 : ArithmeticFunction.cardFactors 92 = 3 := by
  rw [show (92:ℕ) = 2*46 by decide, ArithmeticFunction.cardFactors_mul (by decide) (by decide)]
  simp only [omega2, omega46]

private theorem omega93 : ArithmeticFunction.cardFactors 93 = 2 := by
  rw [show (93:ℕ) = 3*31 by decide, ArithmeticFunction.cardFactors_mul (by decide) (by decide)]
  simp only [omega3, omega31]

private theorem omega94 : ArithmeticFunction.cardFactors 94 = 2 := by
  rw [show (94:ℕ) = 2*47 by decide, ArithmeticFunction.cardFactors_mul (by decide) (by decide)]
  simp only [omega2, omega47]

private theorem omega95 : ArithmeticFunction.cardFactors 95 = 2 := by
  rw [show (95:ℕ) = 5*19 by decide, ArithmeticFunction.cardFactors_mul (by decide) (by decide)]
  simp only [omega5, omega19]

private theorem omega96 : ArithmeticFunction.cardFactors 96 = 6 := by
  rw [show (96:ℕ) = 2*48 by decide, ArithmeticFunction.cardFactors_mul (by decide) (by decide)]
  simp only [omega2, omega48]

private theorem omega97 : ArithmeticFunction.cardFactors 97 = 1 := by
  rw [ArithmeticFunction.cardFactors_apply_prime (by decide : Nat.Prime 97)]

private theorem omega98 : ArithmeticFunction.cardFactors 98 = 3 := by
  rw [show (98:ℕ) = 2*49 by decide, ArithmeticFunction.cardFactors_mul (by decide) (by decide)]
  simp only [omega2, omega49]

private theorem omega99 : ArithmeticFunction.cardFactors 99 = 3 := by
  rw [show (99:ℕ) = 3*33 by decide, ArithmeticFunction.cardFactors_mul (by decide) (by decide)]
  simp only [omega3, omega33]

private theorem omega100 : ArithmeticFunction.cardFactors 100 = 4 := by
  rw [show (100:ℕ) = 2*50 by decide, ArithmeticFunction.cardFactors_mul (by decide) (by decide)]
  simp only [omega2, omega50]
private def partialSum (n : ℕ) : ℤ := ∑ k ∈ Finset.Icc 1 n, (-1 : ℤ) ^ ArithmeticFunction.cardFactors k

private theorem prefix_step (n : ℕ) : partialSum (n+1) = partialSum n + ((-1 : ℤ) ^ ArithmeticFunction.cardFactors (n+1)) := by
  unfold partialSum
  exact Finset.sum_Icc_succ_top (by omega) _

private theorem prefix0 : partialSum 0 = 0 := by simp [partialSum]

private theorem prefix1 : partialSum 1 = 1 := by
  rw [show partialSum 1 = _ from prefix_step 0, prefix0]
  norm_num only [show (0:ℕ)+1 = 1 from rfl, ArithmeticFunction.cardFactors_one] <;> norm_num

private theorem prefix2 : partialSum 2 = 0 := by
  rw [show partialSum 2 = _ from prefix_step 1, prefix1]
  norm_num only [show (1:ℕ)+1 = 2 from rfl, omega2] <;> norm_num

private theorem prefix3 : partialSum 3 = (-1) := by
  rw [show partialSum 3 = _ from prefix_step 2, prefix2]
  norm_num only [show (2:ℕ)+1 = 3 from rfl, omega3] <;> norm_num

private theorem prefix4 : partialSum 4 = 0 := by
  rw [show partialSum 4 = _ from prefix_step 3, prefix3]
  norm_num only [show (3:ℕ)+1 = 4 from rfl, omega4] <;> norm_num

private theorem prefix5 : partialSum 5 = (-1) := by
  rw [show partialSum 5 = _ from prefix_step 4, prefix4]
  norm_num only [show (4:ℕ)+1 = 5 from rfl, omega5] <;> norm_num

private theorem prefix6 : partialSum 6 = 0 := by
  rw [show partialSum 6 = _ from prefix_step 5, prefix5]
  norm_num only [show (5:ℕ)+1 = 6 from rfl, omega6] <;> norm_num

private theorem prefix7 : partialSum 7 = (-1) := by
  rw [show partialSum 7 = _ from prefix_step 6, prefix6]
  norm_num only [show (6:ℕ)+1 = 7 from rfl, omega7] <;> norm_num

private theorem prefix8 : partialSum 8 = (-2) := by
  rw [show partialSum 8 = _ from prefix_step 7, prefix7]
  norm_num only [show (7:ℕ)+1 = 8 from rfl, omega8] <;> norm_num

private theorem prefix9 : partialSum 9 = (-1) := by
  rw [show partialSum 9 = _ from prefix_step 8, prefix8]
  norm_num only [show (8:ℕ)+1 = 9 from rfl, omega9] <;> norm_num

private theorem prefix10 : partialSum 10 = 0 := by
  rw [show partialSum 10 = _ from prefix_step 9, prefix9]
  norm_num only [show (9:ℕ)+1 = 10 from rfl, omega10] <;> norm_num

private theorem prefix11 : partialSum 11 = (-1) := by
  rw [show partialSum 11 = _ from prefix_step 10, prefix10]
  norm_num only [show (10:ℕ)+1 = 11 from rfl, omega11] <;> norm_num

private theorem prefix12 : partialSum 12 = (-2) := by
  rw [show partialSum 12 = _ from prefix_step 11, prefix11]
  norm_num only [show (11:ℕ)+1 = 12 from rfl, omega12] <;> norm_num

private theorem prefix13 : partialSum 13 = (-3) := by
  rw [show partialSum 13 = _ from prefix_step 12, prefix12]
  norm_num only [show (12:ℕ)+1 = 13 from rfl, omega13] <;> norm_num

private theorem prefix14 : partialSum 14 = (-2) := by
  rw [show partialSum 14 = _ from prefix_step 13, prefix13]
  norm_num only [show (13:ℕ)+1 = 14 from rfl, omega14] <;> norm_num

private theorem prefix15 : partialSum 15 = (-1) := by
  rw [show partialSum 15 = _ from prefix_step 14, prefix14]
  norm_num only [show (14:ℕ)+1 = 15 from rfl, omega15] <;> norm_num

private theorem prefix16 : partialSum 16 = 0 := by
  rw [show partialSum 16 = _ from prefix_step 15, prefix15]
  norm_num only [show (15:ℕ)+1 = 16 from rfl, omega16] <;> norm_num

private theorem prefix17 : partialSum 17 = (-1) := by
  rw [show partialSum 17 = _ from prefix_step 16, prefix16]
  norm_num only [show (16:ℕ)+1 = 17 from rfl, omega17] <;> norm_num

private theorem prefix18 : partialSum 18 = (-2) := by
  rw [show partialSum 18 = _ from prefix_step 17, prefix17]
  norm_num only [show (17:ℕ)+1 = 18 from rfl, omega18] <;> norm_num

private theorem prefix19 : partialSum 19 = (-3) := by
  rw [show partialSum 19 = _ from prefix_step 18, prefix18]
  norm_num only [show (18:ℕ)+1 = 19 from rfl, omega19] <;> norm_num

private theorem prefix20 : partialSum 20 = (-4) := by
  rw [show partialSum 20 = _ from prefix_step 19, prefix19]
  norm_num only [show (19:ℕ)+1 = 20 from rfl, omega20] <;> norm_num

private theorem prefix21 : partialSum 21 = (-3) := by
  rw [show partialSum 21 = _ from prefix_step 20, prefix20]
  norm_num only [show (20:ℕ)+1 = 21 from rfl, omega21] <;> norm_num

private theorem prefix22 : partialSum 22 = (-2) := by
  rw [show partialSum 22 = _ from prefix_step 21, prefix21]
  norm_num only [show (21:ℕ)+1 = 22 from rfl, omega22] <;> norm_num

private theorem prefix23 : partialSum 23 = (-3) := by
  rw [show partialSum 23 = _ from prefix_step 22, prefix22]
  norm_num only [show (22:ℕ)+1 = 23 from rfl, omega23] <;> norm_num

private theorem prefix24 : partialSum 24 = (-2) := by
  rw [show partialSum 24 = _ from prefix_step 23, prefix23]
  norm_num only [show (23:ℕ)+1 = 24 from rfl, omega24] <;> norm_num

private theorem prefix25 : partialSum 25 = (-1) := by
  rw [show partialSum 25 = _ from prefix_step 24, prefix24]
  norm_num only [show (24:ℕ)+1 = 25 from rfl, omega25] <;> norm_num

private theorem prefix26 : partialSum 26 = 0 := by
  rw [show partialSum 26 = _ from prefix_step 25, prefix25]
  norm_num only [show (25:ℕ)+1 = 26 from rfl, omega26] <;> norm_num

private theorem prefix27 : partialSum 27 = (-1) := by
  rw [show partialSum 27 = _ from prefix_step 26, prefix26]
  norm_num only [show (26:ℕ)+1 = 27 from rfl, omega27] <;> norm_num

private theorem prefix28 : partialSum 28 = (-2) := by
  rw [show partialSum 28 = _ from prefix_step 27, prefix27]
  norm_num only [show (27:ℕ)+1 = 28 from rfl, omega28] <;> norm_num

private theorem prefix29 : partialSum 29 = (-3) := by
  rw [show partialSum 29 = _ from prefix_step 28, prefix28]
  norm_num only [show (28:ℕ)+1 = 29 from rfl, omega29] <;> norm_num

private theorem prefix30 : partialSum 30 = (-4) := by
  rw [show partialSum 30 = _ from prefix_step 29, prefix29]
  norm_num only [show (29:ℕ)+1 = 30 from rfl, omega30] <;> norm_num

private theorem prefix31 : partialSum 31 = (-5) := by
  rw [show partialSum 31 = _ from prefix_step 30, prefix30]
  norm_num only [show (30:ℕ)+1 = 31 from rfl, omega31] <;> norm_num

private theorem prefix32 : partialSum 32 = (-6) := by
  rw [show partialSum 32 = _ from prefix_step 31, prefix31]
  norm_num only [show (31:ℕ)+1 = 32 from rfl, omega32] <;> norm_num

private theorem prefix33 : partialSum 33 = (-5) := by
  rw [show partialSum 33 = _ from prefix_step 32, prefix32]
  norm_num only [show (32:ℕ)+1 = 33 from rfl, omega33] <;> norm_num

private theorem prefix34 : partialSum 34 = (-4) := by
  rw [show partialSum 34 = _ from prefix_step 33, prefix33]
  norm_num only [show (33:ℕ)+1 = 34 from rfl, omega34] <;> norm_num

private theorem prefix35 : partialSum 35 = (-3) := by
  rw [show partialSum 35 = _ from prefix_step 34, prefix34]
  norm_num only [show (34:ℕ)+1 = 35 from rfl, omega35] <;> norm_num

private theorem prefix36 : partialSum 36 = (-2) := by
  rw [show partialSum 36 = _ from prefix_step 35, prefix35]
  norm_num only [show (35:ℕ)+1 = 36 from rfl, omega36] <;> norm_num

private theorem prefix37 : partialSum 37 = (-3) := by
  rw [show partialSum 37 = _ from prefix_step 36, prefix36]
  norm_num only [show (36:ℕ)+1 = 37 from rfl, omega37] <;> norm_num

private theorem prefix38 : partialSum 38 = (-2) := by
  rw [show partialSum 38 = _ from prefix_step 37, prefix37]
  norm_num only [show (37:ℕ)+1 = 38 from rfl, omega38] <;> norm_num

private theorem prefix39 : partialSum 39 = (-1) := by
  rw [show partialSum 39 = _ from prefix_step 38, prefix38]
  norm_num only [show (38:ℕ)+1 = 39 from rfl, omega39] <;> norm_num

private theorem prefix40 : partialSum 40 = 0 := by
  rw [show partialSum 40 = _ from prefix_step 39, prefix39]
  norm_num only [show (39:ℕ)+1 = 40 from rfl, omega40] <;> norm_num

private theorem prefix41 : partialSum 41 = (-1) := by
  rw [show partialSum 41 = _ from prefix_step 40, prefix40]
  norm_num only [show (40:ℕ)+1 = 41 from rfl, omega41] <;> norm_num

private theorem prefix42 : partialSum 42 = (-2) := by
  rw [show partialSum 42 = _ from prefix_step 41, prefix41]
  norm_num only [show (41:ℕ)+1 = 42 from rfl, omega42] <;> norm_num

private theorem prefix43 : partialSum 43 = (-3) := by
  rw [show partialSum 43 = _ from prefix_step 42, prefix42]
  norm_num only [show (42:ℕ)+1 = 43 from rfl, omega43] <;> norm_num

private theorem prefix44 : partialSum 44 = (-4) := by
  rw [show partialSum 44 = _ from prefix_step 43, prefix43]
  norm_num only [show (43:ℕ)+1 = 44 from rfl, omega44] <;> norm_num

private theorem prefix45 : partialSum 45 = (-5) := by
  rw [show partialSum 45 = _ from prefix_step 44, prefix44]
  norm_num only [show (44:ℕ)+1 = 45 from rfl, omega45] <;> norm_num

private theorem prefix46 : partialSum 46 = (-4) := by
  rw [show partialSum 46 = _ from prefix_step 45, prefix45]
  norm_num only [show (45:ℕ)+1 = 46 from rfl, omega46] <;> norm_num

private theorem prefix47 : partialSum 47 = (-5) := by
  rw [show partialSum 47 = _ from prefix_step 46, prefix46]
  norm_num only [show (46:ℕ)+1 = 47 from rfl, omega47] <;> norm_num

private theorem prefix48 : partialSum 48 = (-6) := by
  rw [show partialSum 48 = _ from prefix_step 47, prefix47]
  norm_num only [show (47:ℕ)+1 = 48 from rfl, omega48] <;> norm_num

private theorem prefix49 : partialSum 49 = (-5) := by
  rw [show partialSum 49 = _ from prefix_step 48, prefix48]
  norm_num only [show (48:ℕ)+1 = 49 from rfl, omega49] <;> norm_num

private theorem prefix50 : partialSum 50 = (-6) := by
  rw [show partialSum 50 = _ from prefix_step 49, prefix49]
  norm_num only [show (49:ℕ)+1 = 50 from rfl, omega50] <;> norm_num

private theorem prefix51 : partialSum 51 = (-5) := by
  rw [show partialSum 51 = _ from prefix_step 50, prefix50]
  norm_num only [show (50:ℕ)+1 = 51 from rfl, omega51] <;> norm_num

private theorem prefix52 : partialSum 52 = (-6) := by
  rw [show partialSum 52 = _ from prefix_step 51, prefix51]
  norm_num only [show (51:ℕ)+1 = 52 from rfl, omega52] <;> norm_num

private theorem prefix53 : partialSum 53 = (-7) := by
  rw [show partialSum 53 = _ from prefix_step 52, prefix52]
  norm_num only [show (52:ℕ)+1 = 53 from rfl, omega53] <;> norm_num

private theorem prefix54 : partialSum 54 = (-6) := by
  rw [show partialSum 54 = _ from prefix_step 53, prefix53]
  norm_num only [show (53:ℕ)+1 = 54 from rfl, omega54] <;> norm_num

private theorem prefix55 : partialSum 55 = (-5) := by
  rw [show partialSum 55 = _ from prefix_step 54, prefix54]
  norm_num only [show (54:ℕ)+1 = 55 from rfl, omega55] <;> norm_num

private theorem prefix56 : partialSum 56 = (-4) := by
  rw [show partialSum 56 = _ from prefix_step 55, prefix55]
  norm_num only [show (55:ℕ)+1 = 56 from rfl, omega56] <;> norm_num

private theorem prefix57 : partialSum 57 = (-3) := by
  rw [show partialSum 57 = _ from prefix_step 56, prefix56]
  norm_num only [show (56:ℕ)+1 = 57 from rfl, omega57] <;> norm_num

private theorem prefix58 : partialSum 58 = (-2) := by
  rw [show partialSum 58 = _ from prefix_step 57, prefix57]
  norm_num only [show (57:ℕ)+1 = 58 from rfl, omega58] <;> norm_num

private theorem prefix59 : partialSum 59 = (-3) := by
  rw [show partialSum 59 = _ from prefix_step 58, prefix58]
  norm_num only [show (58:ℕ)+1 = 59 from rfl, omega59] <;> norm_num

private theorem prefix60 : partialSum 60 = (-2) := by
  rw [show partialSum 60 = _ from prefix_step 59, prefix59]
  norm_num only [show (59:ℕ)+1 = 60 from rfl, omega60] <;> norm_num

private theorem prefix61 : partialSum 61 = (-3) := by
  rw [show partialSum 61 = _ from prefix_step 60, prefix60]
  norm_num only [show (60:ℕ)+1 = 61 from rfl, omega61] <;> norm_num

private theorem prefix62 : partialSum 62 = (-2) := by
  rw [show partialSum 62 = _ from prefix_step 61, prefix61]
  norm_num only [show (61:ℕ)+1 = 62 from rfl, omega62] <;> norm_num

private theorem prefix63 : partialSum 63 = (-3) := by
  rw [show partialSum 63 = _ from prefix_step 62, prefix62]
  norm_num only [show (62:ℕ)+1 = 63 from rfl, omega63] <;> norm_num

private theorem prefix64 : partialSum 64 = (-2) := by
  rw [show partialSum 64 = _ from prefix_step 63, prefix63]
  norm_num only [show (63:ℕ)+1 = 64 from rfl, omega64] <;> norm_num

private theorem prefix65 : partialSum 65 = (-1) := by
  rw [show partialSum 65 = _ from prefix_step 64, prefix64]
  norm_num only [show (64:ℕ)+1 = 65 from rfl, omega65] <;> norm_num

private theorem prefix66 : partialSum 66 = (-2) := by
  rw [show partialSum 66 = _ from prefix_step 65, prefix65]
  norm_num only [show (65:ℕ)+1 = 66 from rfl, omega66] <;> norm_num

private theorem prefix67 : partialSum 67 = (-3) := by
  rw [show partialSum 67 = _ from prefix_step 66, prefix66]
  norm_num only [show (66:ℕ)+1 = 67 from rfl, omega67] <;> norm_num

private theorem prefix68 : partialSum 68 = (-4) := by
  rw [show partialSum 68 = _ from prefix_step 67, prefix67]
  norm_num only [show (67:ℕ)+1 = 68 from rfl, omega68] <;> norm_num

private theorem prefix69 : partialSum 69 = (-3) := by
  rw [show partialSum 69 = _ from prefix_step 68, prefix68]
  norm_num only [show (68:ℕ)+1 = 69 from rfl, omega69] <;> norm_num

private theorem prefix70 : partialSum 70 = (-4) := by
  rw [show partialSum 70 = _ from prefix_step 69, prefix69]
  norm_num only [show (69:ℕ)+1 = 70 from rfl, omega70] <;> norm_num

private theorem prefix71 : partialSum 71 = (-5) := by
  rw [show partialSum 71 = _ from prefix_step 70, prefix70]
  norm_num only [show (70:ℕ)+1 = 71 from rfl, omega71] <;> norm_num

private theorem prefix72 : partialSum 72 = (-6) := by
  rw [show partialSum 72 = _ from prefix_step 71, prefix71]
  norm_num only [show (71:ℕ)+1 = 72 from rfl, omega72] <;> norm_num

private theorem prefix73 : partialSum 73 = (-7) := by
  rw [show partialSum 73 = _ from prefix_step 72, prefix72]
  norm_num only [show (72:ℕ)+1 = 73 from rfl, omega73] <;> norm_num

private theorem prefix74 : partialSum 74 = (-6) := by
  rw [show partialSum 74 = _ from prefix_step 73, prefix73]
  norm_num only [show (73:ℕ)+1 = 74 from rfl, omega74] <;> norm_num

private theorem prefix75 : partialSum 75 = (-7) := by
  rw [show partialSum 75 = _ from prefix_step 74, prefix74]
  norm_num only [show (74:ℕ)+1 = 75 from rfl, omega75] <;> norm_num

private theorem prefix76 : partialSum 76 = (-8) := by
  rw [show partialSum 76 = _ from prefix_step 75, prefix75]
  norm_num only [show (75:ℕ)+1 = 76 from rfl, omega76] <;> norm_num

private theorem prefix77 : partialSum 77 = (-7) := by
  rw [show partialSum 77 = _ from prefix_step 76, prefix76]
  norm_num only [show (76:ℕ)+1 = 77 from rfl, omega77] <;> norm_num

private theorem prefix78 : partialSum 78 = (-8) := by
  rw [show partialSum 78 = _ from prefix_step 77, prefix77]
  norm_num only [show (77:ℕ)+1 = 78 from rfl, omega78] <;> norm_num

private theorem prefix79 : partialSum 79 = (-9) := by
  rw [show partialSum 79 = _ from prefix_step 78, prefix78]
  norm_num only [show (78:ℕ)+1 = 79 from rfl, omega79] <;> norm_num

private theorem prefix80 : partialSum 80 = (-10) := by
  rw [show partialSum 80 = _ from prefix_step 79, prefix79]
  norm_num only [show (79:ℕ)+1 = 80 from rfl, omega80] <;> norm_num

private theorem prefix81 : partialSum 81 = (-9) := by
  rw [show partialSum 81 = _ from prefix_step 80, prefix80]
  norm_num only [show (80:ℕ)+1 = 81 from rfl, omega81] <;> norm_num

private theorem prefix82 : partialSum 82 = (-8) := by
  rw [show partialSum 82 = _ from prefix_step 81, prefix81]
  norm_num only [show (81:ℕ)+1 = 82 from rfl, omega82] <;> norm_num

private theorem prefix83 : partialSum 83 = (-9) := by
  rw [show partialSum 83 = _ from prefix_step 82, prefix82]
  norm_num only [show (82:ℕ)+1 = 83 from rfl, omega83] <;> norm_num

private theorem prefix84 : partialSum 84 = (-8) := by
  rw [show partialSum 84 = _ from prefix_step 83, prefix83]
  norm_num only [show (83:ℕ)+1 = 84 from rfl, omega84] <;> norm_num

private theorem prefix85 : partialSum 85 = (-7) := by
  rw [show partialSum 85 = _ from prefix_step 84, prefix84]
  norm_num only [show (84:ℕ)+1 = 85 from rfl, omega85] <;> norm_num

private theorem prefix86 : partialSum 86 = (-6) := by
  rw [show partialSum 86 = _ from prefix_step 85, prefix85]
  norm_num only [show (85:ℕ)+1 = 86 from rfl, omega86] <;> norm_num

private theorem prefix87 : partialSum 87 = (-5) := by
  rw [show partialSum 87 = _ from prefix_step 86, prefix86]
  norm_num only [show (86:ℕ)+1 = 87 from rfl, omega87] <;> norm_num

private theorem prefix88 : partialSum 88 = (-4) := by
  rw [show partialSum 88 = _ from prefix_step 87, prefix87]
  norm_num only [show (87:ℕ)+1 = 88 from rfl, omega88] <;> norm_num

private theorem prefix89 : partialSum 89 = (-5) := by
  rw [show partialSum 89 = _ from prefix_step 88, prefix88]
  norm_num only [show (88:ℕ)+1 = 89 from rfl, omega89] <;> norm_num

private theorem prefix90 : partialSum 90 = (-4) := by
  rw [show partialSum 90 = _ from prefix_step 89, prefix89]
  norm_num only [show (89:ℕ)+1 = 90 from rfl, omega90] <;> norm_num

private theorem prefix91 : partialSum 91 = (-3) := by
  rw [show partialSum 91 = _ from prefix_step 90, prefix90]
  norm_num only [show (90:ℕ)+1 = 91 from rfl, omega91] <;> norm_num

private theorem prefix92 : partialSum 92 = (-4) := by
  rw [show partialSum 92 = _ from prefix_step 91, prefix91]
  norm_num only [show (91:ℕ)+1 = 92 from rfl, omega92] <;> norm_num

private theorem prefix93 : partialSum 93 = (-3) := by
  rw [show partialSum 93 = _ from prefix_step 92, prefix92]
  norm_num only [show (92:ℕ)+1 = 93 from rfl, omega93] <;> norm_num

private theorem prefix94 : partialSum 94 = (-2) := by
  rw [show partialSum 94 = _ from prefix_step 93, prefix93]
  norm_num only [show (93:ℕ)+1 = 94 from rfl, omega94] <;> norm_num

private theorem prefix95 : partialSum 95 = (-1) := by
  rw [show partialSum 95 = _ from prefix_step 94, prefix94]
  norm_num only [show (94:ℕ)+1 = 95 from rfl, omega95] <;> norm_num

private theorem prefix96 : partialSum 96 = 0 := by
  rw [show partialSum 96 = _ from prefix_step 95, prefix95]
  norm_num only [show (95:ℕ)+1 = 96 from rfl, omega96] <;> norm_num

private theorem prefix97 : partialSum 97 = (-1) := by
  rw [show partialSum 97 = _ from prefix_step 96, prefix96]
  norm_num only [show (96:ℕ)+1 = 97 from rfl, omega97] <;> norm_num

private theorem prefix98 : partialSum 98 = (-2) := by
  rw [show partialSum 98 = _ from prefix_step 97, prefix97]
  norm_num only [show (97:ℕ)+1 = 98 from rfl, omega98] <;> norm_num

private theorem prefix99 : partialSum 99 = (-3) := by
  rw [show partialSum 99 = _ from prefix_step 98, prefix98]
  norm_num only [show (98:ℕ)+1 = 99 from rfl, omega99] <;> norm_num

private theorem prefix100 : partialSum 100 = (-2) := by
  rw [show partialSum 100 = _ from prefix_step 99, prefix99]
  norm_num only [show (99:ℕ)+1 = 100 from rfl, omega100] <;> norm_num

set_option maxHeartbeats 1800000 in
theorem target_bound : target_pred (0) := by
  intro n hn hmax
  suffices hh : (partialSum n : ℝ) ≤ 0 by
    simpa only [partialSum, Int.cast_sum, Int.cast_pow, Int.cast_neg, Int.cast_one,
      ArithmeticFunction.cardFactors_apply] using hh
  interval_cases n <;> norm_num [prefix2, prefix3, prefix4, prefix5, prefix6, prefix7, prefix8, prefix9, prefix10, prefix11, prefix12, prefix13, prefix14, prefix15, prefix16, prefix17, prefix18, prefix19, prefix20, prefix21, prefix22, prefix23, prefix24, prefix25, prefix26, prefix27, prefix28, prefix29, prefix30, prefix31, prefix32, prefix33, prefix34, prefix35, prefix36, prefix37, prefix38, prefix39, prefix40, prefix41, prefix42, prefix43, prefix44, prefix45, prefix46, prefix47, prefix48, prefix49, prefix50, prefix51, prefix52, prefix53, prefix54, prefix55, prefix56, prefix57, prefix58, prefix59, prefix60, prefix61, prefix62, prefix63, prefix64, prefix65, prefix66, prefix67, prefix68, prefix69, prefix70, prefix71, prefix72, prefix73, prefix74, prefix75, prefix76, prefix77, prefix78, prefix79, prefix80, prefix81, prefix82, prefix83, prefix84, prefix85, prefix86, prefix87, prefix88, prefix89, prefix90, prefix91, prefix92, prefix93, prefix94, prefix95, prefix96, prefix97, prefix98, prefix99, prefix100]

end SharpBounds

#print axioms SharpBounds.target_bound
