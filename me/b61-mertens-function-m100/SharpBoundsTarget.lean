import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Analysis.Real.Sqrt

namespace SharpBounds

/-- Mertens function bound on `[1, 100]`: `|∑_{k=1}^n μ(k)| ≤ C * √n` (`C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ n : ℕ, 1 ≤ n → n ≤ 100 →
    |(∑ k ∈ Finset.Icc 1 n, (ArithmeticFunction.moebius k : ℝ))| ≤ C * Real.sqrt (n : ℝ)

end SharpBounds

namespace SharpBounds
private theorem mu2 : ArithmeticFunction.moebius 2 = (-1) := by
  exact ArithmeticFunction.moebius_apply_prime (by decide : Nat.Prime 2)

private theorem mu3 : ArithmeticFunction.moebius 3 = (-1) := by
  exact ArithmeticFunction.moebius_apply_prime (by decide : Nat.Prime 3)

private theorem mu4 : ArithmeticFunction.moebius 4 = 0 := by
  rw [show (4:ℕ) = 2^2 by decide,
    ArithmeticFunction.moebius_apply_prime_pow (by decide : Nat.Prime 2) (by decide)] <;> norm_num

private theorem mu5 : ArithmeticFunction.moebius 5 = (-1) := by
  exact ArithmeticFunction.moebius_apply_prime (by decide : Nat.Prime 5)

private theorem mu6 : ArithmeticFunction.moebius 6 = 1 := by
  rw [show (6:ℕ) = 2*3 by decide,
    ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime (by decide), mu2, mu3] <;> norm_num

private theorem mu7 : ArithmeticFunction.moebius 7 = (-1) := by
  exact ArithmeticFunction.moebius_apply_prime (by decide : Nat.Prime 7)

private theorem mu8 : ArithmeticFunction.moebius 8 = 0 := by
  rw [show (8:ℕ) = 2^3 by decide,
    ArithmeticFunction.moebius_apply_prime_pow (by decide : Nat.Prime 2) (by decide)] <;> norm_num

private theorem mu9 : ArithmeticFunction.moebius 9 = 0 := by
  rw [show (9:ℕ) = 3^2 by decide,
    ArithmeticFunction.moebius_apply_prime_pow (by decide : Nat.Prime 3) (by decide)] <;> norm_num

private theorem mu10 : ArithmeticFunction.moebius 10 = 1 := by
  rw [show (10:ℕ) = 2*5 by decide,
    ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime (by decide), mu2, mu5] <;> norm_num

private theorem mu11 : ArithmeticFunction.moebius 11 = (-1) := by
  exact ArithmeticFunction.moebius_apply_prime (by decide : Nat.Prime 11)

private theorem mu12 : ArithmeticFunction.moebius 12 = 0 := by
  rw [show (12:ℕ) = 4*3 by decide,
    ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime (by decide), mu4, mu3] <;> norm_num

private theorem mu13 : ArithmeticFunction.moebius 13 = (-1) := by
  exact ArithmeticFunction.moebius_apply_prime (by decide : Nat.Prime 13)

private theorem mu14 : ArithmeticFunction.moebius 14 = 1 := by
  rw [show (14:ℕ) = 2*7 by decide,
    ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime (by decide), mu2, mu7] <;> norm_num

private theorem mu15 : ArithmeticFunction.moebius 15 = 1 := by
  rw [show (15:ℕ) = 3*5 by decide,
    ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime (by decide), mu3, mu5] <;> norm_num

private theorem mu16 : ArithmeticFunction.moebius 16 = 0 := by
  rw [show (16:ℕ) = 2^4 by decide,
    ArithmeticFunction.moebius_apply_prime_pow (by decide : Nat.Prime 2) (by decide)] <;> norm_num

private theorem mu17 : ArithmeticFunction.moebius 17 = (-1) := by
  exact ArithmeticFunction.moebius_apply_prime (by decide : Nat.Prime 17)

private theorem mu18 : ArithmeticFunction.moebius 18 = 0 := by
  rw [show (18:ℕ) = 2*9 by decide,
    ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime (by decide), mu2, mu9] <;> norm_num

private theorem mu19 : ArithmeticFunction.moebius 19 = (-1) := by
  exact ArithmeticFunction.moebius_apply_prime (by decide : Nat.Prime 19)

private theorem mu20 : ArithmeticFunction.moebius 20 = 0 := by
  rw [show (20:ℕ) = 4*5 by decide,
    ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime (by decide), mu4, mu5] <;> norm_num

private theorem mu21 : ArithmeticFunction.moebius 21 = 1 := by
  rw [show (21:ℕ) = 3*7 by decide,
    ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime (by decide), mu3, mu7] <;> norm_num

private theorem mu22 : ArithmeticFunction.moebius 22 = 1 := by
  rw [show (22:ℕ) = 2*11 by decide,
    ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime (by decide), mu2, mu11] <;> norm_num

private theorem mu23 : ArithmeticFunction.moebius 23 = (-1) := by
  exact ArithmeticFunction.moebius_apply_prime (by decide : Nat.Prime 23)

private theorem mu24 : ArithmeticFunction.moebius 24 = 0 := by
  rw [show (24:ℕ) = 8*3 by decide,
    ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime (by decide), mu8, mu3] <;> norm_num

private theorem mu25 : ArithmeticFunction.moebius 25 = 0 := by
  rw [show (25:ℕ) = 5^2 by decide,
    ArithmeticFunction.moebius_apply_prime_pow (by decide : Nat.Prime 5) (by decide)] <;> norm_num

private theorem mu26 : ArithmeticFunction.moebius 26 = 1 := by
  rw [show (26:ℕ) = 2*13 by decide,
    ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime (by decide), mu2, mu13] <;> norm_num

private theorem mu27 : ArithmeticFunction.moebius 27 = 0 := by
  rw [show (27:ℕ) = 3^3 by decide,
    ArithmeticFunction.moebius_apply_prime_pow (by decide : Nat.Prime 3) (by decide)] <;> norm_num

private theorem mu28 : ArithmeticFunction.moebius 28 = 0 := by
  rw [show (28:ℕ) = 4*7 by decide,
    ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime (by decide), mu4, mu7] <;> norm_num

private theorem mu29 : ArithmeticFunction.moebius 29 = (-1) := by
  exact ArithmeticFunction.moebius_apply_prime (by decide : Nat.Prime 29)

private theorem mu30 : ArithmeticFunction.moebius 30 = (-1) := by
  rw [show (30:ℕ) = 2*15 by decide,
    ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime (by decide), mu2, mu15] <;> norm_num

private theorem mu31 : ArithmeticFunction.moebius 31 = (-1) := by
  exact ArithmeticFunction.moebius_apply_prime (by decide : Nat.Prime 31)

private theorem mu32 : ArithmeticFunction.moebius 32 = 0 := by
  rw [show (32:ℕ) = 2^5 by decide,
    ArithmeticFunction.moebius_apply_prime_pow (by decide : Nat.Prime 2) (by decide)] <;> norm_num

private theorem mu33 : ArithmeticFunction.moebius 33 = 1 := by
  rw [show (33:ℕ) = 3*11 by decide,
    ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime (by decide), mu3, mu11] <;> norm_num

private theorem mu34 : ArithmeticFunction.moebius 34 = 1 := by
  rw [show (34:ℕ) = 2*17 by decide,
    ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime (by decide), mu2, mu17] <;> norm_num

private theorem mu35 : ArithmeticFunction.moebius 35 = 1 := by
  rw [show (35:ℕ) = 5*7 by decide,
    ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime (by decide), mu5, mu7] <;> norm_num

private theorem mu36 : ArithmeticFunction.moebius 36 = 0 := by
  rw [show (36:ℕ) = 4*9 by decide,
    ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime (by decide), mu4, mu9] <;> norm_num

private theorem mu37 : ArithmeticFunction.moebius 37 = (-1) := by
  exact ArithmeticFunction.moebius_apply_prime (by decide : Nat.Prime 37)

private theorem mu38 : ArithmeticFunction.moebius 38 = 1 := by
  rw [show (38:ℕ) = 2*19 by decide,
    ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime (by decide), mu2, mu19] <;> norm_num

private theorem mu39 : ArithmeticFunction.moebius 39 = 1 := by
  rw [show (39:ℕ) = 3*13 by decide,
    ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime (by decide), mu3, mu13] <;> norm_num

private theorem mu40 : ArithmeticFunction.moebius 40 = 0 := by
  rw [show (40:ℕ) = 8*5 by decide,
    ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime (by decide), mu8, mu5] <;> norm_num

private theorem mu41 : ArithmeticFunction.moebius 41 = (-1) := by
  exact ArithmeticFunction.moebius_apply_prime (by decide : Nat.Prime 41)

private theorem mu42 : ArithmeticFunction.moebius 42 = (-1) := by
  rw [show (42:ℕ) = 2*21 by decide,
    ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime (by decide), mu2, mu21] <;> norm_num

private theorem mu43 : ArithmeticFunction.moebius 43 = (-1) := by
  exact ArithmeticFunction.moebius_apply_prime (by decide : Nat.Prime 43)

private theorem mu44 : ArithmeticFunction.moebius 44 = 0 := by
  rw [show (44:ℕ) = 4*11 by decide,
    ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime (by decide), mu4, mu11] <;> norm_num

private theorem mu45 : ArithmeticFunction.moebius 45 = 0 := by
  rw [show (45:ℕ) = 9*5 by decide,
    ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime (by decide), mu9, mu5] <;> norm_num

private theorem mu46 : ArithmeticFunction.moebius 46 = 1 := by
  rw [show (46:ℕ) = 2*23 by decide,
    ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime (by decide), mu2, mu23] <;> norm_num

private theorem mu47 : ArithmeticFunction.moebius 47 = (-1) := by
  exact ArithmeticFunction.moebius_apply_prime (by decide : Nat.Prime 47)

private theorem mu48 : ArithmeticFunction.moebius 48 = 0 := by
  rw [show (48:ℕ) = 16*3 by decide,
    ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime (by decide), mu16, mu3] <;> norm_num

private theorem mu49 : ArithmeticFunction.moebius 49 = 0 := by
  rw [show (49:ℕ) = 7^2 by decide,
    ArithmeticFunction.moebius_apply_prime_pow (by decide : Nat.Prime 7) (by decide)] <;> norm_num

private theorem mu50 : ArithmeticFunction.moebius 50 = 0 := by
  rw [show (50:ℕ) = 2*25 by decide,
    ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime (by decide), mu2, mu25] <;> norm_num

private theorem mu51 : ArithmeticFunction.moebius 51 = 1 := by
  rw [show (51:ℕ) = 3*17 by decide,
    ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime (by decide), mu3, mu17] <;> norm_num

private theorem mu52 : ArithmeticFunction.moebius 52 = 0 := by
  rw [show (52:ℕ) = 4*13 by decide,
    ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime (by decide), mu4, mu13] <;> norm_num

private theorem mu53 : ArithmeticFunction.moebius 53 = (-1) := by
  exact ArithmeticFunction.moebius_apply_prime (by decide : Nat.Prime 53)

private theorem mu54 : ArithmeticFunction.moebius 54 = 0 := by
  rw [show (54:ℕ) = 2*27 by decide,
    ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime (by decide), mu2, mu27] <;> norm_num

private theorem mu55 : ArithmeticFunction.moebius 55 = 1 := by
  rw [show (55:ℕ) = 5*11 by decide,
    ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime (by decide), mu5, mu11] <;> norm_num

private theorem mu56 : ArithmeticFunction.moebius 56 = 0 := by
  rw [show (56:ℕ) = 8*7 by decide,
    ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime (by decide), mu8, mu7] <;> norm_num

private theorem mu57 : ArithmeticFunction.moebius 57 = 1 := by
  rw [show (57:ℕ) = 3*19 by decide,
    ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime (by decide), mu3, mu19] <;> norm_num

private theorem mu58 : ArithmeticFunction.moebius 58 = 1 := by
  rw [show (58:ℕ) = 2*29 by decide,
    ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime (by decide), mu2, mu29] <;> norm_num

private theorem mu59 : ArithmeticFunction.moebius 59 = (-1) := by
  exact ArithmeticFunction.moebius_apply_prime (by decide : Nat.Prime 59)

private theorem mu60 : ArithmeticFunction.moebius 60 = 0 := by
  rw [show (60:ℕ) = 4*15 by decide,
    ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime (by decide), mu4, mu15] <;> norm_num

private theorem mu61 : ArithmeticFunction.moebius 61 = (-1) := by
  exact ArithmeticFunction.moebius_apply_prime (by decide : Nat.Prime 61)

private theorem mu62 : ArithmeticFunction.moebius 62 = 1 := by
  rw [show (62:ℕ) = 2*31 by decide,
    ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime (by decide), mu2, mu31] <;> norm_num

private theorem mu63 : ArithmeticFunction.moebius 63 = 0 := by
  rw [show (63:ℕ) = 9*7 by decide,
    ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime (by decide), mu9, mu7] <;> norm_num

private theorem mu64 : ArithmeticFunction.moebius 64 = 0 := by
  rw [show (64:ℕ) = 2^6 by decide,
    ArithmeticFunction.moebius_apply_prime_pow (by decide : Nat.Prime 2) (by decide)] <;> norm_num

private theorem mu65 : ArithmeticFunction.moebius 65 = 1 := by
  rw [show (65:ℕ) = 5*13 by decide,
    ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime (by decide), mu5, mu13] <;> norm_num

private theorem mu66 : ArithmeticFunction.moebius 66 = (-1) := by
  rw [show (66:ℕ) = 2*33 by decide,
    ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime (by decide), mu2, mu33] <;> norm_num

private theorem mu67 : ArithmeticFunction.moebius 67 = (-1) := by
  exact ArithmeticFunction.moebius_apply_prime (by decide : Nat.Prime 67)

private theorem mu68 : ArithmeticFunction.moebius 68 = 0 := by
  rw [show (68:ℕ) = 4*17 by decide,
    ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime (by decide), mu4, mu17] <;> norm_num

private theorem mu69 : ArithmeticFunction.moebius 69 = 1 := by
  rw [show (69:ℕ) = 3*23 by decide,
    ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime (by decide), mu3, mu23] <;> norm_num

private theorem mu70 : ArithmeticFunction.moebius 70 = (-1) := by
  rw [show (70:ℕ) = 2*35 by decide,
    ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime (by decide), mu2, mu35] <;> norm_num

private theorem mu71 : ArithmeticFunction.moebius 71 = (-1) := by
  exact ArithmeticFunction.moebius_apply_prime (by decide : Nat.Prime 71)

private theorem mu72 : ArithmeticFunction.moebius 72 = 0 := by
  rw [show (72:ℕ) = 8*9 by decide,
    ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime (by decide), mu8, mu9] <;> norm_num

private theorem mu73 : ArithmeticFunction.moebius 73 = (-1) := by
  exact ArithmeticFunction.moebius_apply_prime (by decide : Nat.Prime 73)

private theorem mu74 : ArithmeticFunction.moebius 74 = 1 := by
  rw [show (74:ℕ) = 2*37 by decide,
    ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime (by decide), mu2, mu37] <;> norm_num

private theorem mu75 : ArithmeticFunction.moebius 75 = 0 := by
  rw [show (75:ℕ) = 3*25 by decide,
    ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime (by decide), mu3, mu25] <;> norm_num

private theorem mu76 : ArithmeticFunction.moebius 76 = 0 := by
  rw [show (76:ℕ) = 4*19 by decide,
    ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime (by decide), mu4, mu19] <;> norm_num

private theorem mu77 : ArithmeticFunction.moebius 77 = 1 := by
  rw [show (77:ℕ) = 7*11 by decide,
    ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime (by decide), mu7, mu11] <;> norm_num

private theorem mu78 : ArithmeticFunction.moebius 78 = (-1) := by
  rw [show (78:ℕ) = 2*39 by decide,
    ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime (by decide), mu2, mu39] <;> norm_num

private theorem mu79 : ArithmeticFunction.moebius 79 = (-1) := by
  exact ArithmeticFunction.moebius_apply_prime (by decide : Nat.Prime 79)

private theorem mu80 : ArithmeticFunction.moebius 80 = 0 := by
  rw [show (80:ℕ) = 16*5 by decide,
    ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime (by decide), mu16, mu5] <;> norm_num

private theorem mu81 : ArithmeticFunction.moebius 81 = 0 := by
  rw [show (81:ℕ) = 3^4 by decide,
    ArithmeticFunction.moebius_apply_prime_pow (by decide : Nat.Prime 3) (by decide)] <;> norm_num

private theorem mu82 : ArithmeticFunction.moebius 82 = 1 := by
  rw [show (82:ℕ) = 2*41 by decide,
    ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime (by decide), mu2, mu41] <;> norm_num

private theorem mu83 : ArithmeticFunction.moebius 83 = (-1) := by
  exact ArithmeticFunction.moebius_apply_prime (by decide : Nat.Prime 83)

private theorem mu84 : ArithmeticFunction.moebius 84 = 0 := by
  rw [show (84:ℕ) = 4*21 by decide,
    ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime (by decide), mu4, mu21] <;> norm_num

private theorem mu85 : ArithmeticFunction.moebius 85 = 1 := by
  rw [show (85:ℕ) = 5*17 by decide,
    ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime (by decide), mu5, mu17] <;> norm_num

private theorem mu86 : ArithmeticFunction.moebius 86 = 1 := by
  rw [show (86:ℕ) = 2*43 by decide,
    ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime (by decide), mu2, mu43] <;> norm_num

private theorem mu87 : ArithmeticFunction.moebius 87 = 1 := by
  rw [show (87:ℕ) = 3*29 by decide,
    ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime (by decide), mu3, mu29] <;> norm_num

private theorem mu88 : ArithmeticFunction.moebius 88 = 0 := by
  rw [show (88:ℕ) = 8*11 by decide,
    ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime (by decide), mu8, mu11] <;> norm_num

private theorem mu89 : ArithmeticFunction.moebius 89 = (-1) := by
  exact ArithmeticFunction.moebius_apply_prime (by decide : Nat.Prime 89)

private theorem mu90 : ArithmeticFunction.moebius 90 = 0 := by
  rw [show (90:ℕ) = 2*45 by decide,
    ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime (by decide), mu2, mu45] <;> norm_num

private theorem mu91 : ArithmeticFunction.moebius 91 = 1 := by
  rw [show (91:ℕ) = 7*13 by decide,
    ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime (by decide), mu7, mu13] <;> norm_num

private theorem mu92 : ArithmeticFunction.moebius 92 = 0 := by
  rw [show (92:ℕ) = 4*23 by decide,
    ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime (by decide), mu4, mu23] <;> norm_num

private theorem mu93 : ArithmeticFunction.moebius 93 = 1 := by
  rw [show (93:ℕ) = 3*31 by decide,
    ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime (by decide), mu3, mu31] <;> norm_num

private theorem mu94 : ArithmeticFunction.moebius 94 = 1 := by
  rw [show (94:ℕ) = 2*47 by decide,
    ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime (by decide), mu2, mu47] <;> norm_num

private theorem mu95 : ArithmeticFunction.moebius 95 = 1 := by
  rw [show (95:ℕ) = 5*19 by decide,
    ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime (by decide), mu5, mu19] <;> norm_num

private theorem mu96 : ArithmeticFunction.moebius 96 = 0 := by
  rw [show (96:ℕ) = 32*3 by decide,
    ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime (by decide), mu32, mu3] <;> norm_num

private theorem mu97 : ArithmeticFunction.moebius 97 = (-1) := by
  exact ArithmeticFunction.moebius_apply_prime (by decide : Nat.Prime 97)

private theorem mu98 : ArithmeticFunction.moebius 98 = 0 := by
  rw [show (98:ℕ) = 2*49 by decide,
    ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime (by decide), mu2, mu49] <;> norm_num

private theorem mu99 : ArithmeticFunction.moebius 99 = 0 := by
  rw [show (99:ℕ) = 9*11 by decide,
    ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime (by decide), mu9, mu11] <;> norm_num

private theorem mu100 : ArithmeticFunction.moebius 100 = 0 := by
  rw [show (100:ℕ) = 4*25 by decide,
    ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime (by decide), mu4, mu25] <;> norm_num
private def partialSum (n : ℕ) : ℤ := ∑ k ∈ Finset.Icc 1 n, ArithmeticFunction.moebius k

private theorem prefix_step (n : ℕ) : partialSum (n+1) = partialSum n + (ArithmeticFunction.moebius (n+1)) := by
  unfold partialSum
  exact Finset.sum_Icc_succ_top (by omega) _

private theorem prefix0 : partialSum 0 = 0 := by simp [partialSum]

private theorem prefix1 : partialSum 1 = 1 := by
  rw [show partialSum 1 = _ from prefix_step 0, prefix0]
  norm_num only [show (0:ℕ)+1 = 1 from rfl, ArithmeticFunction.moebius_apply_one] <;> norm_num

private theorem prefix2 : partialSum 2 = 0 := by
  rw [show partialSum 2 = _ from prefix_step 1, prefix1]
  norm_num only [show (1:ℕ)+1 = 2 from rfl, mu2] <;> norm_num

private theorem prefix3 : partialSum 3 = (-1) := by
  rw [show partialSum 3 = _ from prefix_step 2, prefix2]
  norm_num only [show (2:ℕ)+1 = 3 from rfl, mu3] <;> norm_num

private theorem prefix4 : partialSum 4 = (-1) := by
  rw [show partialSum 4 = _ from prefix_step 3, prefix3]
  norm_num only [show (3:ℕ)+1 = 4 from rfl, mu4] <;> norm_num

private theorem prefix5 : partialSum 5 = (-2) := by
  rw [show partialSum 5 = _ from prefix_step 4, prefix4]
  norm_num only [show (4:ℕ)+1 = 5 from rfl, mu5] <;> norm_num

private theorem prefix6 : partialSum 6 = (-1) := by
  rw [show partialSum 6 = _ from prefix_step 5, prefix5]
  norm_num only [show (5:ℕ)+1 = 6 from rfl, mu6] <;> norm_num

private theorem prefix7 : partialSum 7 = (-2) := by
  rw [show partialSum 7 = _ from prefix_step 6, prefix6]
  norm_num only [show (6:ℕ)+1 = 7 from rfl, mu7] <;> norm_num

private theorem prefix8 : partialSum 8 = (-2) := by
  rw [show partialSum 8 = _ from prefix_step 7, prefix7]
  norm_num only [show (7:ℕ)+1 = 8 from rfl, mu8] <;> norm_num

private theorem prefix9 : partialSum 9 = (-2) := by
  rw [show partialSum 9 = _ from prefix_step 8, prefix8]
  norm_num only [show (8:ℕ)+1 = 9 from rfl, mu9] <;> norm_num

private theorem prefix10 : partialSum 10 = (-1) := by
  rw [show partialSum 10 = _ from prefix_step 9, prefix9]
  norm_num only [show (9:ℕ)+1 = 10 from rfl, mu10] <;> norm_num

private theorem prefix11 : partialSum 11 = (-2) := by
  rw [show partialSum 11 = _ from prefix_step 10, prefix10]
  norm_num only [show (10:ℕ)+1 = 11 from rfl, mu11] <;> norm_num

private theorem prefix12 : partialSum 12 = (-2) := by
  rw [show partialSum 12 = _ from prefix_step 11, prefix11]
  norm_num only [show (11:ℕ)+1 = 12 from rfl, mu12] <;> norm_num

private theorem prefix13 : partialSum 13 = (-3) := by
  rw [show partialSum 13 = _ from prefix_step 12, prefix12]
  norm_num only [show (12:ℕ)+1 = 13 from rfl, mu13] <;> norm_num

private theorem prefix14 : partialSum 14 = (-2) := by
  rw [show partialSum 14 = _ from prefix_step 13, prefix13]
  norm_num only [show (13:ℕ)+1 = 14 from rfl, mu14] <;> norm_num

private theorem prefix15 : partialSum 15 = (-1) := by
  rw [show partialSum 15 = _ from prefix_step 14, prefix14]
  norm_num only [show (14:ℕ)+1 = 15 from rfl, mu15] <;> norm_num

private theorem prefix16 : partialSum 16 = (-1) := by
  rw [show partialSum 16 = _ from prefix_step 15, prefix15]
  norm_num only [show (15:ℕ)+1 = 16 from rfl, mu16] <;> norm_num

private theorem prefix17 : partialSum 17 = (-2) := by
  rw [show partialSum 17 = _ from prefix_step 16, prefix16]
  norm_num only [show (16:ℕ)+1 = 17 from rfl, mu17] <;> norm_num

private theorem prefix18 : partialSum 18 = (-2) := by
  rw [show partialSum 18 = _ from prefix_step 17, prefix17]
  norm_num only [show (17:ℕ)+1 = 18 from rfl, mu18] <;> norm_num

private theorem prefix19 : partialSum 19 = (-3) := by
  rw [show partialSum 19 = _ from prefix_step 18, prefix18]
  norm_num only [show (18:ℕ)+1 = 19 from rfl, mu19] <;> norm_num

private theorem prefix20 : partialSum 20 = (-3) := by
  rw [show partialSum 20 = _ from prefix_step 19, prefix19]
  norm_num only [show (19:ℕ)+1 = 20 from rfl, mu20] <;> norm_num

private theorem prefix21 : partialSum 21 = (-2) := by
  rw [show partialSum 21 = _ from prefix_step 20, prefix20]
  norm_num only [show (20:ℕ)+1 = 21 from rfl, mu21] <;> norm_num

private theorem prefix22 : partialSum 22 = (-1) := by
  rw [show partialSum 22 = _ from prefix_step 21, prefix21]
  norm_num only [show (21:ℕ)+1 = 22 from rfl, mu22] <;> norm_num

private theorem prefix23 : partialSum 23 = (-2) := by
  rw [show partialSum 23 = _ from prefix_step 22, prefix22]
  norm_num only [show (22:ℕ)+1 = 23 from rfl, mu23] <;> norm_num

private theorem prefix24 : partialSum 24 = (-2) := by
  rw [show partialSum 24 = _ from prefix_step 23, prefix23]
  norm_num only [show (23:ℕ)+1 = 24 from rfl, mu24] <;> norm_num

private theorem prefix25 : partialSum 25 = (-2) := by
  rw [show partialSum 25 = _ from prefix_step 24, prefix24]
  norm_num only [show (24:ℕ)+1 = 25 from rfl, mu25] <;> norm_num

private theorem prefix26 : partialSum 26 = (-1) := by
  rw [show partialSum 26 = _ from prefix_step 25, prefix25]
  norm_num only [show (25:ℕ)+1 = 26 from rfl, mu26] <;> norm_num

private theorem prefix27 : partialSum 27 = (-1) := by
  rw [show partialSum 27 = _ from prefix_step 26, prefix26]
  norm_num only [show (26:ℕ)+1 = 27 from rfl, mu27] <;> norm_num

private theorem prefix28 : partialSum 28 = (-1) := by
  rw [show partialSum 28 = _ from prefix_step 27, prefix27]
  norm_num only [show (27:ℕ)+1 = 28 from rfl, mu28] <;> norm_num

private theorem prefix29 : partialSum 29 = (-2) := by
  rw [show partialSum 29 = _ from prefix_step 28, prefix28]
  norm_num only [show (28:ℕ)+1 = 29 from rfl, mu29] <;> norm_num

private theorem prefix30 : partialSum 30 = (-3) := by
  rw [show partialSum 30 = _ from prefix_step 29, prefix29]
  norm_num only [show (29:ℕ)+1 = 30 from rfl, mu30] <;> norm_num

private theorem prefix31 : partialSum 31 = (-4) := by
  rw [show partialSum 31 = _ from prefix_step 30, prefix30]
  norm_num only [show (30:ℕ)+1 = 31 from rfl, mu31] <;> norm_num

private theorem prefix32 : partialSum 32 = (-4) := by
  rw [show partialSum 32 = _ from prefix_step 31, prefix31]
  norm_num only [show (31:ℕ)+1 = 32 from rfl, mu32] <;> norm_num

private theorem prefix33 : partialSum 33 = (-3) := by
  rw [show partialSum 33 = _ from prefix_step 32, prefix32]
  norm_num only [show (32:ℕ)+1 = 33 from rfl, mu33] <;> norm_num

private theorem prefix34 : partialSum 34 = (-2) := by
  rw [show partialSum 34 = _ from prefix_step 33, prefix33]
  norm_num only [show (33:ℕ)+1 = 34 from rfl, mu34] <;> norm_num

private theorem prefix35 : partialSum 35 = (-1) := by
  rw [show partialSum 35 = _ from prefix_step 34, prefix34]
  norm_num only [show (34:ℕ)+1 = 35 from rfl, mu35] <;> norm_num

private theorem prefix36 : partialSum 36 = (-1) := by
  rw [show partialSum 36 = _ from prefix_step 35, prefix35]
  norm_num only [show (35:ℕ)+1 = 36 from rfl, mu36] <;> norm_num

private theorem prefix37 : partialSum 37 = (-2) := by
  rw [show partialSum 37 = _ from prefix_step 36, prefix36]
  norm_num only [show (36:ℕ)+1 = 37 from rfl, mu37] <;> norm_num

private theorem prefix38 : partialSum 38 = (-1) := by
  rw [show partialSum 38 = _ from prefix_step 37, prefix37]
  norm_num only [show (37:ℕ)+1 = 38 from rfl, mu38] <;> norm_num

private theorem prefix39 : partialSum 39 = 0 := by
  rw [show partialSum 39 = _ from prefix_step 38, prefix38]
  norm_num only [show (38:ℕ)+1 = 39 from rfl, mu39] <;> norm_num

private theorem prefix40 : partialSum 40 = 0 := by
  rw [show partialSum 40 = _ from prefix_step 39, prefix39]
  norm_num only [show (39:ℕ)+1 = 40 from rfl, mu40] <;> norm_num

private theorem prefix41 : partialSum 41 = (-1) := by
  rw [show partialSum 41 = _ from prefix_step 40, prefix40]
  norm_num only [show (40:ℕ)+1 = 41 from rfl, mu41] <;> norm_num

private theorem prefix42 : partialSum 42 = (-2) := by
  rw [show partialSum 42 = _ from prefix_step 41, prefix41]
  norm_num only [show (41:ℕ)+1 = 42 from rfl, mu42] <;> norm_num

private theorem prefix43 : partialSum 43 = (-3) := by
  rw [show partialSum 43 = _ from prefix_step 42, prefix42]
  norm_num only [show (42:ℕ)+1 = 43 from rfl, mu43] <;> norm_num

private theorem prefix44 : partialSum 44 = (-3) := by
  rw [show partialSum 44 = _ from prefix_step 43, prefix43]
  norm_num only [show (43:ℕ)+1 = 44 from rfl, mu44] <;> norm_num

private theorem prefix45 : partialSum 45 = (-3) := by
  rw [show partialSum 45 = _ from prefix_step 44, prefix44]
  norm_num only [show (44:ℕ)+1 = 45 from rfl, mu45] <;> norm_num

private theorem prefix46 : partialSum 46 = (-2) := by
  rw [show partialSum 46 = _ from prefix_step 45, prefix45]
  norm_num only [show (45:ℕ)+1 = 46 from rfl, mu46] <;> norm_num

private theorem prefix47 : partialSum 47 = (-3) := by
  rw [show partialSum 47 = _ from prefix_step 46, prefix46]
  norm_num only [show (46:ℕ)+1 = 47 from rfl, mu47] <;> norm_num

private theorem prefix48 : partialSum 48 = (-3) := by
  rw [show partialSum 48 = _ from prefix_step 47, prefix47]
  norm_num only [show (47:ℕ)+1 = 48 from rfl, mu48] <;> norm_num

private theorem prefix49 : partialSum 49 = (-3) := by
  rw [show partialSum 49 = _ from prefix_step 48, prefix48]
  norm_num only [show (48:ℕ)+1 = 49 from rfl, mu49] <;> norm_num

private theorem prefix50 : partialSum 50 = (-3) := by
  rw [show partialSum 50 = _ from prefix_step 49, prefix49]
  norm_num only [show (49:ℕ)+1 = 50 from rfl, mu50] <;> norm_num

private theorem prefix51 : partialSum 51 = (-2) := by
  rw [show partialSum 51 = _ from prefix_step 50, prefix50]
  norm_num only [show (50:ℕ)+1 = 51 from rfl, mu51] <;> norm_num

private theorem prefix52 : partialSum 52 = (-2) := by
  rw [show partialSum 52 = _ from prefix_step 51, prefix51]
  norm_num only [show (51:ℕ)+1 = 52 from rfl, mu52] <;> norm_num

private theorem prefix53 : partialSum 53 = (-3) := by
  rw [show partialSum 53 = _ from prefix_step 52, prefix52]
  norm_num only [show (52:ℕ)+1 = 53 from rfl, mu53] <;> norm_num

private theorem prefix54 : partialSum 54 = (-3) := by
  rw [show partialSum 54 = _ from prefix_step 53, prefix53]
  norm_num only [show (53:ℕ)+1 = 54 from rfl, mu54] <;> norm_num

private theorem prefix55 : partialSum 55 = (-2) := by
  rw [show partialSum 55 = _ from prefix_step 54, prefix54]
  norm_num only [show (54:ℕ)+1 = 55 from rfl, mu55] <;> norm_num

private theorem prefix56 : partialSum 56 = (-2) := by
  rw [show partialSum 56 = _ from prefix_step 55, prefix55]
  norm_num only [show (55:ℕ)+1 = 56 from rfl, mu56] <;> norm_num

private theorem prefix57 : partialSum 57 = (-1) := by
  rw [show partialSum 57 = _ from prefix_step 56, prefix56]
  norm_num only [show (56:ℕ)+1 = 57 from rfl, mu57] <;> norm_num

private theorem prefix58 : partialSum 58 = 0 := by
  rw [show partialSum 58 = _ from prefix_step 57, prefix57]
  norm_num only [show (57:ℕ)+1 = 58 from rfl, mu58] <;> norm_num

private theorem prefix59 : partialSum 59 = (-1) := by
  rw [show partialSum 59 = _ from prefix_step 58, prefix58]
  norm_num only [show (58:ℕ)+1 = 59 from rfl, mu59] <;> norm_num

private theorem prefix60 : partialSum 60 = (-1) := by
  rw [show partialSum 60 = _ from prefix_step 59, prefix59]
  norm_num only [show (59:ℕ)+1 = 60 from rfl, mu60] <;> norm_num

private theorem prefix61 : partialSum 61 = (-2) := by
  rw [show partialSum 61 = _ from prefix_step 60, prefix60]
  norm_num only [show (60:ℕ)+1 = 61 from rfl, mu61] <;> norm_num

private theorem prefix62 : partialSum 62 = (-1) := by
  rw [show partialSum 62 = _ from prefix_step 61, prefix61]
  norm_num only [show (61:ℕ)+1 = 62 from rfl, mu62] <;> norm_num

private theorem prefix63 : partialSum 63 = (-1) := by
  rw [show partialSum 63 = _ from prefix_step 62, prefix62]
  norm_num only [show (62:ℕ)+1 = 63 from rfl, mu63] <;> norm_num

private theorem prefix64 : partialSum 64 = (-1) := by
  rw [show partialSum 64 = _ from prefix_step 63, prefix63]
  norm_num only [show (63:ℕ)+1 = 64 from rfl, mu64] <;> norm_num

private theorem prefix65 : partialSum 65 = 0 := by
  rw [show partialSum 65 = _ from prefix_step 64, prefix64]
  norm_num only [show (64:ℕ)+1 = 65 from rfl, mu65] <;> norm_num

private theorem prefix66 : partialSum 66 = (-1) := by
  rw [show partialSum 66 = _ from prefix_step 65, prefix65]
  norm_num only [show (65:ℕ)+1 = 66 from rfl, mu66] <;> norm_num

private theorem prefix67 : partialSum 67 = (-2) := by
  rw [show partialSum 67 = _ from prefix_step 66, prefix66]
  norm_num only [show (66:ℕ)+1 = 67 from rfl, mu67] <;> norm_num

private theorem prefix68 : partialSum 68 = (-2) := by
  rw [show partialSum 68 = _ from prefix_step 67, prefix67]
  norm_num only [show (67:ℕ)+1 = 68 from rfl, mu68] <;> norm_num

private theorem prefix69 : partialSum 69 = (-1) := by
  rw [show partialSum 69 = _ from prefix_step 68, prefix68]
  norm_num only [show (68:ℕ)+1 = 69 from rfl, mu69] <;> norm_num

private theorem prefix70 : partialSum 70 = (-2) := by
  rw [show partialSum 70 = _ from prefix_step 69, prefix69]
  norm_num only [show (69:ℕ)+1 = 70 from rfl, mu70] <;> norm_num

private theorem prefix71 : partialSum 71 = (-3) := by
  rw [show partialSum 71 = _ from prefix_step 70, prefix70]
  norm_num only [show (70:ℕ)+1 = 71 from rfl, mu71] <;> norm_num

private theorem prefix72 : partialSum 72 = (-3) := by
  rw [show partialSum 72 = _ from prefix_step 71, prefix71]
  norm_num only [show (71:ℕ)+1 = 72 from rfl, mu72] <;> norm_num

private theorem prefix73 : partialSum 73 = (-4) := by
  rw [show partialSum 73 = _ from prefix_step 72, prefix72]
  norm_num only [show (72:ℕ)+1 = 73 from rfl, mu73] <;> norm_num

private theorem prefix74 : partialSum 74 = (-3) := by
  rw [show partialSum 74 = _ from prefix_step 73, prefix73]
  norm_num only [show (73:ℕ)+1 = 74 from rfl, mu74] <;> norm_num

private theorem prefix75 : partialSum 75 = (-3) := by
  rw [show partialSum 75 = _ from prefix_step 74, prefix74]
  norm_num only [show (74:ℕ)+1 = 75 from rfl, mu75] <;> norm_num

private theorem prefix76 : partialSum 76 = (-3) := by
  rw [show partialSum 76 = _ from prefix_step 75, prefix75]
  norm_num only [show (75:ℕ)+1 = 76 from rfl, mu76] <;> norm_num

private theorem prefix77 : partialSum 77 = (-2) := by
  rw [show partialSum 77 = _ from prefix_step 76, prefix76]
  norm_num only [show (76:ℕ)+1 = 77 from rfl, mu77] <;> norm_num

private theorem prefix78 : partialSum 78 = (-3) := by
  rw [show partialSum 78 = _ from prefix_step 77, prefix77]
  norm_num only [show (77:ℕ)+1 = 78 from rfl, mu78] <;> norm_num

private theorem prefix79 : partialSum 79 = (-4) := by
  rw [show partialSum 79 = _ from prefix_step 78, prefix78]
  norm_num only [show (78:ℕ)+1 = 79 from rfl, mu79] <;> norm_num

private theorem prefix80 : partialSum 80 = (-4) := by
  rw [show partialSum 80 = _ from prefix_step 79, prefix79]
  norm_num only [show (79:ℕ)+1 = 80 from rfl, mu80] <;> norm_num

private theorem prefix81 : partialSum 81 = (-4) := by
  rw [show partialSum 81 = _ from prefix_step 80, prefix80]
  norm_num only [show (80:ℕ)+1 = 81 from rfl, mu81] <;> norm_num

private theorem prefix82 : partialSum 82 = (-3) := by
  rw [show partialSum 82 = _ from prefix_step 81, prefix81]
  norm_num only [show (81:ℕ)+1 = 82 from rfl, mu82] <;> norm_num

private theorem prefix83 : partialSum 83 = (-4) := by
  rw [show partialSum 83 = _ from prefix_step 82, prefix82]
  norm_num only [show (82:ℕ)+1 = 83 from rfl, mu83] <;> norm_num

private theorem prefix84 : partialSum 84 = (-4) := by
  rw [show partialSum 84 = _ from prefix_step 83, prefix83]
  norm_num only [show (83:ℕ)+1 = 84 from rfl, mu84] <;> norm_num

private theorem prefix85 : partialSum 85 = (-3) := by
  rw [show partialSum 85 = _ from prefix_step 84, prefix84]
  norm_num only [show (84:ℕ)+1 = 85 from rfl, mu85] <;> norm_num

private theorem prefix86 : partialSum 86 = (-2) := by
  rw [show partialSum 86 = _ from prefix_step 85, prefix85]
  norm_num only [show (85:ℕ)+1 = 86 from rfl, mu86] <;> norm_num

private theorem prefix87 : partialSum 87 = (-1) := by
  rw [show partialSum 87 = _ from prefix_step 86, prefix86]
  norm_num only [show (86:ℕ)+1 = 87 from rfl, mu87] <;> norm_num

private theorem prefix88 : partialSum 88 = (-1) := by
  rw [show partialSum 88 = _ from prefix_step 87, prefix87]
  norm_num only [show (87:ℕ)+1 = 88 from rfl, mu88] <;> norm_num

private theorem prefix89 : partialSum 89 = (-2) := by
  rw [show partialSum 89 = _ from prefix_step 88, prefix88]
  norm_num only [show (88:ℕ)+1 = 89 from rfl, mu89] <;> norm_num

private theorem prefix90 : partialSum 90 = (-2) := by
  rw [show partialSum 90 = _ from prefix_step 89, prefix89]
  norm_num only [show (89:ℕ)+1 = 90 from rfl, mu90] <;> norm_num

private theorem prefix91 : partialSum 91 = (-1) := by
  rw [show partialSum 91 = _ from prefix_step 90, prefix90]
  norm_num only [show (90:ℕ)+1 = 91 from rfl, mu91] <;> norm_num

private theorem prefix92 : partialSum 92 = (-1) := by
  rw [show partialSum 92 = _ from prefix_step 91, prefix91]
  norm_num only [show (91:ℕ)+1 = 92 from rfl, mu92] <;> norm_num

private theorem prefix93 : partialSum 93 = 0 := by
  rw [show partialSum 93 = _ from prefix_step 92, prefix92]
  norm_num only [show (92:ℕ)+1 = 93 from rfl, mu93] <;> norm_num

private theorem prefix94 : partialSum 94 = 1 := by
  rw [show partialSum 94 = _ from prefix_step 93, prefix93]
  norm_num only [show (93:ℕ)+1 = 94 from rfl, mu94] <;> norm_num

private theorem prefix95 : partialSum 95 = 2 := by
  rw [show partialSum 95 = _ from prefix_step 94, prefix94]
  norm_num only [show (94:ℕ)+1 = 95 from rfl, mu95] <;> norm_num

private theorem prefix96 : partialSum 96 = 2 := by
  rw [show partialSum 96 = _ from prefix_step 95, prefix95]
  norm_num only [show (95:ℕ)+1 = 96 from rfl, mu96] <;> norm_num

private theorem prefix97 : partialSum 97 = 1 := by
  rw [show partialSum 97 = _ from prefix_step 96, prefix96]
  norm_num only [show (96:ℕ)+1 = 97 from rfl, mu97] <;> norm_num

private theorem prefix98 : partialSum 98 = 1 := by
  rw [show partialSum 98 = _ from prefix_step 97, prefix97]
  norm_num only [show (97:ℕ)+1 = 98 from rfl, mu98] <;> norm_num

private theorem prefix99 : partialSum 99 = 1 := by
  rw [show partialSum 99 = _ from prefix_step 98, prefix98]
  norm_num only [show (98:ℕ)+1 = 99 from rfl, mu99] <;> norm_num

private theorem prefix100 : partialSum 100 = 1 := by
  rw [show partialSum 100 = _ from prefix_step 99, prefix99]
  norm_num only [show (99:ℕ)+1 = 100 from rfl, mu100] <;> norm_num

set_option maxHeartbeats 1800000 in
theorem target_bound : target_pred (1) := by
  refine ⟨by norm_num, ?_⟩
  intro n hn hmax
  rw [one_mul, ← Int.cast_sum]
  change |(partialSum n : ℝ)| ≤ Real.sqrt (n:ℝ)
  apply Real.abs_le_sqrt
  interval_cases n <;> norm_num [prefix1, prefix2, prefix3, prefix4, prefix5, prefix6, prefix7, prefix8, prefix9, prefix10, prefix11, prefix12, prefix13, prefix14, prefix15, prefix16, prefix17, prefix18, prefix19, prefix20, prefix21, prefix22, prefix23, prefix24, prefix25, prefix26, prefix27, prefix28, prefix29, prefix30, prefix31, prefix32, prefix33, prefix34, prefix35, prefix36, prefix37, prefix38, prefix39, prefix40, prefix41, prefix42, prefix43, prefix44, prefix45, prefix46, prefix47, prefix48, prefix49, prefix50, prefix51, prefix52, prefix53, prefix54, prefix55, prefix56, prefix57, prefix58, prefix59, prefix60, prefix61, prefix62, prefix63, prefix64, prefix65, prefix66, prefix67, prefix68, prefix69, prefix70, prefix71, prefix72, prefix73, prefix74, prefix75, prefix76, prefix77, prefix78, prefix79, prefix80, prefix81, prefix82, prefix83, prefix84, prefix85, prefix86, prefix87, prefix88, prefix89, prefix90, prefix91, prefix92, prefix93, prefix94, prefix95, prefix96, prefix97, prefix98, prefix99, prefix100]

end SharpBounds

#print axioms SharpBounds.target_bound
