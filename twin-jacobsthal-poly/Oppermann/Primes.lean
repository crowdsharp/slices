import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.ReduceModChar

/-! Recursive Lucas certificates. All arithmetic is checked by the Lean kernel. -/
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
namespace Oppermann

theorem prime_2 : Nat.Prime 2 := by norm_num

theorem prime_5 : Nat.Prime 5 := by norm_num

theorem prime_3 : Nat.Prime 3 := by norm_num

theorem prime_337 : Nat.Prime 337 := by norm_num

theorem prime_10111 : Nat.Prime 10111 := by
  apply lucas_primality 10111 (12 : ZMod 10111)
  · change (12 : ZMod 10111) ^ 10110 = 1
    reduce_mod_char
  · intro q hq hd
    have hfac : 10111 - 1 = (2 * 3 * 5 * 337 : ℕ) := by norm_num
    rw [hfac] at hd
    simp only [hq.dvd_mul, Nat.dvd_prime prime_2, Nat.dvd_prime prime_3, Nat.dvd_prime prime_5, Nat.dvd_prime prime_337, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · change (12 : ZMod 10111) ^ 5055 ≠ 1
      reduce_mod_char; decide
    · change (12 : ZMod 10111) ^ 3370 ≠ 1
      reduce_mod_char; decide
    · change (12 : ZMod 10111) ^ 2022 ≠ 1
      reduce_mod_char; decide
    · change (12 : ZMod 10111) ^ 30 ≠ 1
      reduce_mod_char; decide

theorem prime_223 : Nat.Prime 223 := by norm_num

theorem prime_2677 : Nat.Prime 2677 := by
  apply lucas_primality 2677 (2 : ZMod 2677)
  · change (2 : ZMod 2677) ^ 2676 = 1
    reduce_mod_char
  · intro q hq hd
    have hfac : 2677 - 1 = (2 * 2 * 3 * 223 : ℕ) := by norm_num
    rw [hfac] at hd
    simp only [hq.dvd_mul, Nat.dvd_prime prime_2, Nat.dvd_prime prime_3, Nat.dvd_prime prime_223, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · change (2 : ZMod 2677) ^ 1338 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 2677) ^ 1338 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 2677) ^ 892 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 2677) ^ 12 ≠ 1
      reduce_mod_char; decide

theorem prime_16063 : Nat.Prime 16063 := by
  apply lucas_primality 16063 (5 : ZMod 16063)
  · change (5 : ZMod 16063) ^ 16062 = 1
    reduce_mod_char
  · intro q hq hd
    have hfac : 16063 - 1 = (2 * 3 * 2677 : ℕ) := by norm_num
    rw [hfac] at hd
    simp only [hq.dvd_mul, Nat.dvd_prime prime_2, Nat.dvd_prime prime_3, Nat.dvd_prime prime_2677, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl
    · change (5 : ZMod 16063) ^ 8031 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 16063) ^ 5354 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 16063) ^ 6 ≠ 1
      reduce_mod_char; decide

theorem prime_40603248251 : Nat.Prime 40603248251 := by
  apply lucas_primality 40603248251 (11 : ZMod 40603248251)
  · change (11 : ZMod 40603248251) ^ 40603248250 = 1
    reduce_mod_char
  · intro q hq hd
    have hfac : 40603248251 - 1 = (2 * 5 * 5 * 5 * 10111 * 16063 : ℕ) := by norm_num
    rw [hfac] at hd
    simp only [hq.dvd_mul, Nat.dvd_prime prime_2, Nat.dvd_prime prime_5, Nat.dvd_prime prime_10111, Nat.dvd_prime prime_16063, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    · change (11 : ZMod 40603248251) ^ 20301624125 ≠ 1
      reduce_mod_char; decide
    · change (11 : ZMod 40603248251) ^ 8120649650 ≠ 1
      reduce_mod_char; decide
    · change (11 : ZMod 40603248251) ^ 8120649650 ≠ 1
      reduce_mod_char; decide
    · change (11 : ZMod 40603248251) ^ 8120649650 ≠ 1
      reduce_mod_char; decide
    · change (11 : ZMod 40603248251) ^ 4015750 ≠ 1
      reduce_mod_char; decide
    · change (11 : ZMod 40603248251) ^ 2527750 ≠ 1
      reduce_mod_char; decide

theorem prime_127 : Nat.Prime 127 := by norm_num

theorem prime_7 : Nat.Prime 7 := by norm_num

theorem prime_11 : Nat.Prime 11 := by norm_num

theorem prime_1459 : Nat.Prime 1459 := by
  apply lucas_primality 1459 (3 : ZMod 1459)
  · change (3 : ZMod 1459) ^ 1458 = 1
    reduce_mod_char
  · intro q hq hd
    have hfac : 1459 - 1 = (2 * 3 * 3 * 3 * 3 * 3 * 3 : ℕ) := by norm_num
    rw [hfac] at hd
    simp only [hq.dvd_mul, Nat.dvd_prime prime_2, Nat.dvd_prime prime_3, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (3 : ZMod 1459) ^ 729 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 1459) ^ 486 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 1459) ^ 486 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 1459) ^ 486 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 1459) ^ 486 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 1459) ^ 486 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 1459) ^ 486 ≠ 1
      reduce_mod_char; decide

theorem prime_128393 : Nat.Prime 128393 := by
  apply lucas_primality 128393 (3 : ZMod 128393)
  · change (3 : ZMod 128393) ^ 128392 = 1
    reduce_mod_char
  · intro q hq hd
    have hfac : 128393 - 1 = (2 * 2 * 2 * 11 * 1459 : ℕ) := by norm_num
    rw [hfac] at hd
    simp only [hq.dvd_mul, Nat.dvd_prime prime_2, Nat.dvd_prime prime_11, Nat.dvd_prime prime_1459, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · change (3 : ZMod 128393) ^ 64196 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 128393) ^ 64196 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 128393) ^ 64196 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 128393) ^ 11672 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 128393) ^ 88 ≠ 1
      reduce_mod_char; decide

theorem prime_10271441 : Nat.Prime 10271441 := by
  apply lucas_primality 10271441 (3 : ZMod 10271441)
  · change (3 : ZMod 10271441) ^ 10271440 = 1
    reduce_mod_char
  · intro q hq hd
    have hfac : 10271441 - 1 = (2 * 2 * 2 * 2 * 5 * 128393 : ℕ) := by norm_num
    rw [hfac] at hd
    simp only [hq.dvd_mul, Nat.dvd_prime prime_2, Nat.dvd_prime prime_5, Nat.dvd_prime prime_128393, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    · change (3 : ZMod 10271441) ^ 5135720 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 10271441) ^ 5135720 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 10271441) ^ 5135720 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 10271441) ^ 5135720 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 10271441) ^ 2054288 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 10271441) ^ 80 ≠ 1
      reduce_mod_char; decide

theorem prime_20542883 : Nat.Prime 20542883 := by
  apply lucas_primality 20542883 (2 : ZMod 20542883)
  · change (2 : ZMod 20542883) ^ 20542882 = 1
    reduce_mod_char
  · intro q hq hd
    have hfac : 20542883 - 1 = (2 * 10271441 : ℕ) := by norm_num
    rw [hfac] at hd
    simp only [hq.dvd_mul, Nat.dvd_prime prime_2, Nat.dvd_prime prime_10271441, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl
    · change (2 : ZMod 20542883) ^ 10271441 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 20542883) ^ 2 ≠ 1
      reduce_mod_char; decide

theorem prime_4601605793 : Nat.Prime 4601605793 := by
  apply lucas_primality 4601605793 (3 : ZMod 4601605793)
  · change (3 : ZMod 4601605793) ^ 4601605792 = 1
    reduce_mod_char
  · intro q hq hd
    have hfac : 4601605793 - 1 = (2 * 2 * 2 * 2 * 2 * 7 * 20542883 : ℕ) := by norm_num
    rw [hfac] at hd
    simp only [hq.dvd_mul, Nat.dvd_prime prime_2, Nat.dvd_prime prime_7, Nat.dvd_prime prime_20542883, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (3 : ZMod 4601605793) ^ 2300802896 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 4601605793) ^ 2300802896 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 4601605793) ^ 2300802896 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 4601605793) ^ 2300802896 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 4601605793) ^ 2300802896 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 4601605793) ^ 657372256 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 4601605793) ^ 224 ≠ 1
      reduce_mod_char; decide

theorem prime_1168807871423 : Nat.Prime 1168807871423 := by
  apply lucas_primality 1168807871423 (5 : ZMod 1168807871423)
  · change (5 : ZMod 1168807871423) ^ 1168807871422 = 1
    reduce_mod_char
  · intro q hq hd
    have hfac : 1168807871423 - 1 = (2 * 127 * 4601605793 : ℕ) := by norm_num
    rw [hfac] at hd
    simp only [hq.dvd_mul, Nat.dvd_prime prime_2, Nat.dvd_prime prime_127, Nat.dvd_prime prime_4601605793, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl
    · change (5 : ZMod 1168807871423) ^ 584403935711 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 1168807871423) ^ 9203211586 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 1168807871423) ^ 254 ≠ 1
      reduce_mod_char; decide

theorem prime_823 : Nat.Prime 823 := by norm_num

theorem prime_29629 : Nat.Prime 29629 := by
  apply lucas_primality 29629 (7 : ZMod 29629)
  · change (7 : ZMod 29629) ^ 29628 = 1
    reduce_mod_char
  · intro q hq hd
    have hfac : 29629 - 1 = (2 * 2 * 3 * 3 * 823 : ℕ) := by norm_num
    rw [hfac] at hd
    simp only [hq.dvd_mul, Nat.dvd_prime prime_2, Nat.dvd_prime prime_3, Nat.dvd_prime prime_823, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · change (7 : ZMod 29629) ^ 14814 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 29629) ^ 14814 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 29629) ^ 9876 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 29629) ^ 9876 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 29629) ^ 36 ≠ 1
      reduce_mod_char; decide

theorem prime_59 : Nat.Prime 59 := by norm_num

theorem prime_47 : Nat.Prime 47 := by norm_num

theorem prime_53 : Nat.Prime 53 := by norm_num

theorem prime_14947 : Nat.Prime 14947 := by
  apply lucas_primality 14947 (2 : ZMod 14947)
  · change (2 : ZMod 14947) ^ 14946 = 1
    reduce_mod_char
  · intro q hq hd
    have hfac : 14947 - 1 = (2 * 3 * 47 * 53 : ℕ) := by norm_num
    rw [hfac] at hd
    simp only [hq.dvd_mul, Nat.dvd_prime prime_2, Nat.dvd_prime prime_3, Nat.dvd_prime prime_47, Nat.dvd_prime prime_53, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · change (2 : ZMod 14947) ^ 7473 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 14947) ^ 4982 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 14947) ^ 318 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 14947) ^ 282 ≠ 1
      reduce_mod_char; decide

theorem prime_21164953 : Nat.Prime 21164953 := by
  apply lucas_primality 21164953 (5 : ZMod 21164953)
  · change (5 : ZMod 21164953) ^ 21164952 = 1
    reduce_mod_char
  · intro q hq hd
    have hfac : 21164953 - 1 = (2 * 2 * 2 * 3 * 59 * 14947 : ℕ) := by norm_num
    rw [hfac] at hd
    simp only [hq.dvd_mul, Nat.dvd_prime prime_2, Nat.dvd_prime prime_3, Nat.dvd_prime prime_59, Nat.dvd_prime prime_14947, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    · change (5 : ZMod 21164953) ^ 10582476 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 21164953) ^ 10582476 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 21164953) ^ 10582476 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 21164953) ^ 7054984 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 21164953) ^ 358728 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 21164953) ^ 1416 ≠ 1
      reduce_mod_char; decide

theorem prime_6270963924371 : Nat.Prime 6270963924371 := by
  apply lucas_primality 6270963924371 (2 : ZMod 6270963924371)
  · change (2 : ZMod 6270963924371) ^ 6270963924370 = 1
    reduce_mod_char
  · intro q hq hd
    have hfac : 6270963924371 - 1 = (2 * 5 * 29629 * 21164953 : ℕ) := by norm_num
    rw [hfac] at hd
    simp only [hq.dvd_mul, Nat.dvd_prime prime_2, Nat.dvd_prime prime_5, Nat.dvd_prime prime_29629, Nat.dvd_prime prime_21164953, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · change (2 : ZMod 6270963924371) ^ 3135481962185 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 6270963924371) ^ 1254192784874 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 6270963924371) ^ 211649530 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 6270963924371) ^ 296290 ≠ 1
      reduce_mod_char; decide

theorem prime_229 : Nat.Prime 229 := by norm_num

theorem prime_409 : Nat.Prime 409 := by norm_num

theorem prime_271 : Nat.Prime 271 := by norm_num

theorem prime_2711 : Nat.Prime 2711 := by
  apply lucas_primality 2711 (7 : ZMod 2711)
  · change (7 : ZMod 2711) ^ 2710 = 1
    reduce_mod_char
  · intro q hq hd
    have hfac : 2711 - 1 = (2 * 5 * 271 : ℕ) := by norm_num
    rw [hfac] at hd
    simp only [hq.dvd_mul, Nat.dvd_prime prime_2, Nat.dvd_prime prime_5, Nat.dvd_prime prime_271, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl
    · change (7 : ZMod 2711) ^ 1355 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 2711) ^ 542 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 2711) ^ 10 ≠ 1
      reduce_mod_char; decide

theorem prime_227 : Nat.Prime 227 := by norm_num

theorem prime_28603 : Nat.Prime 28603 := by
  apply lucas_primality 28603 (2 : ZMod 28603)
  · change (2 : ZMod 28603) ^ 28602 = 1
    reduce_mod_char
  · intro q hq hd
    have hfac : 28603 - 1 = (2 * 3 * 3 * 7 * 227 : ℕ) := by norm_num
    rw [hfac] at hd
    simp only [hq.dvd_mul, Nat.dvd_prime prime_2, Nat.dvd_prime prime_3, Nat.dvd_prime prime_7, Nat.dvd_prime prime_227, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · change (2 : ZMod 28603) ^ 14301 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 28603) ^ 9534 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 28603) ^ 9534 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 28603) ^ 4086 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 28603) ^ 126 ≠ 1
      reduce_mod_char; decide

theorem prime_14525459831027 : Nat.Prime 14525459831027 := by
  apply lucas_primality 14525459831027 (2 : ZMod 14525459831027)
  · change (2 : ZMod 14525459831027) ^ 14525459831026 = 1
    reduce_mod_char
  · intro q hq hd
    have hfac : 14525459831027 - 1 = (2 * 229 * 409 * 2711 * 28603 : ℕ) := by norm_num
    rw [hfac] at hd
    simp only [hq.dvd_mul, Nat.dvd_prime prime_2, Nat.dvd_prime prime_229, Nat.dvd_prime prime_409, Nat.dvd_prime prime_2711, Nat.dvd_prime prime_28603, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · change (2 : ZMod 14525459831027) ^ 7262729915513 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 14525459831027) ^ 63429955594 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 14525459831027) ^ 35514571714 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 14525459831027) ^ 5357971166 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 14525459831027) ^ 507829942 ≠ 1
      reduce_mod_char; decide

theorem prime_89 : Nat.Prime 89 := by norm_num

theorem prime_107 : Nat.Prime 107 := by norm_num

theorem prime_57139 : Nat.Prime 57139 := by
  apply lucas_primality 57139 (2 : ZMod 57139)
  · change (2 : ZMod 57139) ^ 57138 = 1
    reduce_mod_char
  · intro q hq hd
    have hfac : 57139 - 1 = (2 * 3 * 89 * 107 : ℕ) := by norm_num
    rw [hfac] at hd
    simp only [hq.dvd_mul, Nat.dvd_prime prime_2, Nat.dvd_prime prime_3, Nat.dvd_prime prime_89, Nat.dvd_prime prime_107, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · change (2 : ZMod 57139) ^ 28569 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 57139) ^ 19046 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 57139) ^ 642 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 57139) ^ 534 ≠ 1
      reduce_mod_char; decide

theorem prime_61 : Nat.Prime 61 := by norm_num

theorem prime_809 : Nat.Prime 809 := by norm_num

theorem prime_690887 : Nat.Prime 690887 := by
  apply lucas_primality 690887 (5 : ZMod 690887)
  · change (5 : ZMod 690887) ^ 690886 = 1
    reduce_mod_char
  · intro q hq hd
    have hfac : 690887 - 1 = (2 * 7 * 61 * 809 : ℕ) := by norm_num
    rw [hfac] at hd
    simp only [hq.dvd_mul, Nat.dvd_prime prime_2, Nat.dvd_prime prime_7, Nat.dvd_prime prime_61, Nat.dvd_prime prime_809, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · change (5 : ZMod 690887) ^ 345443 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 690887) ^ 98698 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 690887) ^ 11326 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 690887) ^ 854 ≠ 1
      reduce_mod_char; decide

theorem prime_22106891684081 : Nat.Prime 22106891684081 := by
  apply lucas_primality 22106891684081 (3 : ZMod 22106891684081)
  · change (3 : ZMod 22106891684081) ^ 22106891684080 = 1
    reduce_mod_char
  · intro q hq hd
    have hfac : 22106891684081 - 1 = (2 * 2 * 2 * 2 * 5 * 7 * 57139 * 690887 : ℕ) := by norm_num
    rw [hfac] at hd
    simp only [hq.dvd_mul, Nat.dvd_prime prime_2, Nat.dvd_prime prime_5, Nat.dvd_prime prime_7, Nat.dvd_prime prime_57139, Nat.dvd_prime prime_690887, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (3 : ZMod 22106891684081) ^ 11053445842040 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 22106891684081) ^ 11053445842040 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 22106891684081) ^ 11053445842040 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 22106891684081) ^ 11053445842040 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 22106891684081) ^ 4421378336816 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 22106891684081) ^ 3158127383440 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 22106891684081) ^ 386896720 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 22106891684081) ^ 31997840 ≠ 1
      reduce_mod_char; decide

theorem prime_13 : Nat.Prime 13 := by norm_num

theorem prime_41 : Nat.Prime 41 := by norm_num

theorem prime_6151 : Nat.Prime 6151 := by
  apply lucas_primality 6151 (3 : ZMod 6151)
  · change (3 : ZMod 6151) ^ 6150 = 1
    reduce_mod_char
  · intro q hq hd
    have hfac : 6151 - 1 = (2 * 3 * 5 * 5 * 41 : ℕ) := by norm_num
    rw [hfac] at hd
    simp only [hq.dvd_mul, Nat.dvd_prime prime_2, Nat.dvd_prime prime_3, Nat.dvd_prime prime_5, Nat.dvd_prime prime_41, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · change (3 : ZMod 6151) ^ 3075 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 6151) ^ 2050 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 6151) ^ 1230 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 6151) ^ 1230 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 6151) ^ 150 ≠ 1
      reduce_mod_char; decide

theorem prime_277 : Nat.Prime 277 := by norm_num

theorem prime_7757 : Nat.Prime 7757 := by
  apply lucas_primality 7757 (2 : ZMod 7757)
  · change (2 : ZMod 7757) ^ 7756 = 1
    reduce_mod_char
  · intro q hq hd
    have hfac : 7757 - 1 = (2 * 2 * 7 * 277 : ℕ) := by norm_num
    rw [hfac] at hd
    simp only [hq.dvd_mul, Nat.dvd_prime prime_2, Nat.dvd_prime prime_7, Nat.dvd_prime prime_277, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · change (2 : ZMod 7757) ^ 3878 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 7757) ^ 3878 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 7757) ^ 1108 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 7757) ^ 28 ≠ 1
      reduce_mod_char; decide

theorem prime_62057 : Nat.Prime 62057 := by
  apply lucas_primality 62057 (3 : ZMod 62057)
  · change (3 : ZMod 62057) ^ 62056 = 1
    reduce_mod_char
  · intro q hq hd
    have hfac : 62057 - 1 = (2 * 2 * 2 * 7757 : ℕ) := by norm_num
    rw [hfac] at hd
    simp only [hq.dvd_mul, Nat.dvd_prime prime_2, Nat.dvd_prime prime_7757, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · change (3 : ZMod 62057) ^ 31028 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 62057) ^ 31028 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 62057) ^ 31028 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 62057) ^ 8 ≠ 1
      reduce_mod_char; decide

theorem prime_27272602344937 : Nat.Prime 27272602344937 := by
  apply lucas_primality 27272602344937 (7 : ZMod 27272602344937)
  · change (7 : ZMod 27272602344937) ^ 27272602344936 = 1
    reduce_mod_char
  · intro q hq hd
    have hfac : 27272602344937 - 1 = (2 * 2 * 2 * 3 * 13 * 229 * 6151 * 62057 : ℕ) := by norm_num
    rw [hfac] at hd
    simp only [hq.dvd_mul, Nat.dvd_prime prime_2, Nat.dvd_prime prime_3, Nat.dvd_prime prime_13, Nat.dvd_prime prime_229, Nat.dvd_prime prime_6151, Nat.dvd_prime prime_62057, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (7 : ZMod 27272602344937) ^ 13636301172468 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 27272602344937) ^ 13636301172468 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 27272602344937) ^ 13636301172468 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 27272602344937) ^ 9090867448312 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 27272602344937) ^ 2097892488072 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 27272602344937) ^ 119094333384 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 27272602344937) ^ 4433848536 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 27272602344937) ^ 439476648 ≠ 1
      reduce_mod_char; decide

theorem prime_431 : Nat.Prime 431 := by norm_num

theorem prime_31 : Nat.Prime 31 := by norm_num

theorem prime_45757 : Nat.Prime 45757 := by
  apply lucas_primality 45757 (2 : ZMod 45757)
  · change (2 : ZMod 45757) ^ 45756 = 1
    reduce_mod_char
  · intro q hq hd
    have hfac : 45757 - 1 = (2 * 2 * 3 * 3 * 31 * 41 : ℕ) := by norm_num
    rw [hfac] at hd
    simp only [hq.dvd_mul, Nat.dvd_prime prime_2, Nat.dvd_prime prime_3, Nat.dvd_prime prime_31, Nat.dvd_prime prime_41, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    · change (2 : ZMod 45757) ^ 22878 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 45757) ^ 22878 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 45757) ^ 15252 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 45757) ^ 15252 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 45757) ^ 1476 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 45757) ^ 1116 ≠ 1
      reduce_mod_char; decide

theorem prime_252432217601 : Nat.Prime 252432217601 := by
  apply lucas_primality 252432217601 (3 : ZMod 252432217601)
  · change (3 : ZMod 252432217601) ^ 252432217600 = 1
    reduce_mod_char
  · intro q hq hd
    have hfac : 252432217601 - 1 = (2 * 2 * 2 * 2 * 2 * 2 * 2 * 2 * 2 * 5 * 5 * 431 * 45757 : ℕ) := by norm_num
    rw [hfac] at hd
    simp only [hq.dvd_mul, Nat.dvd_prime prime_2, Nat.dvd_prime prime_5, Nat.dvd_prime prime_431, Nat.dvd_prime prime_45757, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (3 : ZMod 252432217601) ^ 126216108800 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 252432217601) ^ 126216108800 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 252432217601) ^ 126216108800 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 252432217601) ^ 126216108800 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 252432217601) ^ 126216108800 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 252432217601) ^ 126216108800 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 252432217601) ^ 126216108800 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 252432217601) ^ 126216108800 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 252432217601) ^ 126216108800 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 252432217601) ^ 50486443520 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 252432217601) ^ 50486443520 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 252432217601) ^ 585689600 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 252432217601) ^ 5516800 ≠ 1
      reduce_mod_char; decide

theorem prime_30291866112121 : Nat.Prime 30291866112121 := by
  apply lucas_primality 30291866112121 (7 : ZMod 30291866112121)
  · change (7 : ZMod 30291866112121) ^ 30291866112120 = 1
    reduce_mod_char
  · intro q hq hd
    have hfac : 30291866112121 - 1 = (2 * 2 * 2 * 3 * 5 * 252432217601 : ℕ) := by norm_num
    rw [hfac] at hd
    simp only [hq.dvd_mul, Nat.dvd_prime prime_2, Nat.dvd_prime prime_3, Nat.dvd_prime prime_5, Nat.dvd_prime prime_252432217601, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    · change (7 : ZMod 30291866112121) ^ 15145933056060 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 30291866112121) ^ 15145933056060 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 30291866112121) ^ 15145933056060 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 30291866112121) ^ 10097288704040 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 30291866112121) ^ 6058373222424 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 30291866112121) ^ 120 ≠ 1
      reduce_mod_char; decide

theorem prime_769 : Nat.Prime 769 := by norm_num

theorem prime_46141 : Nat.Prime 46141 := by
  apply lucas_primality 46141 (10 : ZMod 46141)
  · change (10 : ZMod 46141) ^ 46140 = 1
    reduce_mod_char
  · intro q hq hd
    have hfac : 46141 - 1 = (2 * 2 * 3 * 5 * 769 : ℕ) := by norm_num
    rw [hfac] at hd
    simp only [hq.dvd_mul, Nat.dvd_prime prime_2, Nat.dvd_prime prime_3, Nat.dvd_prime prime_5, Nat.dvd_prime prime_769, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · change (10 : ZMod 46141) ^ 23070 ≠ 1
      reduce_mod_char; decide
    · change (10 : ZMod 46141) ^ 23070 ≠ 1
      reduce_mod_char; decide
    · change (10 : ZMod 46141) ^ 15380 ≠ 1
      reduce_mod_char; decide
    · change (10 : ZMod 46141) ^ 9228 ≠ 1
      reduce_mod_char; decide
    · change (10 : ZMod 46141) ^ 60 ≠ 1
      reduce_mod_char; decide

theorem prime_461411 : Nat.Prime 461411 := by
  apply lucas_primality 461411 (2 : ZMod 461411)
  · change (2 : ZMod 461411) ^ 461410 = 1
    reduce_mod_char
  · intro q hq hd
    have hfac : 461411 - 1 = (2 * 5 * 46141 : ℕ) := by norm_num
    rw [hfac] at hd
    simp only [hq.dvd_mul, Nat.dvd_prime prime_2, Nat.dvd_prime prime_5, Nat.dvd_prime prime_46141, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl
    · change (2 : ZMod 461411) ^ 230705 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 461411) ^ 92282 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 461411) ^ 10 ≠ 1
      reduce_mod_char; decide

theorem prime_215940349 : Nat.Prime 215940349 := by
  apply lucas_primality 215940349 (6 : ZMod 215940349)
  · change (6 : ZMod 215940349) ^ 215940348 = 1
    reduce_mod_char
  · intro q hq hd
    have hfac : 215940349 - 1 = (2 * 2 * 3 * 3 * 13 * 461411 : ℕ) := by norm_num
    rw [hfac] at hd
    simp only [hq.dvd_mul, Nat.dvd_prime prime_2, Nat.dvd_prime prime_3, Nat.dvd_prime prime_13, Nat.dvd_prime prime_461411, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    · change (6 : ZMod 215940349) ^ 107970174 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 215940349) ^ 107970174 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 215940349) ^ 71980116 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 215940349) ^ 71980116 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 215940349) ^ 16610796 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 215940349) ^ 468 ≠ 1
      reduce_mod_char; decide

theorem prime_31924621196161 : Nat.Prime 31924621196161 := by
  apply lucas_primality 31924621196161 (13 : ZMod 31924621196161)
  · change (13 : ZMod 31924621196161) ^ 31924621196160 = 1
    reduce_mod_char
  · intro q hq hd
    have hfac : 31924621196161 - 1 = (2 * 2 * 2 * 2 * 2 * 2 * 2 * 3 * 5 * 7 * 11 * 215940349 : ℕ) := by norm_num
    rw [hfac] at hd
    simp only [hq.dvd_mul, Nat.dvd_prime prime_2, Nat.dvd_prime prime_3, Nat.dvd_prime prime_5, Nat.dvd_prime prime_7, Nat.dvd_prime prime_11, Nat.dvd_prime prime_215940349, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (13 : ZMod 31924621196161) ^ 15962310598080 ≠ 1
      reduce_mod_char; decide
    · change (13 : ZMod 31924621196161) ^ 15962310598080 ≠ 1
      reduce_mod_char; decide
    · change (13 : ZMod 31924621196161) ^ 15962310598080 ≠ 1
      reduce_mod_char; decide
    · change (13 : ZMod 31924621196161) ^ 15962310598080 ≠ 1
      reduce_mod_char; decide
    · change (13 : ZMod 31924621196161) ^ 15962310598080 ≠ 1
      reduce_mod_char; decide
    · change (13 : ZMod 31924621196161) ^ 15962310598080 ≠ 1
      reduce_mod_char; decide
    · change (13 : ZMod 31924621196161) ^ 15962310598080 ≠ 1
      reduce_mod_char; decide
    · change (13 : ZMod 31924621196161) ^ 10641540398720 ≠ 1
      reduce_mod_char; decide
    · change (13 : ZMod 31924621196161) ^ 6384924239232 ≠ 1
      reduce_mod_char; decide
    · change (13 : ZMod 31924621196161) ^ 4560660170880 ≠ 1
      reduce_mod_char; decide
    · change (13 : ZMod 31924621196161) ^ 2902238290560 ≠ 1
      reduce_mod_char; decide
    · change (13 : ZMod 31924621196161) ^ 147840 ≠ 1
      reduce_mod_char; decide

theorem prime_947 : Nat.Prime 947 := by norm_num

theorem prime_281 : Nat.Prime 281 := by norm_num

theorem prime_5059 : Nat.Prime 5059 := by
  apply lucas_primality 5059 (2 : ZMod 5059)
  · change (2 : ZMod 5059) ^ 5058 = 1
    reduce_mod_char
  · intro q hq hd
    have hfac : 5059 - 1 = (2 * 3 * 3 * 281 : ℕ) := by norm_num
    rw [hfac] at hd
    simp only [hq.dvd_mul, Nat.dvd_prime prime_2, Nat.dvd_prime prime_3, Nat.dvd_prime prime_281, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · change (2 : ZMod 5059) ^ 2529 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 5059) ^ 1686 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 5059) ^ 1686 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 5059) ^ 18 ≠ 1
      reduce_mod_char; decide

theorem prime_2969 : Nat.Prime 2969 := by
  apply lucas_primality 2969 (3 : ZMod 2969)
  · change (3 : ZMod 2969) ^ 2968 = 1
    reduce_mod_char
  · intro q hq hd
    have hfac : 2969 - 1 = (2 * 2 * 2 * 7 * 53 : ℕ) := by norm_num
    rw [hfac] at hd
    simp only [hq.dvd_mul, Nat.dvd_prime prime_2, Nat.dvd_prime prime_7, Nat.dvd_prime prime_53, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · change (3 : ZMod 2969) ^ 1484 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 2969) ^ 1484 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 2969) ^ 1484 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 2969) ^ 424 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 2969) ^ 56 ≠ 1
      reduce_mod_char; decide

theorem prime_23753 : Nat.Prime 23753 := by
  apply lucas_primality 23753 (3 : ZMod 23753)
  · change (3 : ZMod 23753) ^ 23752 = 1
    reduce_mod_char
  · intro q hq hd
    have hfac : 23753 - 1 = (2 * 2 * 2 * 2969 : ℕ) := by norm_num
    rw [hfac] at hd
    simp only [hq.dvd_mul, Nat.dvd_prime prime_2, Nat.dvd_prime prime_2969, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · change (3 : ZMod 23753) ^ 11876 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 23753) ^ 11876 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 23753) ^ 11876 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 23753) ^ 8 ≠ 1
      reduce_mod_char; decide

theorem prime_1365571276429 : Nat.Prime 1365571276429 := by
  apply lucas_primality 1365571276429 (2 : ZMod 1365571276429)
  · change (2 : ZMod 1365571276429) ^ 1365571276428 = 1
    reduce_mod_char
  · intro q hq hd
    have hfac : 1365571276429 - 1 = (2 * 2 * 3 * 947 * 5059 * 23753 : ℕ) := by norm_num
    rw [hfac] at hd
    simp only [hq.dvd_mul, Nat.dvd_prime prime_2, Nat.dvd_prime prime_3, Nat.dvd_prime prime_947, Nat.dvd_prime prime_5059, Nat.dvd_prime prime_23753, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    · change (2 : ZMod 1365571276429) ^ 682785638214 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 1365571276429) ^ 682785638214 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 1365571276429) ^ 455190425476 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 1365571276429) ^ 1441997124 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 1365571276429) ^ 269929092 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 1365571276429) ^ 57490476 ≠ 1
      reduce_mod_char; decide

theorem prime_32773710634297 : Nat.Prime 32773710634297 := by
  apply lucas_primality 32773710634297 (5 : ZMod 32773710634297)
  · change (5 : ZMod 32773710634297) ^ 32773710634296 = 1
    reduce_mod_char
  · intro q hq hd
    have hfac : 32773710634297 - 1 = (2 * 2 * 2 * 3 * 1365571276429 : ℕ) := by norm_num
    rw [hfac] at hd
    simp only [hq.dvd_mul, Nat.dvd_prime prime_2, Nat.dvd_prime prime_3, Nat.dvd_prime prime_1365571276429, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · change (5 : ZMod 32773710634297) ^ 16386855317148 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 32773710634297) ^ 16386855317148 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 32773710634297) ^ 16386855317148 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 32773710634297) ^ 10924570211432 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 32773710634297) ^ 24 ≠ 1
      reduce_mod_char; decide

theorem prime_607 : Nat.Prime 607 := by norm_num

theorem prime_19 : Nat.Prime 19 := by norm_num

theorem prime_79 : Nat.Prime 79 := by norm_num

theorem prime_653 : Nat.Prime 653 := by norm_num

theorem prime_88213771 : Nat.Prime 88213771 := by
  apply lucas_primality 88213771 (2 : ZMod 88213771)
  · change (2 : ZMod 88213771) ^ 88213770 = 1
    reduce_mod_char
  · intro q hq hd
    have hfac : 88213771 - 1 = (2 * 3 * 3 * 5 * 19 * 79 * 653 : ℕ) := by norm_num
    rw [hfac] at hd
    simp only [hq.dvd_mul, Nat.dvd_prime prime_2, Nat.dvd_prime prime_3, Nat.dvd_prime prime_5, Nat.dvd_prime prime_19, Nat.dvd_prime prime_79, Nat.dvd_prime prime_653, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (2 : ZMod 88213771) ^ 44106885 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 88213771) ^ 29404590 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 88213771) ^ 29404590 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 88213771) ^ 17642754 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 88213771) ^ 4642830 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 88213771) ^ 1116630 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 88213771) ^ 135090 ≠ 1
      reduce_mod_char; decide

theorem prime_963823661947 : Nat.Prime 963823661947 := by
  apply lucas_primality 963823661947 (2 : ZMod 963823661947)
  · change (2 : ZMod 963823661947) ^ 963823661946 = 1
    reduce_mod_char
  · intro q hq hd
    have hfac : 963823661947 - 1 = (2 * 3 * 3 * 607 * 88213771 : ℕ) := by norm_num
    rw [hfac] at hd
    simp only [hq.dvd_mul, Nat.dvd_prime prime_2, Nat.dvd_prime prime_3, Nat.dvd_prime prime_607, Nat.dvd_prime prime_88213771, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · change (2 : ZMod 963823661947) ^ 481911830973 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 963823661947) ^ 321274553982 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 963823661947) ^ 321274553982 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 963823661947) ^ 1587847878 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 963823661947) ^ 10926 ≠ 1
      reduce_mod_char; decide

theorem prime_17 : Nat.Prime 17 := by norm_num

theorem prime_139 : Nat.Prime 139 := by norm_num

theorem prime_433 : Nat.Prime 433 := by norm_num

theorem prime_1733 : Nat.Prime 1733 := by
  apply lucas_primality 1733 (2 : ZMod 1733)
  · change (2 : ZMod 1733) ^ 1732 = 1
    reduce_mod_char
  · intro q hq hd
    have hfac : 1733 - 1 = (2 * 2 * 433 : ℕ) := by norm_num
    rw [hfac] at hd
    simp only [hq.dvd_mul, Nat.dvd_prime prime_2, Nat.dvd_prime prime_433, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl
    · change (2 : ZMod 1733) ^ 866 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 1733) ^ 866 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 1733) ^ 4 ≠ 1
      reduce_mod_char; decide

theorem prime_10399 : Nat.Prime 10399 := by
  apply lucas_primality 10399 (6 : ZMod 10399)
  · change (6 : ZMod 10399) ^ 10398 = 1
    reduce_mod_char
  · intro q hq hd
    have hfac : 10399 - 1 = (2 * 3 * 1733 : ℕ) := by norm_num
    rw [hfac] at hd
    simp only [hq.dvd_mul, Nat.dvd_prime prime_2, Nat.dvd_prime prime_3, Nat.dvd_prime prime_1733, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl
    · change (6 : ZMod 10399) ^ 5199 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 10399) ^ 3466 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 10399) ^ 6 ≠ 1
      reduce_mod_char; decide

theorem prime_4695869150701 : Nat.Prime 4695869150701 := by
  apply lucas_primality 4695869150701 (14 : ZMod 4695869150701)
  · change (14 : ZMod 4695869150701) ^ 4695869150700 = 1
    reduce_mod_char
  · intro q hq hd
    have hfac : 4695869150701 - 1 = (2 * 2 * 3 * 5 * 5 * 7 * 7 * 13 * 17 * 139 * 10399 : ℕ) := by norm_num
    rw [hfac] at hd
    simp only [hq.dvd_mul, Nat.dvd_prime prime_2, Nat.dvd_prime prime_3, Nat.dvd_prime prime_5, Nat.dvd_prime prime_7, Nat.dvd_prime prime_13, Nat.dvd_prime prime_17, Nat.dvd_prime prime_139, Nat.dvd_prime prime_10399, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (14 : ZMod 4695869150701) ^ 2347934575350 ≠ 1
      reduce_mod_char; decide
    · change (14 : ZMod 4695869150701) ^ 2347934575350 ≠ 1
      reduce_mod_char; decide
    · change (14 : ZMod 4695869150701) ^ 1565289716900 ≠ 1
      reduce_mod_char; decide
    · change (14 : ZMod 4695869150701) ^ 939173830140 ≠ 1
      reduce_mod_char; decide
    · change (14 : ZMod 4695869150701) ^ 939173830140 ≠ 1
      reduce_mod_char; decide
    · change (14 : ZMod 4695869150701) ^ 670838450100 ≠ 1
      reduce_mod_char; decide
    · change (14 : ZMod 4695869150701) ^ 670838450100 ≠ 1
      reduce_mod_char; decide
    · change (14 : ZMod 4695869150701) ^ 361220703900 ≠ 1
      reduce_mod_char; decide
    · change (14 : ZMod 4695869150701) ^ 276227597100 ≠ 1
      reduce_mod_char; decide
    · change (14 : ZMod 4695869150701) ^ 33783231300 ≠ 1
      reduce_mod_char; decide
    · change (14 : ZMod 4695869150701) ^ 451569300 ≠ 1
      reduce_mod_char; decide

theorem prime_97 : Nat.Prime 97 := by norm_num

theorem prime_113 : Nat.Prime 113 := by norm_num

theorem prime_383297 : Nat.Prime 383297 := by
  apply lucas_primality 383297 (5 : ZMod 383297)
  · change (5 : ZMod 383297) ^ 383296 = 1
    reduce_mod_char
  · intro q hq hd
    have hfac : 383297 - 1 = (2 * 2 * 2 * 2 * 2 * 2 * 53 * 113 : ℕ) := by norm_num
    rw [hfac] at hd
    simp only [hq.dvd_mul, Nat.dvd_prime prime_2, Nat.dvd_prime prime_53, Nat.dvd_prime prime_113, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (5 : ZMod 383297) ^ 191648 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 383297) ^ 191648 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 383297) ^ 191648 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 383297) ^ 191648 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 383297) ^ 191648 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 383297) ^ 191648 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 383297) ^ 7232 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 383297) ^ 3392 ≠ 1
      reduce_mod_char; decide

theorem prime_2299783 : Nat.Prime 2299783 := by
  apply lucas_primality 2299783 (13 : ZMod 2299783)
  · change (13 : ZMod 2299783) ^ 2299782 = 1
    reduce_mod_char
  · intro q hq hd
    have hfac : 2299783 - 1 = (2 * 3 * 383297 : ℕ) := by norm_num
    rw [hfac] at hd
    simp only [hq.dvd_mul, Nat.dvd_prime prime_2, Nat.dvd_prime prime_3, Nat.dvd_prime prime_383297, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl
    · change (13 : ZMod 2299783) ^ 1149891 ≠ 1
      reduce_mod_char; decide
    · change (13 : ZMod 2299783) ^ 766594 ≠ 1
      reduce_mod_char; decide
    · change (13 : ZMod 2299783) ^ 6 ≠ 1
      reduce_mod_char; decide

theorem prime_29446421533 : Nat.Prime 29446421533 := by
  apply lucas_primality 29446421533 (2 : ZMod 29446421533)
  · change (2 : ZMod 29446421533) ^ 29446421532 = 1
    reduce_mod_char
  · intro q hq hd
    have hfac : 29446421533 - 1 = (2 * 2 * 3 * 11 * 97 * 2299783 : ℕ) := by norm_num
    rw [hfac] at hd
    simp only [hq.dvd_mul, Nat.dvd_prime prime_2, Nat.dvd_prime prime_3, Nat.dvd_prime prime_11, Nat.dvd_prime prime_97, Nat.dvd_prime prime_2299783, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    · change (2 : ZMod 29446421533) ^ 14723210766 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 29446421533) ^ 14723210766 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 29446421533) ^ 9815473844 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 29446421533) ^ 2676947412 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 29446421533) ^ 303571356 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 29446421533) ^ 12804 ≠ 1
      reduce_mod_char; decide

theorem prime_10365140379617 : Nat.Prime 10365140379617 := by
  apply lucas_primality 10365140379617 (3 : ZMod 10365140379617)
  · change (3 : ZMod 10365140379617) ^ 10365140379616 = 1
    reduce_mod_char
  · intro q hq hd
    have hfac : 10365140379617 - 1 = (2 * 2 * 2 * 2 * 2 * 11 * 29446421533 : ℕ) := by norm_num
    rw [hfac] at hd
    simp only [hq.dvd_mul, Nat.dvd_prime prime_2, Nat.dvd_prime prime_11, Nat.dvd_prime prime_29446421533, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (3 : ZMod 10365140379617) ^ 5182570189808 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 10365140379617) ^ 5182570189808 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 10365140379617) ^ 5182570189808 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 10365140379617) ^ 5182570189808 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 10365140379617) ^ 5182570189808 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 10365140379617) ^ 942285489056 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 10365140379617) ^ 352 ≠ 1
      reduce_mod_char; decide

theorem prime_37 : Nat.Prime 37 := by norm_num

theorem prime_151 : Nat.Prime 151 := by norm_num

theorem prime_3701 : Nat.Prime 3701 := by
  apply lucas_primality 3701 (2 : ZMod 3701)
  · change (2 : ZMod 3701) ^ 3700 = 1
    reduce_mod_char
  · intro q hq hd
    have hfac : 3701 - 1 = (2 * 2 * 5 * 5 * 37 : ℕ) := by norm_num
    rw [hfac] at hd
    simp only [hq.dvd_mul, Nat.dvd_prime prime_2, Nat.dvd_prime prime_5, Nat.dvd_prime prime_37, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · change (2 : ZMod 3701) ^ 1850 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 3701) ^ 1850 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 3701) ^ 740 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 3701) ^ 740 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 3701) ^ 100 ≠ 1
      reduce_mod_char; decide

theorem prime_22228207 : Nat.Prime 22228207 := by
  apply lucas_primality 22228207 (5 : ZMod 22228207)
  · change (5 : ZMod 22228207) ^ 22228206 = 1
    reduce_mod_char
  · intro q hq hd
    have hfac : 22228207 - 1 = (2 * 3 * 7 * 11 * 13 * 3701 : ℕ) := by norm_num
    rw [hfac] at hd
    simp only [hq.dvd_mul, Nat.dvd_prime prime_2, Nat.dvd_prime prime_3, Nat.dvd_prime prime_7, Nat.dvd_prime prime_11, Nat.dvd_prime prime_13, Nat.dvd_prime prime_3701, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    · change (5 : ZMod 22228207) ^ 11114103 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 22228207) ^ 7409402 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 22228207) ^ 3175458 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 22228207) ^ 2020746 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 22228207) ^ 1709862 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 22228207) ^ 6006 ≠ 1
      reduce_mod_char; decide

theorem prime_15399435071117 : Nat.Prime 15399435071117 := by
  apply lucas_primality 15399435071117 (2 : ZMod 15399435071117)
  · change (2 : ZMod 15399435071117) ^ 15399435071116 = 1
    reduce_mod_char
  · intro q hq hd
    have hfac : 15399435071117 - 1 = (2 * 2 * 31 * 37 * 151 * 22228207 : ℕ) := by norm_num
    rw [hfac] at hd
    simp only [hq.dvd_mul, Nat.dvd_prime prime_2, Nat.dvd_prime prime_31, Nat.dvd_prime prime_37, Nat.dvd_prime prime_151, Nat.dvd_prime prime_22228207, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    · change (2 : ZMod 15399435071117) ^ 7699717535558 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 15399435071117) ^ 7699717535558 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 15399435071117) ^ 496755970036 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 15399435071117) ^ 416200947868 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 15399435071117) ^ 101983013716 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 15399435071117) ^ 692788 ≠ 1
      reduce_mod_char; decide

theorem prime_101 : Nat.Prime 101 := by norm_num

theorem prime_137 : Nat.Prime 137 := by norm_num

theorem prime_499 : Nat.Prime 499 := by norm_num

theorem prime_136727 : Nat.Prime 136727 := by
  apply lucas_primality 136727 (5 : ZMod 136727)
  · change (5 : ZMod 136727) ^ 136726 = 1
    reduce_mod_char
  · intro q hq hd
    have hfac : 136727 - 1 = (2 * 137 * 499 : ℕ) := by norm_num
    rw [hfac] at hd
    simp only [hq.dvd_mul, Nat.dvd_prime prime_2, Nat.dvd_prime prime_137, Nat.dvd_prime prime_499, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl
    · change (5 : ZMod 136727) ^ 68363 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 136727) ^ 998 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 136727) ^ 274 ≠ 1
      reduce_mod_char; decide

theorem prime_1914179 : Nat.Prime 1914179 := by
  apply lucas_primality 1914179 (2 : ZMod 1914179)
  · change (2 : ZMod 1914179) ^ 1914178 = 1
    reduce_mod_char
  · intro q hq hd
    have hfac : 1914179 - 1 = (2 * 7 * 136727 : ℕ) := by norm_num
    rw [hfac] at hd
    simp only [hq.dvd_mul, Nat.dvd_prime prime_2, Nat.dvd_prime prime_7, Nat.dvd_prime prime_136727, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl
    · change (2 : ZMod 1914179) ^ 957089 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 1914179) ^ 273454 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 1914179) ^ 14 ≠ 1
      reduce_mod_char; decide

theorem prime_3828359 : Nat.Prime 3828359 := by
  apply lucas_primality 3828359 (13 : ZMod 3828359)
  · change (13 : ZMod 3828359) ^ 3828358 = 1
    reduce_mod_char
  · intro q hq hd
    have hfac : 3828359 - 1 = (2 * 1914179 : ℕ) := by norm_num
    rw [hfac] at hd
    simp only [hq.dvd_mul, Nat.dvd_prime prime_2, Nat.dvd_prime prime_1914179, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl
    · change (13 : ZMod 3828359) ^ 1914179 ≠ 1
      reduce_mod_char; decide
    · change (13 : ZMod 3828359) ^ 2 ≠ 1
      reduce_mod_char; decide

theorem prime_18770229788897 : Nat.Prime 18770229788897 := by
  apply lucas_primality 18770229788897 (3 : ZMod 18770229788897)
  · change (3 : ZMod 18770229788897) ^ 18770229788896 = 1
    reduce_mod_char
  · intro q hq hd
    have hfac : 18770229788897 - 1 = (2 * 2 * 2 * 2 * 2 * 37 * 41 * 101 * 3828359 : ℕ) := by norm_num
    rw [hfac] at hd
    simp only [hq.dvd_mul, Nat.dvd_prime prime_2, Nat.dvd_prime prime_37, Nat.dvd_prime prime_41, Nat.dvd_prime prime_101, Nat.dvd_prime prime_3828359, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (3 : ZMod 18770229788897) ^ 9385114894448 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 18770229788897) ^ 9385114894448 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 18770229788897) ^ 9385114894448 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 18770229788897) ^ 9385114894448 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 18770229788897) ^ 9385114894448 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 18770229788897) ^ 507303507808 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 18770229788897) ^ 457810482656 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 18770229788897) ^ 185843859296 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 18770229788897) ^ 4902944 ≠ 1
      reduce_mod_char; decide

theorem prime_349 : Nat.Prime 349 := by norm_num

theorem prime_23 : Nat.Prime 23 := by norm_num

theorem prime_8363 : Nat.Prime 8363 := by
  apply lucas_primality 8363 (2 : ZMod 8363)
  · change (2 : ZMod 8363) ^ 8362 = 1
    reduce_mod_char
  · intro q hq hd
    have hfac : 8363 - 1 = (2 * 37 * 113 : ℕ) := by norm_num
    rw [hfac] at hd
    simp only [hq.dvd_mul, Nat.dvd_prime prime_2, Nat.dvd_prime prime_37, Nat.dvd_prime prime_113, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl
    · change (2 : ZMod 8363) ^ 4181 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 8363) ^ 226 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 8363) ^ 74 ≠ 1
      reduce_mod_char; decide

theorem prime_1413765151 : Nat.Prime 1413765151 := by
  apply lucas_primality 1413765151 (3 : ZMod 1413765151)
  · change (3 : ZMod 1413765151) ^ 1413765150 = 1
    reduce_mod_char
  · intro q hq hd
    have hfac : 1413765151 - 1 = (2 * 3 * 5 * 5 * 7 * 7 * 23 * 8363 : ℕ) := by norm_num
    rw [hfac] at hd
    simp only [hq.dvd_mul, Nat.dvd_prime prime_2, Nat.dvd_prime prime_3, Nat.dvd_prime prime_5, Nat.dvd_prime prime_7, Nat.dvd_prime prime_23, Nat.dvd_prime prime_8363, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (3 : ZMod 1413765151) ^ 706882575 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 1413765151) ^ 471255050 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 1413765151) ^ 282753030 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 1413765151) ^ 282753030 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 1413765151) ^ 201966450 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 1413765151) ^ 201966450 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 1413765151) ^ 61468050 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 1413765151) ^ 169050 ≠ 1
      reduce_mod_char; decide

theorem prime_20722969583359 : Nat.Prime 20722969583359 := by
  apply lucas_primality 20722969583359 (6 : ZMod 20722969583359)
  · change (6 : ZMod 20722969583359) ^ 20722969583358 = 1
    reduce_mod_char
  · intro q hq hd
    have hfac : 20722969583359 - 1 = (2 * 3 * 7 * 349 * 1413765151 : ℕ) := by norm_num
    rw [hfac] at hd
    simp only [hq.dvd_mul, Nat.dvd_prime prime_2, Nat.dvd_prime prime_3, Nat.dvd_prime prime_7, Nat.dvd_prime prime_349, Nat.dvd_prime prime_1413765151, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · change (6 : ZMod 20722969583359) ^ 10361484791679 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 20722969583359) ^ 6907656527786 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 20722969583359) ^ 2960424226194 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 20722969583359) ^ 59378136342 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 20722969583359) ^ 14658 ≠ 1
      reduce_mod_char; decide

end Oppermann
