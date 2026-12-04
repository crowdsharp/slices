import Oppermann.Primes

/-! Table 7 primality and auxiliary Lucas certificates. -/
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
namespace Subcubic
open Oppermann

theorem prime_241 : Nat.Prime 241 := by norm_num

theorem prime_26801611 : Nat.Prime 26801611 := by
  apply lucas_primality 26801611 (3 : ZMod 26801611)
  · change (3 : ZMod 26801611) ^ 26801610 = 1
    reduce_mod_char
  · intro q hq hd
    have hfac : 26801611 - 1 = (2 * 3 * 5 * 11 * 241 * 337 : ℕ) := by norm_num
    rw [hfac] at hd
    simp only [hq.dvd_mul, Nat.dvd_prime prime_2, Nat.dvd_prime prime_3, Nat.dvd_prime prime_5, Nat.dvd_prime prime_11, Nat.dvd_prime prime_241, Nat.dvd_prime prime_337, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    · change (3 : ZMod 26801611) ^ 13400805 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 26801611) ^ 8933870 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 26801611) ^ 5360322 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 26801611) ^ 2436510 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 26801611) ^ 111210 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 26801611) ^ 79530 ≠ 1
      reduce_mod_char; decide

theorem prime_66413373596783 : Nat.Prime 66413373596783 := by
  apply lucas_primality 66413373596783 (5 : ZMod 66413373596783)
  · change (5 : ZMod 66413373596783) ^ 66413373596782 = 1
    reduce_mod_char
  · intro q hq hd
    have hfac : 66413373596783 - 1 = (2 * 53 * 97 * 241 * 26801611 : ℕ) := by norm_num
    rw [hfac] at hd
    simp only [hq.dvd_mul, Nat.dvd_prime prime_2, Nat.dvd_prime prime_53, Nat.dvd_prime prime_97, Nat.dvd_prime prime_241, Nat.dvd_prime prime_26801611, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · change (5 : ZMod 66413373596783) ^ 33206686798391 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 66413373596783) ^ 1253082520694 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 66413373596783) ^ 684673954606 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 66413373596783) ^ 275574164302 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 66413373596783) ^ 2477962 ≠ 1
      reduce_mod_char; decide

theorem prime_2539 : Nat.Prime 2539 := by
  apply lucas_primality 2539 (2 : ZMod 2539)
  · change (2 : ZMod 2539) ^ 2538 = 1
    reduce_mod_char
  · intro q hq hd
    have hfac : 2539 - 1 = (2 * 3 * 3 * 3 * 47 : ℕ) := by norm_num
    rw [hfac] at hd
    simp only [hq.dvd_mul, Nat.dvd_prime prime_2, Nat.dvd_prime prime_3, Nat.dvd_prime prime_47, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · change (2 : ZMod 2539) ^ 1269 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 2539) ^ 846 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 2539) ^ 846 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 2539) ^ 846 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 2539) ^ 54 ≠ 1
      reduce_mod_char; decide

theorem prime_67 : Nat.Prime 67 := by norm_num

theorem prime_311 : Nat.Prime 311 := by norm_num

theorem prime_631 : Nat.Prime 631 := by norm_num

theorem prime_105185177 : Nat.Prime 105185177 := by
  apply lucas_primality 105185177 (3 : ZMod 105185177)
  · change (3 : ZMod 105185177) ^ 105185176 = 1
    reduce_mod_char
  · intro q hq hd
    have hfac : 105185177 - 1 = (2 * 2 * 2 * 67 * 311 * 631 : ℕ) := by norm_num
    rw [hfac] at hd
    simp only [hq.dvd_mul, Nat.dvd_prime prime_2, Nat.dvd_prime prime_67, Nat.dvd_prime prime_311, Nat.dvd_prime prime_631, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    · change (3 : ZMod 105185177) ^ 52592588 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 105185177) ^ 52592588 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 105185177) ^ 52592588 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 105185177) ^ 1569928 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 105185177) ^ 338216 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 105185177) ^ 166696 ≠ 1
      reduce_mod_char; decide

theorem prime_94541068198663 : Nat.Prime 94541068198663 := by
  apply lucas_primality 94541068198663 (3 : ZMod 94541068198663)
  · change (3 : ZMod 94541068198663) ^ 94541068198662 = 1
    reduce_mod_char
  · intro q hq hd
    have hfac : 94541068198663 - 1 = (2 * 3 * 59 * 2539 * 105185177 : ℕ) := by norm_num
    rw [hfac] at hd
    simp only [hq.dvd_mul, Nat.dvd_prime prime_2, Nat.dvd_prime prime_3, Nat.dvd_prime prime_59, Nat.dvd_prime prime_2539, Nat.dvd_prime prime_105185177, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · change (3 : ZMod 94541068198663) ^ 47270534099331 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 94541068198663) ^ 31513689399554 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 94541068198663) ^ 1602390986418 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 94541068198663) ^ 37235552658 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 94541068198663) ^ 898806 ≠ 1
      reduce_mod_char; decide

theorem prime_29 : Nat.Prime 29 := by norm_num

theorem prime_2437 : Nat.Prime 2437 := by
  apply lucas_primality 2437 (2 : ZMod 2437)
  · change (2 : ZMod 2437) ^ 2436 = 1
    reduce_mod_char
  · intro q hq hd
    have hfac : 2437 - 1 = (2 * 2 * 3 * 7 * 29 : ℕ) := by norm_num
    rw [hfac] at hd
    simp only [hq.dvd_mul, Nat.dvd_prime prime_2, Nat.dvd_prime prime_3, Nat.dvd_prime prime_7, Nat.dvd_prime prime_29, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · change (2 : ZMod 2437) ^ 1218 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 2437) ^ 1218 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 2437) ^ 812 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 2437) ^ 348 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 2437) ^ 84 ≠ 1
      reduce_mod_char; decide

theorem prime_3253 : Nat.Prime 3253 := by
  apply lucas_primality 3253 (2 : ZMod 3253)
  · change (2 : ZMod 3253) ^ 3252 = 1
    reduce_mod_char
  · intro q hq hd
    have hfac : 3253 - 1 = (2 * 2 * 3 * 271 : ℕ) := by norm_num
    rw [hfac] at hd
    simp only [hq.dvd_mul, Nat.dvd_prime prime_2, Nat.dvd_prime prime_3, Nat.dvd_prime prime_271, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · change (2 : ZMod 3253) ^ 1626 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 3253) ^ 1626 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 3253) ^ 1084 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 3253) ^ 12 ≠ 1
      reduce_mod_char; decide

theorem prime_192857359 : Nat.Prime 192857359 := by
  apply lucas_primality 192857359 (15 : ZMod 192857359)
  · change (15 : ZMod 192857359) ^ 192857358 = 1
    reduce_mod_char
  · intro q hq hd
    have hfac : 192857359 - 1 = (2 * 3 * 41 * 241 * 3253 : ℕ) := by norm_num
    rw [hfac] at hd
    simp only [hq.dvd_mul, Nat.dvd_prime prime_2, Nat.dvd_prime prime_3, Nat.dvd_prime prime_41, Nat.dvd_prime prime_241, Nat.dvd_prime prime_3253, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · change (15 : ZMod 192857359) ^ 96428679 ≠ 1
      reduce_mod_char; decide
    · change (15 : ZMod 192857359) ^ 64285786 ≠ 1
      reduce_mod_char; decide
    · change (15 : ZMod 192857359) ^ 4703838 ≠ 1
      reduce_mod_char; decide
    · change (15 : ZMod 192857359) ^ 800238 ≠ 1
      reduce_mod_char; decide
    · change (15 : ZMod 192857359) ^ 59286 ≠ 1
      reduce_mod_char; decide

theorem prime_771429437 : Nat.Prime 771429437 := by
  apply lucas_primality 771429437 (2 : ZMod 771429437)
  · change (2 : ZMod 771429437) ^ 771429436 = 1
    reduce_mod_char
  · intro q hq hd
    have hfac : 771429437 - 1 = (2 * 2 * 192857359 : ℕ) := by norm_num
    rw [hfac] at hd
    simp only [hq.dvd_mul, Nat.dvd_prime prime_2, Nat.dvd_prime prime_192857359, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl
    · change (2 : ZMod 771429437) ^ 385714718 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 771429437) ^ 385714718 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 771429437) ^ 4 ≠ 1
      reduce_mod_char; decide

theorem prime_112798412278141 : Nat.Prime 112798412278141 := by
  apply lucas_primality 112798412278141 (13 : ZMod 112798412278141)
  · change (13 : ZMod 112798412278141) ^ 112798412278140 = 1
    reduce_mod_char
  · intro q hq hd
    have hfac : 112798412278141 - 1 = (2 * 2 * 3 * 5 * 2437 * 771429437 : ℕ) := by norm_num
    rw [hfac] at hd
    simp only [hq.dvd_mul, Nat.dvd_prime prime_2, Nat.dvd_prime prime_3, Nat.dvd_prime prime_5, Nat.dvd_prime prime_2437, Nat.dvd_prime prime_771429437, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    · change (13 : ZMod 112798412278141) ^ 56399206139070 ≠ 1
      reduce_mod_char; decide
    · change (13 : ZMod 112798412278141) ^ 56399206139070 ≠ 1
      reduce_mod_char; decide
    · change (13 : ZMod 112798412278141) ^ 37599470759380 ≠ 1
      reduce_mod_char; decide
    · change (13 : ZMod 112798412278141) ^ 22559682455628 ≠ 1
      reduce_mod_char; decide
    · change (13 : ZMod 112798412278141) ^ 46285766220 ≠ 1
      reduce_mod_char; decide
    · change (13 : ZMod 112798412278141) ^ 146220 ≠ 1
      reduce_mod_char; decide

theorem prime_3301 : Nat.Prime 3301 := by
  apply lucas_primality 3301 (6 : ZMod 3301)
  · change (6 : ZMod 3301) ^ 3300 = 1
    reduce_mod_char
  · intro q hq hd
    have hfac : 3301 - 1 = (2 * 2 * 3 * 5 * 5 * 11 : ℕ) := by norm_num
    rw [hfac] at hd
    simp only [hq.dvd_mul, Nat.dvd_prime prime_2, Nat.dvd_prime prime_3, Nat.dvd_prime prime_5, Nat.dvd_prime prime_11, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    · change (6 : ZMod 3301) ^ 1650 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 3301) ^ 1650 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 3301) ^ 1100 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 3301) ^ 660 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 3301) ^ 660 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 3301) ^ 300 ≠ 1
      reduce_mod_char; decide

theorem prime_191459 : Nat.Prime 191459 := by
  apply lucas_primality 191459 (2 : ZMod 191459)
  · change (2 : ZMod 191459) ^ 191458 = 1
    reduce_mod_char
  · intro q hq hd
    have hfac : 191459 - 1 = (2 * 29 * 3301 : ℕ) := by norm_num
    rw [hfac] at hd
    simp only [hq.dvd_mul, Nat.dvd_prime prime_2, Nat.dvd_prime prime_29, Nat.dvd_prime prime_3301, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl
    · change (2 : ZMod 191459) ^ 95729 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 191459) ^ 6602 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 191459) ^ 58 ≠ 1
      reduce_mod_char; decide

theorem prime_1151 : Nat.Prime 1151 := by
  apply lucas_primality 1151 (17 : ZMod 1151)
  · change (17 : ZMod 1151) ^ 1150 = 1
    reduce_mod_char
  · intro q hq hd
    have hfac : 1151 - 1 = (2 * 5 * 5 * 23 : ℕ) := by norm_num
    rw [hfac] at hd
    simp only [hq.dvd_mul, Nat.dvd_prime prime_2, Nat.dvd_prime prime_5, Nat.dvd_prime prime_23, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · change (17 : ZMod 1151) ^ 575 ≠ 1
      reduce_mod_char; decide
    · change (17 : ZMod 1151) ^ 230 ≠ 1
      reduce_mod_char; decide
    · change (17 : ZMod 1151) ^ 230 ≠ 1
      reduce_mod_char; decide
    · change (17 : ZMod 1151) ^ 50 ≠ 1
      reduce_mod_char; decide

theorem prime_837929 : Nat.Prime 837929 := by
  apply lucas_primality 837929 (3 : ZMod 837929)
  · change (3 : ZMod 837929) ^ 837928 = 1
    reduce_mod_char
  · intro q hq hd
    have hfac : 837929 - 1 = (2 * 2 * 2 * 7 * 13 * 1151 : ℕ) := by norm_num
    rw [hfac] at hd
    simp only [hq.dvd_mul, Nat.dvd_prime prime_2, Nat.dvd_prime prime_7, Nat.dvd_prime prime_13, Nat.dvd_prime prime_1151, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    · change (3 : ZMod 837929) ^ 418964 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 837929) ^ 418964 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 837929) ^ 418964 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 837929) ^ 119704 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 837929) ^ 64456 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 837929) ^ 728 ≠ 1
      reduce_mod_char; decide

theorem prime_123209509179649 : Nat.Prime 123209509179649 := by
  apply lucas_primality 123209509179649 (11 : ZMod 123209509179649)
  · change (11 : ZMod 123209509179649) ^ 123209509179648 = 1
    reduce_mod_char
  · intro q hq hd
    have hfac : 123209509179649 - 1 = (2 * 2 * 2 * 2 * 2 * 2 * 2 * 2 * 3 * 191459 * 837929 : ℕ) := by norm_num
    rw [hfac] at hd
    simp only [hq.dvd_mul, Nat.dvd_prime prime_2, Nat.dvd_prime prime_3, Nat.dvd_prime prime_191459, Nat.dvd_prime prime_837929, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (11 : ZMod 123209509179649) ^ 61604754589824 ≠ 1
      reduce_mod_char; decide
    · change (11 : ZMod 123209509179649) ^ 61604754589824 ≠ 1
      reduce_mod_char; decide
    · change (11 : ZMod 123209509179649) ^ 61604754589824 ≠ 1
      reduce_mod_char; decide
    · change (11 : ZMod 123209509179649) ^ 61604754589824 ≠ 1
      reduce_mod_char; decide
    · change (11 : ZMod 123209509179649) ^ 61604754589824 ≠ 1
      reduce_mod_char; decide
    · change (11 : ZMod 123209509179649) ^ 61604754589824 ≠ 1
      reduce_mod_char; decide
    · change (11 : ZMod 123209509179649) ^ 61604754589824 ≠ 1
      reduce_mod_char; decide
    · change (11 : ZMod 123209509179649) ^ 61604754589824 ≠ 1
      reduce_mod_char; decide
    · change (11 : ZMod 123209509179649) ^ 41069836393216 ≠ 1
      reduce_mod_char; decide
    · change (11 : ZMod 123209509179649) ^ 643529472 ≠ 1
      reduce_mod_char; decide
    · change (11 : ZMod 123209509179649) ^ 147040512 ≠ 1
      reduce_mod_char; decide

theorem prime_1553 : Nat.Prime 1553 := by
  apply lucas_primality 1553 (3 : ZMod 1553)
  · change (3 : ZMod 1553) ^ 1552 = 1
    reduce_mod_char
  · intro q hq hd
    have hfac : 1553 - 1 = (2 * 2 * 2 * 2 * 97 : ℕ) := by norm_num
    rw [hfac] at hd
    simp only [hq.dvd_mul, Nat.dvd_prime prime_2, Nat.dvd_prime prime_97, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · change (3 : ZMod 1553) ^ 776 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 1553) ^ 776 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 1553) ^ 776 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 1553) ^ 776 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 1553) ^ 16 ≠ 1
      reduce_mod_char; decide

theorem prime_3691 : Nat.Prime 3691 := by
  apply lucas_primality 3691 (2 : ZMod 3691)
  · change (2 : ZMod 3691) ^ 3690 = 1
    reduce_mod_char
  · intro q hq hd
    have hfac : 3691 - 1 = (2 * 3 * 3 * 5 * 41 : ℕ) := by norm_num
    rw [hfac] at hd
    simp only [hq.dvd_mul, Nat.dvd_prime prime_2, Nat.dvd_prime prime_3, Nat.dvd_prime prime_5, Nat.dvd_prime prime_41, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · change (2 : ZMod 3691) ^ 1845 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 3691) ^ 1230 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 3691) ^ 1230 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 3691) ^ 738 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 3691) ^ 90 ≠ 1
      reduce_mod_char; decide

theorem prime_44293 : Nat.Prime 44293 := by
  apply lucas_primality 44293 (2 : ZMod 44293)
  · change (2 : ZMod 44293) ^ 44292 = 1
    reduce_mod_char
  · intro q hq hd
    have hfac : 44293 - 1 = (2 * 2 * 3 * 3691 : ℕ) := by norm_num
    rw [hfac] at hd
    simp only [hq.dvd_mul, Nat.dvd_prime prime_2, Nat.dvd_prime prime_3, Nat.dvd_prime prime_3691, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · change (2 : ZMod 44293) ^ 22146 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 44293) ^ 22146 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 44293) ^ 14764 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 44293) ^ 12 ≠ 1
      reduce_mod_char; decide

theorem prime_177173 : Nat.Prime 177173 := by
  apply lucas_primality 177173 (2 : ZMod 177173)
  · change (2 : ZMod 177173) ^ 177172 = 1
    reduce_mod_char
  · intro q hq hd
    have hfac : 177173 - 1 = (2 * 2 * 44293 : ℕ) := by norm_num
    rw [hfac] at hd
    simp only [hq.dvd_mul, Nat.dvd_prime prime_2, Nat.dvd_prime prime_44293, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl
    · change (2 : ZMod 177173) ^ 88586 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 177173) ^ 88586 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 177173) ^ 4 ≠ 1
      reduce_mod_char; decide

theorem prime_2763898801 : Nat.Prime 2763898801 := by
  apply lucas_primality 2763898801 (17 : ZMod 2763898801)
  · change (17 : ZMod 2763898801) ^ 2763898800 = 1
    reduce_mod_char
  · intro q hq hd
    have hfac : 2763898801 - 1 = (2 * 2 * 2 * 2 * 3 * 5 * 5 * 13 * 177173 : ℕ) := by norm_num
    rw [hfac] at hd
    simp only [hq.dvd_mul, Nat.dvd_prime prime_2, Nat.dvd_prime prime_3, Nat.dvd_prime prime_5, Nat.dvd_prime prime_13, Nat.dvd_prime prime_177173, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (17 : ZMod 2763898801) ^ 1381949400 ≠ 1
      reduce_mod_char; decide
    · change (17 : ZMod 2763898801) ^ 1381949400 ≠ 1
      reduce_mod_char; decide
    · change (17 : ZMod 2763898801) ^ 1381949400 ≠ 1
      reduce_mod_char; decide
    · change (17 : ZMod 2763898801) ^ 1381949400 ≠ 1
      reduce_mod_char; decide
    · change (17 : ZMod 2763898801) ^ 921299600 ≠ 1
      reduce_mod_char; decide
    · change (17 : ZMod 2763898801) ^ 552779760 ≠ 1
      reduce_mod_char; decide
    · change (17 : ZMod 2763898801) ^ 552779760 ≠ 1
      reduce_mod_char; decide
    · change (17 : ZMod 2763898801) ^ 212607600 ≠ 1
      reduce_mod_char; decide
    · change (17 : ZMod 2763898801) ^ 15600 ≠ 1
      reduce_mod_char; decide

theorem prime_128770045138591 : Nat.Prime 128770045138591 := by
  apply lucas_primality 128770045138591 (3 : ZMod 128770045138591)
  · change (3 : ZMod 128770045138591) ^ 128770045138590 = 1
    reduce_mod_char
  · intro q hq hd
    have hfac : 128770045138591 - 1 = (2 * 3 * 5 * 1553 * 2763898801 : ℕ) := by norm_num
    rw [hfac] at hd
    simp only [hq.dvd_mul, Nat.dvd_prime prime_2, Nat.dvd_prime prime_3, Nat.dvd_prime prime_5, Nat.dvd_prime prime_1553, Nat.dvd_prime prime_2763898801, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · change (3 : ZMod 128770045138591) ^ 64385022569295 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 128770045138591) ^ 42923348379530 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 128770045138591) ^ 25754009027718 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 128770045138591) ^ 82916964030 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 128770045138591) ^ 46590 ≠ 1
      reduce_mod_char; decide

theorem prime_263 : Nat.Prime 263 := by norm_num

theorem prime_169373 : Nat.Prime 169373 := by
  apply lucas_primality 169373 (5 : ZMod 169373)
  · change (5 : ZMod 169373) ^ 169372 = 1
    reduce_mod_char
  · intro q hq hd
    have hfac : 169373 - 1 = (2 * 2 * 7 * 23 * 263 : ℕ) := by norm_num
    rw [hfac] at hd
    simp only [hq.dvd_mul, Nat.dvd_prime prime_2, Nat.dvd_prime prime_7, Nat.dvd_prime prime_23, Nat.dvd_prime prime_263, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · change (5 : ZMod 169373) ^ 84686 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 169373) ^ 84686 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 169373) ^ 24196 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 169373) ^ 7364 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 169373) ^ 644 ≠ 1
      reduce_mod_char; decide

theorem prime_338747 : Nat.Prime 338747 := by
  apply lucas_primality 338747 (2 : ZMod 338747)
  · change (2 : ZMod 338747) ^ 338746 = 1
    reduce_mod_char
  · intro q hq hd
    have hfac : 338747 - 1 = (2 * 169373 : ℕ) := by norm_num
    rw [hfac] at hd
    simp only [hq.dvd_mul, Nat.dvd_prime prime_2, Nat.dvd_prime prime_169373, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl
    · change (2 : ZMod 338747) ^ 169373 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 338747) ^ 2 ≠ 1
      reduce_mod_char; decide

theorem prime_5783 : Nat.Prime 5783 := by
  apply lucas_primality 5783 (7 : ZMod 5783)
  · change (7 : ZMod 5783) ^ 5782 = 1
    reduce_mod_char
  · intro q hq hd
    have hfac : 5783 - 1 = (2 * 7 * 7 * 59 : ℕ) := by norm_num
    rw [hfac] at hd
    simp only [hq.dvd_mul, Nat.dvd_prime prime_2, Nat.dvd_prime prime_7, Nat.dvd_prime prime_59, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · change (7 : ZMod 5783) ^ 2891 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 5783) ^ 826 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 5783) ^ 826 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 5783) ^ 98 ≠ 1
      reduce_mod_char; decide

theorem prime_242887 : Nat.Prime 242887 := by
  apply lucas_primality 242887 (3 : ZMod 242887)
  · change (3 : ZMod 242887) ^ 242886 = 1
    reduce_mod_char
  · intro q hq hd
    have hfac : 242887 - 1 = (2 * 3 * 7 * 5783 : ℕ) := by norm_num
    rw [hfac] at hd
    simp only [hq.dvd_mul, Nat.dvd_prime prime_2, Nat.dvd_prime prime_3, Nat.dvd_prime prime_7, Nat.dvd_prime prime_5783, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · change (3 : ZMod 242887) ^ 121443 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 242887) ^ 80962 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 242887) ^ 34698 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 242887) ^ 42 ≠ 1
      reduce_mod_char; decide

theorem prime_971549 : Nat.Prime 971549 := by
  apply lucas_primality 971549 (2 : ZMod 971549)
  · change (2 : ZMod 971549) ^ 971548 = 1
    reduce_mod_char
  · intro q hq hd
    have hfac : 971549 - 1 = (2 * 2 * 242887 : ℕ) := by norm_num
    rw [hfac] at hd
    simp only [hq.dvd_mul, Nat.dvd_prime prime_2, Nat.dvd_prime prime_242887, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl
    · change (2 : ZMod 971549) ^ 485774 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 971549) ^ 485774 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 971549) ^ 4 ≠ 1
      reduce_mod_char; decide

theorem prime_131643723641201 : Nat.Prime 131643723641201 := by
  apply lucas_primality 131643723641201 (11 : ZMod 131643723641201)
  · change (11 : ZMod 131643723641201) ^ 131643723641200 = 1
    reduce_mod_char
  · intro q hq hd
    have hfac : 131643723641201 - 1 = (2 * 2 * 2 * 2 * 5 * 5 * 338747 * 971549 : ℕ) := by norm_num
    rw [hfac] at hd
    simp only [hq.dvd_mul, Nat.dvd_prime prime_2, Nat.dvd_prime prime_5, Nat.dvd_prime prime_338747, Nat.dvd_prime prime_971549, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (11 : ZMod 131643723641201) ^ 65821861820600 ≠ 1
      reduce_mod_char; decide
    · change (11 : ZMod 131643723641201) ^ 65821861820600 ≠ 1
      reduce_mod_char; decide
    · change (11 : ZMod 131643723641201) ^ 65821861820600 ≠ 1
      reduce_mod_char; decide
    · change (11 : ZMod 131643723641201) ^ 65821861820600 ≠ 1
      reduce_mod_char; decide
    · change (11 : ZMod 131643723641201) ^ 26328744728240 ≠ 1
      reduce_mod_char; decide
    · change (11 : ZMod 131643723641201) ^ 26328744728240 ≠ 1
      reduce_mod_char; decide
    · change (11 : ZMod 131643723641201) ^ 388619600 ≠ 1
      reduce_mod_char; decide
    · change (11 : ZMod 131643723641201) ^ 135498800 ≠ 1
      reduce_mod_char; decide

theorem prime_587 : Nat.Prime 587 := by norm_num

theorem prime_22307 : Nat.Prime 22307 := by
  apply lucas_primality 22307 (2 : ZMod 22307)
  · change (2 : ZMod 22307) ^ 22306 = 1
    reduce_mod_char
  · intro q hq hd
    have hfac : 22307 - 1 = (2 * 19 * 587 : ℕ) := by norm_num
    rw [hfac] at hd
    simp only [hq.dvd_mul, Nat.dvd_prime prime_2, Nat.dvd_prime prime_19, Nat.dvd_prime prime_587, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl
    · change (2 : ZMod 22307) ^ 11153 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 22307) ^ 1174 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 22307) ^ 38 ≠ 1
      reduce_mod_char; decide

theorem prime_3851 : Nat.Prime 3851 := by
  apply lucas_primality 3851 (2 : ZMod 3851)
  · change (2 : ZMod 3851) ^ 3850 = 1
    reduce_mod_char
  · intro q hq hd
    have hfac : 3851 - 1 = (2 * 5 * 5 * 7 * 11 : ℕ) := by norm_num
    rw [hfac] at hd
    simp only [hq.dvd_mul, Nat.dvd_prime prime_2, Nat.dvd_prime prime_5, Nat.dvd_prime prime_7, Nat.dvd_prime prime_11, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · change (2 : ZMod 3851) ^ 1925 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 3851) ^ 770 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 3851) ^ 770 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 3851) ^ 550 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 3851) ^ 350 ≠ 1
      reduce_mod_char; decide

theorem prime_269 : Nat.Prime 269 := by norm_num

theorem prime_129121 : Nat.Prime 129121 := by
  apply lucas_primality 129121 (7 : ZMod 129121)
  · change (7 : ZMod 129121) ^ 129120 = 1
    reduce_mod_char
  · intro q hq hd
    have hfac : 129121 - 1 = (2 * 2 * 2 * 2 * 2 * 3 * 5 * 269 : ℕ) := by norm_num
    rw [hfac] at hd
    simp only [hq.dvd_mul, Nat.dvd_prime prime_2, Nat.dvd_prime prime_3, Nat.dvd_prime prime_5, Nat.dvd_prime prime_269, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (7 : ZMod 129121) ^ 64560 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 129121) ^ 64560 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 129121) ^ 64560 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 129121) ^ 64560 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 129121) ^ 64560 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 129121) ^ 43040 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 129121) ^ 25824 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 129121) ^ 480 ≠ 1
      reduce_mod_char; decide

theorem prime_994489943 : Nat.Prime 994489943 := by
  apply lucas_primality 994489943 (5 : ZMod 994489943)
  · change (5 : ZMod 994489943) ^ 994489942 = 1
    reduce_mod_char
  · intro q hq hd
    have hfac : 994489943 - 1 = (2 * 3851 * 129121 : ℕ) := by norm_num
    rw [hfac] at hd
    simp only [hq.dvd_mul, Nat.dvd_prime prime_2, Nat.dvd_prime prime_3851, Nat.dvd_prime prime_129121, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl
    · change (5 : ZMod 994489943) ^ 497244971 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 994489943) ^ 258242 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 994489943) ^ 7702 ≠ 1
      reduce_mod_char; decide

theorem prime_133104522951007 : Nat.Prime 133104522951007 := by
  apply lucas_primality 133104522951007 (3 : ZMod 133104522951007)
  · change (3 : ZMod 133104522951007) ^ 133104522951006 = 1
    reduce_mod_char
  · intro q hq hd
    have hfac : 133104522951007 - 1 = (2 * 3 * 22307 * 994489943 : ℕ) := by norm_num
    rw [hfac] at hd
    simp only [hq.dvd_mul, Nat.dvd_prime prime_2, Nat.dvd_prime prime_3, Nat.dvd_prime prime_22307, Nat.dvd_prime prime_994489943, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · change (3 : ZMod 133104522951007) ^ 66552261475503 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 133104522951007) ^ 44368174317002 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 133104522951007) ^ 5966939658 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 133104522951007) ^ 133842 ≠ 1
      reduce_mod_char; decide

theorem prime_163 : Nat.Prime 163 := by norm_num

theorem prime_659 : Nat.Prime 659 := by norm_num

theorem prime_1319 : Nat.Prime 1319 := by
  apply lucas_primality 1319 (13 : ZMod 1319)
  · change (13 : ZMod 1319) ^ 1318 = 1
    reduce_mod_char
  · intro q hq hd
    have hfac : 1319 - 1 = (2 * 659 : ℕ) := by norm_num
    rw [hfac] at hd
    simp only [hq.dvd_mul, Nat.dvd_prime prime_2, Nat.dvd_prime prime_659, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl
    · change (13 : ZMod 1319) ^ 659 ≠ 1
      reduce_mod_char; decide
    · change (13 : ZMod 1319) ^ 2 ≠ 1
      reduce_mod_char; decide

theorem prime_2524567 : Nat.Prime 2524567 := by
  apply lucas_primality 2524567 (3 : ZMod 2524567)
  · change (3 : ZMod 2524567) ^ 2524566 = 1
    reduce_mod_char
  · intro q hq hd
    have hfac : 2524567 - 1 = (2 * 3 * 11 * 29 * 1319 : ℕ) := by norm_num
    rw [hfac] at hd
    simp only [hq.dvd_mul, Nat.dvd_prime prime_2, Nat.dvd_prime prime_3, Nat.dvd_prime prime_11, Nat.dvd_prime prime_29, Nat.dvd_prime prime_1319, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · change (3 : ZMod 2524567) ^ 1262283 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 2524567) ^ 841522 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 2524567) ^ 229506 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 2524567) ^ 87054 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 2524567) ^ 1914 ≠ 1
      reduce_mod_char; decide

theorem prime_666485689 : Nat.Prime 666485689 := by
  apply lucas_primality 666485689 (38 : ZMod 666485689)
  · change (38 : ZMod 666485689) ^ 666485688 = 1
    reduce_mod_char
  · intro q hq hd
    have hfac : 666485689 - 1 = (2 * 2 * 2 * 3 * 11 * 2524567 : ℕ) := by norm_num
    rw [hfac] at hd
    simp only [hq.dvd_mul, Nat.dvd_prime prime_2, Nat.dvd_prime prime_3, Nat.dvd_prime prime_11, Nat.dvd_prime prime_2524567, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    · change (38 : ZMod 666485689) ^ 333242844 ≠ 1
      reduce_mod_char; decide
    · change (38 : ZMod 666485689) ^ 333242844 ≠ 1
      reduce_mod_char; decide
    · change (38 : ZMod 666485689) ^ 333242844 ≠ 1
      reduce_mod_char; decide
    · change (38 : ZMod 666485689) ^ 222161896 ≠ 1
      reduce_mod_char; decide
    · change (38 : ZMod 666485689) ^ 60589608 ≠ 1
      reduce_mod_char; decide
    · change (38 : ZMod 666485689) ^ 264 ≠ 1
      reduce_mod_char; decide

theorem prime_14662685159 : Nat.Prime 14662685159 := by
  apply lucas_primality 14662685159 (11 : ZMod 14662685159)
  · change (11 : ZMod 14662685159) ^ 14662685158 = 1
    reduce_mod_char
  · intro q hq hd
    have hfac : 14662685159 - 1 = (2 * 11 * 666485689 : ℕ) := by norm_num
    rw [hfac] at hd
    simp only [hq.dvd_mul, Nat.dvd_prime prime_2, Nat.dvd_prime prime_11, Nat.dvd_prime prime_666485689, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl
    · change (11 : ZMod 14662685159) ^ 7331342579 ≠ 1
      reduce_mod_char; decide
    · change (11 : ZMod 14662685159) ^ 1332971378 ≠ 1
      reduce_mod_char; decide
    · change (11 : ZMod 14662685159) ^ 22 ≠ 1
      reduce_mod_char; decide

theorem prime_133840990131353 : Nat.Prime 133840990131353 := by
  apply lucas_primality 133840990131353 (3 : ZMod 133840990131353)
  · change (3 : ZMod 133840990131353) ^ 133840990131352 = 1
    reduce_mod_char
  · intro q hq hd
    have hfac : 133840990131353 - 1 = (2 * 2 * 2 * 7 * 163 * 14662685159 : ℕ) := by norm_num
    rw [hfac] at hd
    simp only [hq.dvd_mul, Nat.dvd_prime prime_2, Nat.dvd_prime prime_7, Nat.dvd_prime prime_163, Nat.dvd_prime prime_14662685159, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    · change (3 : ZMod 133840990131353) ^ 66920495065676 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 133840990131353) ^ 66920495065676 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 133840990131353) ^ 66920495065676 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 133840990131353) ^ 19120141447336 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 133840990131353) ^ 821110368904 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 133840990131353) ^ 9128 ≠ 1
      reduce_mod_char; decide

theorem prime_593 : Nat.Prime 593 := by norm_num

theorem prime_6529 : Nat.Prime 6529 := by
  apply lucas_primality 6529 (7 : ZMod 6529)
  · change (7 : ZMod 6529) ^ 6528 = 1
    reduce_mod_char
  · intro q hq hd
    have hfac : 6529 - 1 = (2 * 2 * 2 * 2 * 2 * 2 * 2 * 3 * 17 : ℕ) := by norm_num
    rw [hfac] at hd
    simp only [hq.dvd_mul, Nat.dvd_prime prime_2, Nat.dvd_prime prime_3, Nat.dvd_prime prime_17, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (7 : ZMod 6529) ^ 3264 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 6529) ^ 3264 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 6529) ^ 3264 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 6529) ^ 3264 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 6529) ^ 3264 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 6529) ^ 3264 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 6529) ^ 3264 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 6529) ^ 2176 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 6529) ^ 384 ≠ 1
      reduce_mod_char; decide

theorem prime_83 : Nat.Prime 83 := by norm_num

theorem prime_9629 : Nat.Prime 9629 := by
  apply lucas_primality 9629 (2 : ZMod 9629)
  · change (2 : ZMod 9629) ^ 9628 = 1
    reduce_mod_char
  · intro q hq hd
    have hfac : 9629 - 1 = (2 * 2 * 29 * 83 : ℕ) := by norm_num
    rw [hfac] at hd
    simp only [hq.dvd_mul, Nat.dvd_prime prime_2, Nat.dvd_prime prime_29, Nat.dvd_prime prime_83, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · change (2 : ZMod 9629) ^ 4814 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 9629) ^ 4814 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 9629) ^ 332 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 9629) ^ 116 ≠ 1
      reduce_mod_char; decide

theorem prime_192581 : Nat.Prime 192581 := by
  apply lucas_primality 192581 (3 : ZMod 192581)
  · change (3 : ZMod 192581) ^ 192580 = 1
    reduce_mod_char
  · intro q hq hd
    have hfac : 192581 - 1 = (2 * 2 * 5 * 9629 : ℕ) := by norm_num
    rw [hfac] at hd
    simp only [hq.dvd_mul, Nat.dvd_prime prime_2, Nat.dvd_prime prime_5, Nat.dvd_prime prime_9629, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · change (3 : ZMod 192581) ^ 96290 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 192581) ^ 96290 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 192581) ^ 38516 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 192581) ^ 20 ≠ 1
      reduce_mod_char; decide

theorem prime_134210750392261 : Nat.Prime 134210750392261 := by
  apply lucas_primality 134210750392261 (17 : ZMod 134210750392261)
  · change (17 : ZMod 134210750392261) ^ 134210750392260 = 1
    reduce_mod_char
  · intro q hq hd
    have hfac : 134210750392261 - 1 = (2 * 2 * 3 * 3 * 5 * 593 * 6529 * 192581 : ℕ) := by norm_num
    rw [hfac] at hd
    simp only [hq.dvd_mul, Nat.dvd_prime prime_2, Nat.dvd_prime prime_3, Nat.dvd_prime prime_5, Nat.dvd_prime prime_593, Nat.dvd_prime prime_6529, Nat.dvd_prime prime_192581, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (17 : ZMod 134210750392261) ^ 67105375196130 ≠ 1
      reduce_mod_char; decide
    · change (17 : ZMod 134210750392261) ^ 67105375196130 ≠ 1
      reduce_mod_char; decide
    · change (17 : ZMod 134210750392261) ^ 44736916797420 ≠ 1
      reduce_mod_char; decide
    · change (17 : ZMod 134210750392261) ^ 44736916797420 ≠ 1
      reduce_mod_char; decide
    · change (17 : ZMod 134210750392261) ^ 26842150078452 ≠ 1
      reduce_mod_char; decide
    · change (17 : ZMod 134210750392261) ^ 226325042820 ≠ 1
      reduce_mod_char; decide
    · change (17 : ZMod 134210750392261) ^ 20556095940 ≠ 1
      reduce_mod_char; decide
    · change (17 : ZMod 134210750392261) ^ 696905460 ≠ 1
      reduce_mod_char; decide

end Subcubic
