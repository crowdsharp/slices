import Subcubic.ContinuousPrimes

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace Subcubic.Upgraded225
open Oppermann


theorem prime_197 : Nat.Prime 197 := by norm_num

theorem prime_3152000220641 : Nat.Prime 3152000220641 := by
  apply lucas_primality 3152000220641 (3 : ZMod 3152000220641)
  · change (3 : ZMod 3152000220641) ^ 3152000220640 = 1
    reduce_mod_char
  · intro q hq hd
    have hfac : 3152000220641 - 1 = (2 * 2 * 2 * 2 * 2 * 5 * 197 * 100000007 : ℕ) := by norm_num
    rw [hfac] at hd
    simp only [hq.dvd_mul, Nat.dvd_prime prime_2, Nat.dvd_prime prime_5, Nat.dvd_prime prime_197, Nat.dvd_prime prime_100000007, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (3 : ZMod 3152000220641) ^ 1576000110320 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 3152000220641) ^ 1576000110320 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 3152000220641) ^ 1576000110320 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 3152000220641) ^ 1576000110320 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 3152000220641) ^ 1576000110320 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 3152000220641) ^ 630400044128 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 3152000220641) ^ 16000001120 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 3152000220641) ^ 31520 ≠ 1
      reduce_mod_char; decide

theorem prime_881 : Nat.Prime 881 := by norm_num

theorem prime_3391 : Nat.Prime 3391 := by
  apply lucas_primality 3391 (3 : ZMod 3391)
  · change (3 : ZMod 3391) ^ 3390 = 1
    reduce_mod_char
  · intro q hq hd
    have hfac : 3391 - 1 = (2 * 3 * 5 * 113 : ℕ) := by norm_num
    rw [hfac] at hd
    simp only [hq.dvd_mul, Nat.dvd_prime prime_2, Nat.dvd_prime prime_3, Nat.dvd_prime prime_5, Nat.dvd_prime prime_113, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · change (3 : ZMod 3391) ^ 1695 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 3391) ^ 1130 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 3391) ^ 678 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 3391) ^ 30 ≠ 1
      reduce_mod_char; decide

theorem prime_1194988483649189 : Nat.Prime 1194988483649189 := by
  apply lucas_primality 1194988483649189 (2 : ZMod 1194988483649189)
  · change (2 : ZMod 1194988483649189) ^ 1194988483649188 = 1
    reduce_mod_char
  · intro q hq hd
    have hfac : 1194988483649189 - 1 = (2 * 2 * 881 * 3391 * 100000007 : ℕ) := by norm_num
    rw [hfac] at hd
    simp only [hq.dvd_mul, Nat.dvd_prime prime_2, Nat.dvd_prime prime_881, Nat.dvd_prime prime_3391, Nat.dvd_prime prime_100000007, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · change (2 : ZMod 1194988483649189) ^ 597494241824594 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 1194988483649189) ^ 597494241824594 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 1194988483649189) ^ 1356400094948 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 1194988483649189) ^ 352400024668 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 1194988483649189) ^ 11949884 ≠ 1
      reduce_mod_char; decide

theorem prime_166667 : Nat.Prime 166667 := by
  apply lucas_primality 166667 (2 : ZMod 166667)
  · change (2 : ZMod 166667) ^ 166666 = 1
    reduce_mod_char
  · intro q hq hd
    have hfac : 166667 - 1 = (2 * 167 * 499 : ℕ) := by norm_num
    rw [hfac] at hd
    simp only [hq.dvd_mul, Nat.dvd_prime prime_2, Nat.dvd_prime prime_167, Nat.dvd_prime prime_499, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl
    · change (2 : ZMod 166667) ^ 83333 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 166667) ^ 998 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 166667) ^ 334 ≠ 1
      reduce_mod_char; decide

theorem prime_1000003 : Nat.Prime 1000003 := by
  apply lucas_primality 1000003 (2 : ZMod 1000003)
  · change (2 : ZMod 1000003) ^ 1000002 = 1
    reduce_mod_char
  · intro q hq hd
    have hfac : 1000003 - 1 = (2 * 3 * 166667 : ℕ) := by norm_num
    rw [hfac] at hd
    simp only [hq.dvd_mul, Nat.dvd_prime prime_2, Nat.dvd_prime prime_3, Nat.dvd_prime prime_166667, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl
    · change (2 : ZMod 1000003) ^ 500001 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 1000003) ^ 333334 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 1000003) ^ 6 ≠ 1
      reduce_mod_char; decide

theorem prime_31200095784006553 : Nat.Prime 31200095784006553 := by
  apply lucas_primality 31200095784006553 (5 : ZMod 31200095784006553)
  · change (5 : ZMod 31200095784006553) ^ 31200095784006552 = 1
    reduce_mod_char
  · intro q hq hd
    have hfac : 31200095784006553 - 1 = (2 * 2 * 2 * 3 * 13 * 1000003 * 100000007 : ℕ) := by norm_num
    rw [hfac] at hd
    simp only [hq.dvd_mul, Nat.dvd_prime prime_2, Nat.dvd_prime prime_3, Nat.dvd_prime prime_13, Nat.dvd_prime prime_1000003, Nat.dvd_prime prime_100000007, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (5 : ZMod 31200095784006553) ^ 15600047892003276 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 31200095784006553) ^ 15600047892003276 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 31200095784006553) ^ 15600047892003276 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 31200095784006553) ^ 10400031928002184 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 31200095784006553) ^ 2400007368000504 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 31200095784006553) ^ 31200002184 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 31200095784006553) ^ 312000936 ≠ 1
      reduce_mod_char; decide

theorem prime_195800601106041119 : Nat.Prime 195800601106041119 := by
  apply lucas_primality 195800601106041119 (11 : ZMod 195800601106041119)
  · change (11 : ZMod 195800601106041119) ^ 195800601106041118 = 1
    reduce_mod_char
  · intro q hq hd
    have hfac : 195800601106041119 - 1 = (2 * 11 * 89 * 1000003 * 100000007 : ℕ) := by norm_num
    rw [hfac] at hd
    simp only [hq.dvd_mul, Nat.dvd_prime prime_2, Nat.dvd_prime prime_11, Nat.dvd_prime prime_89, Nat.dvd_prime prime_1000003, Nat.dvd_prime prime_100000007, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · change (11 : ZMod 195800601106041119) ^ 97900300553020559 ≠ 1
      reduce_mod_char; decide
    · change (11 : ZMod 195800601106041119) ^ 17800054646003738 ≠ 1
      reduce_mod_char; decide
    · change (11 : ZMod 195800601106041119) ^ 2200006754000462 ≠ 1
      reduce_mod_char; decide
    · change (11 : ZMod 195800601106041119) ^ 195800013706 ≠ 1
      reduce_mod_char; decide
    · change (11 : ZMod 195800601106041119) ^ 1958005874 ≠ 1
      reduce_mod_char; decide

theorem prime_540001657800113401 : Nat.Prime 540001657800113401 := by
  apply lucas_primality 540001657800113401 (31 : ZMod 540001657800113401)
  · change (31 : ZMod 540001657800113401) ^ 540001657800113400 = 1
    reduce_mod_char
  · intro q hq hd
    have hfac : 540001657800113401 - 1 = (2 * 2 * 2 * 3 * 3 * 3 * 5 * 5 * 1000003 * 100000007 : ℕ) := by norm_num
    rw [hfac] at hd
    simp only [hq.dvd_mul, Nat.dvd_prime prime_2, Nat.dvd_prime prime_3, Nat.dvd_prime prime_5, Nat.dvd_prime prime_1000003, Nat.dvd_prime prime_100000007, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (31 : ZMod 540001657800113401) ^ 270000828900056700 ≠ 1
      reduce_mod_char; decide
    · change (31 : ZMod 540001657800113401) ^ 270000828900056700 ≠ 1
      reduce_mod_char; decide
    · change (31 : ZMod 540001657800113401) ^ 270000828900056700 ≠ 1
      reduce_mod_char; decide
    · change (31 : ZMod 540001657800113401) ^ 180000552600037800 ≠ 1
      reduce_mod_char; decide
    · change (31 : ZMod 540001657800113401) ^ 180000552600037800 ≠ 1
      reduce_mod_char; decide
    · change (31 : ZMod 540001657800113401) ^ 180000552600037800 ≠ 1
      reduce_mod_char; decide
    · change (31 : ZMod 540001657800113401) ^ 108000331560022680 ≠ 1
      reduce_mod_char; decide
    · change (31 : ZMod 540001657800113401) ^ 108000331560022680 ≠ 1
      reduce_mod_char; decide
    · change (31 : ZMod 540001657800113401) ^ 540000037800 ≠ 1
      reduce_mod_char; decide
    · change (31 : ZMod 540001657800113401) ^ 5400016200 ≠ 1
      reduce_mod_char; decide

theorem prime_73 : Nat.Prime 73 := by norm_num

theorem prime_963602958252202357 : Nat.Prime 963602958252202357 := by
  apply lucas_primality 963602958252202357 (2 : ZMod 963602958252202357)
  · change (2 : ZMod 963602958252202357) ^ 963602958252202356 = 1
    reduce_mod_char
  · intro q hq hd
    have hfac : 963602958252202357 - 1 = (2 * 2 * 3 * 11 * 73 * 1000003 * 100000007 : ℕ) := by norm_num
    rw [hfac] at hd
    simp only [hq.dvd_mul, Nat.dvd_prime prime_2, Nat.dvd_prime prime_3, Nat.dvd_prime prime_11, Nat.dvd_prime prime_73, Nat.dvd_prime prime_1000003, Nat.dvd_prime prime_100000007, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (2 : ZMod 963602958252202357) ^ 481801479126101178 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 963602958252202357) ^ 481801479126101178 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 963602958252202357) ^ 321200986084067452 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 963602958252202357) ^ 87600268932018396 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 963602958252202357) ^ 13200040524002772 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 963602958252202357) ^ 963600067452 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 963602958252202357) ^ 9636028908 ≠ 1
      reduce_mod_char; decide

theorem prime_1328004076960278881 : Nat.Prime 1328004076960278881 := by
  apply lucas_primality 1328004076960278881 (3 : ZMod 1328004076960278881)
  · change (3 : ZMod 1328004076960278881) ^ 1328004076960278880 = 1
    reduce_mod_char
  · intro q hq hd
    have hfac : 1328004076960278881 - 1 = (2 * 2 * 2 * 2 * 2 * 5 * 83 * 1000003 * 100000007 : ℕ) := by norm_num
    rw [hfac] at hd
    simp only [hq.dvd_mul, Nat.dvd_prime prime_2, Nat.dvd_prime prime_5, Nat.dvd_prime prime_83, Nat.dvd_prime prime_1000003, Nat.dvd_prime prime_100000007, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (3 : ZMod 1328004076960278881) ^ 664002038480139440 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 1328004076960278881) ^ 664002038480139440 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 1328004076960278881) ^ 664002038480139440 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 1328004076960278881) ^ 664002038480139440 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 1328004076960278881) ^ 664002038480139440 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 1328004076960278881) ^ 265600815392055776 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 1328004076960278881) ^ 16000049120003360 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 1328004076960278881) ^ 1328000092960 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 1328004076960278881) ^ 13280039840 ≠ 1
      reduce_mod_char; decide

theorem prime_1592004887440334321 : Nat.Prime 1592004887440334321 := by
  apply lucas_primality 1592004887440334321 (3 : ZMod 1592004887440334321)
  · change (3 : ZMod 1592004887440334321) ^ 1592004887440334320 = 1
    reduce_mod_char
  · intro q hq hd
    have hfac : 1592004887440334321 - 1 = (2 * 2 * 2 * 2 * 5 * 199 * 1000003 * 100000007 : ℕ) := by norm_num
    rw [hfac] at hd
    simp only [hq.dvd_mul, Nat.dvd_prime prime_2, Nat.dvd_prime prime_5, Nat.dvd_prime prime_199, Nat.dvd_prime prime_1000003, Nat.dvd_prime prime_100000007, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (3 : ZMod 1592004887440334321) ^ 796002443720167160 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 1592004887440334321) ^ 796002443720167160 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 1592004887440334321) ^ 796002443720167160 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 1592004887440334321) ^ 796002443720167160 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 1592004887440334321) ^ 318400977488066864 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 1592004887440334321) ^ 8000024560001680 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 1592004887440334321) ^ 1592000111440 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 1592004887440334321) ^ 15920047760 ≠ 1
      reduce_mod_char; decide

theorem prime_8779 : Nat.Prime 8779 := by
  apply lucas_primality 8779 (11 : ZMod 8779)
  · change (11 : ZMod 8779) ^ 8778 = 1
    reduce_mod_char
  · intro q hq hd
    have hfac : 8779 - 1 = (2 * 3 * 7 * 11 * 19 : ℕ) := by norm_num
    rw [hfac] at hd
    simp only [hq.dvd_mul, Nat.dvd_prime prime_2, Nat.dvd_prime prime_3, Nat.dvd_prime prime_7, Nat.dvd_prime prime_11, Nat.dvd_prime prime_19, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · change (11 : ZMod 8779) ^ 4389 ≠ 1
      reduce_mod_char; decide
    · change (11 : ZMod 8779) ^ 2926 ≠ 1
      reduce_mod_char; decide
    · change (11 : ZMod 8779) ^ 1254 ≠ 1
      reduce_mod_char; decide
    · change (11 : ZMod 8779) ^ 798 ≠ 1
      reduce_mod_char; decide
    · change (11 : ZMod 8779) ^ 462 ≠ 1
      reduce_mod_char; decide

theorem prime_1755805390306368719 : Nat.Prime 1755805390306368719 := by
  apply lucas_primality 1755805390306368719 (13 : ZMod 1755805390306368719)
  · change (13 : ZMod 1755805390306368719) ^ 1755805390306368718 = 1
    reduce_mod_char
  · intro q hq hd
    have hfac : 1755805390306368719 - 1 = (2 * 8779 * 1000003 * 100000007 : ℕ) := by norm_num
    rw [hfac] at hd
    simp only [hq.dvd_mul, Nat.dvd_prime prime_2, Nat.dvd_prime prime_8779, Nat.dvd_prime prime_1000003, Nat.dvd_prime prime_100000007, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · change (13 : ZMod 1755805390306368719) ^ 877902695153184359 ≠ 1
      reduce_mod_char; decide
    · change (13 : ZMod 1755805390306368719) ^ 200000614000042 ≠ 1
      reduce_mod_char; decide
    · change (13 : ZMod 1755805390306368719) ^ 1755800122906 ≠ 1
      reduce_mod_char; decide
    · change (13 : ZMod 1755805390306368719) ^ 17558052674 ≠ 1
      reduce_mod_char; decide

theorem prime_4649 : Nat.Prime 4649 := by
  apply lucas_primality 4649 (3 : ZMod 4649)
  · change (3 : ZMod 4649) ^ 4648 = 1
    reduce_mod_char
  · intro q hq hd
    have hfac : 4649 - 1 = (2 * 2 * 2 * 7 * 83 : ℕ) := by norm_num
    rw [hfac] at hd
    simp only [hq.dvd_mul, Nat.dvd_prime prime_2, Nat.dvd_prime prime_7, Nat.dvd_prime prime_83, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · change (3 : ZMod 4649) ^ 2324 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 4649) ^ 2324 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 4649) ^ 2324 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 4649) ^ 664 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 4649) ^ 56 ≠ 1
      reduce_mod_char; decide

theorem prime_1859605708972390517 : Nat.Prime 1859605708972390517 := by
  apply lucas_primality 1859605708972390517 (2 : ZMod 1859605708972390517)
  · change (2 : ZMod 1859605708972390517) ^ 1859605708972390516 = 1
    reduce_mod_char
  · intro q hq hd
    have hfac : 1859605708972390517 - 1 = (2 * 2 * 4649 * 1000003 * 100000007 : ℕ) := by norm_num
    rw [hfac] at hd
    simp only [hq.dvd_mul, Nat.dvd_prime prime_2, Nat.dvd_prime prime_4649, Nat.dvd_prime prime_1000003, Nat.dvd_prime prime_100000007, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · change (2 : ZMod 1859605708972390517) ^ 929802854486195258 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 1859605708972390517) ^ 929802854486195258 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 1859605708972390517) ^ 400001228000084 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 1859605708972390517) ^ 1859600130172 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 1859605708972390517) ^ 18596055788 ≠ 1
      reduce_mod_char; decide

theorem prime_1916605883962402487 : Nat.Prime 1916605883962402487 := by
  apply lucas_primality 1916605883962402487 (5 : ZMod 1916605883962402487)
  · change (5 : ZMod 1916605883962402487) ^ 1916605883962402486 = 1
    reduce_mod_char
  · intro q hq hd
    have hfac : 1916605883962402487 - 1 = (2 * 7 * 37 * 37 * 1000003 * 100000007 : ℕ) := by norm_num
    rw [hfac] at hd
    simp only [hq.dvd_mul, Nat.dvd_prime prime_2, Nat.dvd_prime prime_7, Nat.dvd_prime prime_37, Nat.dvd_prime prime_1000003, Nat.dvd_prime prime_100000007, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    · change (5 : ZMod 1916605883962402487) ^ 958302941981201243 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 1916605883962402487) ^ 273800840566057498 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 1916605883962402487) ^ 51800159026010878 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 1916605883962402487) ^ 51800159026010878 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 1916605883962402487) ^ 1916600134162 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 1916605883962402487) ^ 19166057498 ≠ 1
      reduce_mod_char; decide

theorem prime_2418207423874507823 : Nat.Prime 2418207423874507823 := by
  apply lucas_primality 2418207423874507823 (5 : ZMod 2418207423874507823)
  · change (5 : ZMod 2418207423874507823) ^ 2418207423874507822 = 1
    reduce_mod_char
  · intro q hq hd
    have hfac : 2418207423874507823 - 1 = (2 * 107 * 113 * 1000003 * 100000007 : ℕ) := by norm_num
    rw [hfac] at hd
    simp only [hq.dvd_mul, Nat.dvd_prime prime_2, Nat.dvd_prime prime_107, Nat.dvd_prime prime_113, Nat.dvd_prime prime_1000003, Nat.dvd_prime prime_100000007, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · change (5 : ZMod 2418207423874507823) ^ 1209103711937253911 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 2418207423874507823) ^ 22600069382004746 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 2418207423874507823) ^ 21400065698004494 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 2418207423874507823) ^ 2418200169274 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 2418207423874507823) ^ 24182072546 ≠ 1
      reduce_mod_char; decide

theorem prime_2744008424080576241 : Nat.Prime 2744008424080576241 := by
  apply lucas_primality 2744008424080576241 (3 : ZMod 2744008424080576241)
  · change (3 : ZMod 2744008424080576241) ^ 2744008424080576240 = 1
    reduce_mod_char
  · intro q hq hd
    have hfac : 2744008424080576241 - 1 = (2 * 2 * 2 * 2 * 5 * 7 * 7 * 7 * 1000003 * 100000007 : ℕ) := by norm_num
    rw [hfac] at hd
    simp only [hq.dvd_mul, Nat.dvd_prime prime_2, Nat.dvd_prime prime_5, Nat.dvd_prime prime_7, Nat.dvd_prime prime_1000003, Nat.dvd_prime prime_100000007, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (3 : ZMod 2744008424080576241) ^ 1372004212040288120 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 2744008424080576241) ^ 1372004212040288120 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 2744008424080576241) ^ 1372004212040288120 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 2744008424080576241) ^ 1372004212040288120 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 2744008424080576241) ^ 548801684816115248 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 2744008424080576241) ^ 392001203440082320 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 2744008424080576241) ^ 392001203440082320 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 2744008424080576241) ^ 392001203440082320 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 2744008424080576241) ^ 2744000192080 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 2744008424080576241) ^ 27440082320 ≠ 1
      reduce_mod_char; decide

theorem prime_2943609036852618157 : Nat.Prime 2943609036852618157 := by
  apply lucas_primality 2943609036852618157 (2 : ZMod 2943609036852618157)
  · change (2 : ZMod 2943609036852618157) ^ 2943609036852618156 = 1
    reduce_mod_char
  · intro q hq hd
    have hfac : 2943609036852618157 - 1 = (2 * 2 * 3 * 11 * 223 * 1000003 * 100000007 : ℕ) := by norm_num
    rw [hfac] at hd
    simp only [hq.dvd_mul, Nat.dvd_prime prime_2, Nat.dvd_prime prime_3, Nat.dvd_prime prime_11, Nat.dvd_prime prime_223, Nat.dvd_prime prime_1000003, Nat.dvd_prime prime_100000007, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (2 : ZMod 2943609036852618157) ^ 1471804518426309078 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 2943609036852618157) ^ 1471804518426309078 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 2943609036852618157) ^ 981203012284206052 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 2943609036852618157) ^ 267600821532056196 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 2943609036852618157) ^ 13200040524002772 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 2943609036852618157) ^ 2943600206052 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 2943609036852618157) ^ 29436088308 ≠ 1
      reduce_mod_char; decide

theorem prime_7673 : Nat.Prime 7673 := by
  apply lucas_primality 7673 (3 : ZMod 7673)
  · change (3 : ZMod 7673) ^ 7672 = 1
    reduce_mod_char
  · intro q hq hd
    have hfac : 7673 - 1 = (2 * 2 * 2 * 7 * 137 : ℕ) := by norm_num
    rw [hfac] at hd
    simp only [hq.dvd_mul, Nat.dvd_prime prime_2, Nat.dvd_prime prime_7, Nat.dvd_prime prime_137, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · change (3 : ZMod 7673) ^ 3836 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 7673) ^ 3836 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 7673) ^ 3836 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 7673) ^ 1096 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 7673) ^ 56 ≠ 1
      reduce_mod_char; decide

theorem prime_3069209422444644533 : Nat.Prime 3069209422444644533 := by
  apply lucas_primality 3069209422444644533 (2 : ZMod 3069209422444644533)
  · change (2 : ZMod 3069209422444644533) ^ 3069209422444644532 = 1
    reduce_mod_char
  · intro q hq hd
    have hfac : 3069209422444644533 - 1 = (2 * 2 * 7673 * 1000003 * 100000007 : ℕ) := by norm_num
    rw [hfac] at hd
    simp only [hq.dvd_mul, Nat.dvd_prime prime_2, Nat.dvd_prime prime_7673, Nat.dvd_prime prime_1000003, Nat.dvd_prime prime_100000007, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · change (2 : ZMod 3069209422444644533) ^ 1534604711222322266 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 3069209422444644533) ^ 1534604711222322266 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 3069209422444644533) ^ 400001228000084 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 3069209422444644533) ^ 3069200214844 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 3069209422444644533) ^ 30692092076 ≠ 1
      reduce_mod_char; decide

end Subcubic.Upgraded225
