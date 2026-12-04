import Subcubic.FinitePrimes

/-! All 28 smooth-factored continuous-ladder primes and their auxiliary proofs. -/
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace Subcubic
open Oppermann

theorem prime_2791 : Nat.Prime 2791 := by
  apply lucas_primality 2791 (6 : ZMod 2791)
  · change (6 : ZMod 2791) ^ 2790 = 1
    reduce_mod_char
  · intro q hq hd
    have hfac : 2791 - 1 = (2 * 3 * 3 * 5 * 31 : ℕ) := by norm_num
    rw [hfac] at hd
    simp only [hq.dvd_mul, Nat.dvd_prime prime_2, Nat.dvd_prime prime_3, Nat.dvd_prime prime_5, Nat.dvd_prime prime_31, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · change (6 : ZMod 2791) ^ 1395 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 2791) ^ 930 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 2791) ^ 930 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 2791) ^ 558 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 2791) ^ 90 ≠ 1
      reduce_mod_char; decide

theorem prime_1901 : Nat.Prime 1901 := by
  apply lucas_primality 1901 (2 : ZMod 1901)
  · change (2 : ZMod 1901) ^ 1900 = 1
    reduce_mod_char
  · intro q hq hd
    have hfac : 1901 - 1 = (2 * 2 * 5 * 5 * 19 : ℕ) := by norm_num
    rw [hfac] at hd
    simp only [hq.dvd_mul, Nat.dvd_prime prime_2, Nat.dvd_prime prime_5, Nat.dvd_prime prime_19, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · change (2 : ZMod 1901) ^ 950 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 1901) ^ 950 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 1901) ^ 380 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 1901) ^ 380 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 1901) ^ 100 ≠ 1
      reduce_mod_char; decide

theorem prime_231923 : Nat.Prime 231923 := by
  apply lucas_primality 231923 (2 : ZMod 231923)
  · change (2 : ZMod 231923) ^ 231922 = 1
    reduce_mod_char
  · intro q hq hd
    have hfac : 231923 - 1 = (2 * 61 * 1901 : ℕ) := by norm_num
    rw [hfac] at hd
    simp only [hq.dvd_mul, Nat.dvd_prime prime_2, Nat.dvd_prime prime_61, Nat.dvd_prime prime_1901, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl
    · change (2 : ZMod 231923) ^ 115961 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 231923) ^ 3802 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 231923) ^ 122 ≠ 1
      reduce_mod_char; decide

theorem prime_21613249935271 : Nat.Prime 21613249935271 := by
  apply lucas_primality 21613249935271 (3 : ZMod 21613249935271)
  · change (3 : ZMod 21613249935271) ^ 21613249935270 = 1
    reduce_mod_char
  · intro q hq hd
    have hfac : 21613249935271 - 1 = (2 * 3 * 3 * 5 * 7 * 53 * 2791 * 231923 : ℕ) := by norm_num
    rw [hfac] at hd
    simp only [hq.dvd_mul, Nat.dvd_prime prime_2, Nat.dvd_prime prime_3, Nat.dvd_prime prime_5, Nat.dvd_prime prime_7, Nat.dvd_prime prime_53, Nat.dvd_prime prime_2791, Nat.dvd_prime prime_231923, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (3 : ZMod 21613249935271) ^ 10806624967635 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 21613249935271) ^ 7204416645090 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 21613249935271) ^ 7204416645090 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 21613249935271) ^ 4322649987054 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 21613249935271) ^ 3087607133610 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 21613249935271) ^ 407797168590 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 21613249935271) ^ 7743908970 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 21613249935271) ^ 93191490 ≠ 1
      reduce_mod_char; decide

theorem prime_401 : Nat.Prime 401 := by norm_num

theorem prime_131 : Nat.Prime 131 := by norm_num

theorem prime_5503 : Nat.Prime 5503 := by
  apply lucas_primality 5503 (3 : ZMod 5503)
  · change (3 : ZMod 5503) ^ 5502 = 1
    reduce_mod_char
  · intro q hq hd
    have hfac : 5503 - 1 = (2 * 3 * 7 * 131 : ℕ) := by norm_num
    rw [hfac] at hd
    simp only [hq.dvd_mul, Nat.dvd_prime prime_2, Nat.dvd_prime prime_3, Nat.dvd_prime prime_7, Nat.dvd_prime prime_131, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · change (3 : ZMod 5503) ^ 2751 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 5503) ^ 1834 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 5503) ^ 786 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 5503) ^ 42 ≠ 1
      reduce_mod_char; decide

theorem prime_22013 : Nat.Prime 22013 := by
  apply lucas_primality 22013 (2 : ZMod 22013)
  · change (2 : ZMod 22013) ^ 22012 = 1
    reduce_mod_char
  · intro q hq hd
    have hfac : 22013 - 1 = (2 * 2 * 5503 : ℕ) := by norm_num
    rw [hfac] at hd
    simp only [hq.dvd_mul, Nat.dvd_prime prime_2, Nat.dvd_prime prime_5503, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl
    · change (2 : ZMod 22013) ^ 11006 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 22013) ^ 11006 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 22013) ^ 4 ≠ 1
      reduce_mod_char; decide

theorem prime_491 : Nat.Prime 491 := by norm_num

theorem prime_4243 : Nat.Prime 4243 := by
  apply lucas_primality 4243 (2 : ZMod 4243)
  · change (2 : ZMod 4243) ^ 4242 = 1
    reduce_mod_char
  · intro q hq hd
    have hfac : 4243 - 1 = (2 * 3 * 7 * 101 : ℕ) := by norm_num
    rw [hfac] at hd
    simp only [hq.dvd_mul, Nat.dvd_prime prime_2, Nat.dvd_prime prime_3, Nat.dvd_prime prime_7, Nat.dvd_prime prime_101, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · change (2 : ZMod 4243) ^ 2121 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 4243) ^ 1414 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 4243) ^ 606 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 4243) ^ 42 ≠ 1
      reduce_mod_char; decide

theorem prime_101833 : Nat.Prime 101833 := by
  apply lucas_primality 101833 (5 : ZMod 101833)
  · change (5 : ZMod 101833) ^ 101832 = 1
    reduce_mod_char
  · intro q hq hd
    have hfac : 101833 - 1 = (2 * 2 * 2 * 3 * 4243 : ℕ) := by norm_num
    rw [hfac] at hd
    simp only [hq.dvd_mul, Nat.dvd_prime prime_2, Nat.dvd_prime prime_3, Nat.dvd_prime prime_4243, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · change (5 : ZMod 101833) ^ 50916 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 101833) ^ 50916 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 101833) ^ 50916 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 101833) ^ 33944 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 101833) ^ 24 ≠ 1
      reduce_mod_char; decide

theorem prime_100000007 : Nat.Prime 100000007 := by
  apply lucas_primality 100000007 (5 : ZMod 100000007)
  · change (5 : ZMod 100000007) ^ 100000006 = 1
    reduce_mod_char
  · intro q hq hd
    have hfac : 100000007 - 1 = (2 * 491 * 101833 : ℕ) := by norm_num
    rw [hfac] at hd
    simp only [hq.dvd_mul, Nat.dvd_prime prime_2, Nat.dvd_prime prime_491, Nat.dvd_prime prime_101833, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl
    · change (5 : ZMod 100000007) ^ 50000003 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 100000007) ^ 203666 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 100000007) ^ 982 ≠ 1
      reduce_mod_char; decide

theorem prime_49432396260267497 : Nat.Prime 49432396260267497 := by
  apply lucas_primality 49432396260267497 (3 : ZMod 49432396260267497)
  · change (3 : ZMod 49432396260267497) ^ 49432396260267496 = 1
    reduce_mod_char
  · intro q hq hd
    have hfac : 49432396260267497 - 1 = (2 * 2 * 2 * 7 * 401 * 22013 * 100000007 : ℕ) := by norm_num
    rw [hfac] at hd
    simp only [hq.dvd_mul, Nat.dvd_prime prime_2, Nat.dvd_prime prime_7, Nat.dvd_prime prime_401, Nat.dvd_prime prime_22013, Nat.dvd_prime prime_100000007, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (3 : ZMod 49432396260267497) ^ 24716198130133748 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 49432396260267497) ^ 24716198130133748 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 49432396260267497) ^ 24716198130133748 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 49432396260267497) ^ 7061770894323928 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 49432396260267497) ^ 123272808629096 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 49432396260267497) ^ 2245600157192 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 49432396260267497) ^ 494323928 ≠ 1
      reduce_mod_char; decide

theorem prime_521 : Nat.Prime 521 := by norm_num

theorem prime_38039 : Nat.Prime 38039 := by
  apply lucas_primality 38039 (7 : ZMod 38039)
  · change (7 : ZMod 38039) ^ 38038 = 1
    reduce_mod_char
  · intro q hq hd
    have hfac : 38039 - 1 = (2 * 7 * 11 * 13 * 19 : ℕ) := by norm_num
    rw [hfac] at hd
    simp only [hq.dvd_mul, Nat.dvd_prime prime_2, Nat.dvd_prime prime_7, Nat.dvd_prime prime_11, Nat.dvd_prime prime_13, Nat.dvd_prime prime_19, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · change (7 : ZMod 38039) ^ 19019 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 38039) ^ 5434 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 38039) ^ 3458 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 38039) ^ 2926 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 38039) ^ 2002 ≠ 1
      reduce_mod_char; decide

theorem prime_4934761776433300171 : Nat.Prime 4934761776433300171 := by
  apply lucas_primality 4934761776433300171 (2 : ZMod 4934761776433300171)
  · change (2 : ZMod 4934761776433300171) ^ 4934761776433300170 = 1
    reduce_mod_char
  · intro q hq hd
    have hfac : 4934761776433300171 - 1 = (2 * 3 * 5 * 83 * 521 * 38039 * 100000007 : ℕ) := by norm_num
    rw [hfac] at hd
    simp only [hq.dvd_mul, Nat.dvd_prime prime_2, Nat.dvd_prime prime_3, Nat.dvd_prime prime_5, Nat.dvd_prime prime_83, Nat.dvd_prime prime_521, Nat.dvd_prime prime_38039, Nat.dvd_prime prime_100000007, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (2 : ZMod 4934761776433300171) ^ 2467380888216650085 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 4934761776433300171) ^ 1644920592144433390 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 4934761776433300171) ^ 986952355286660034 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 4934761776433300171) ^ 59454961161846990 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 4934761776433300171) ^ 9471711663019770 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 4934761776433300171) ^ 129729009081030 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 4934761776433300171) ^ 49347614310 ≠ 1
      reduce_mod_char; decide

theorem prime_761 : Nat.Prime 761 := by norm_num

theorem prime_25000009 : Nat.Prime 25000009 := by
  apply lucas_primality 25000009 (14 : ZMod 25000009)
  · change (14 : ZMod 25000009) ^ 25000008 = 1
    reduce_mod_char
  · intro q hq hd
    have hfac : 25000009 - 1 = (2 * 2 * 2 * 3 * 11 * 281 * 337 : ℕ) := by norm_num
    rw [hfac] at hd
    simp only [hq.dvd_mul, Nat.dvd_prime prime_2, Nat.dvd_prime prime_3, Nat.dvd_prime prime_11, Nat.dvd_prime prime_281, Nat.dvd_prime prime_337, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (14 : ZMod 25000009) ^ 12500004 ≠ 1
      reduce_mod_char; decide
    · change (14 : ZMod 25000009) ^ 12500004 ≠ 1
      reduce_mod_char; decide
    · change (14 : ZMod 25000009) ^ 12500004 ≠ 1
      reduce_mod_char; decide
    · change (14 : ZMod 25000009) ^ 8333336 ≠ 1
      reduce_mod_char; decide
    · change (14 : ZMod 25000009) ^ 2272728 ≠ 1
      reduce_mod_char; decide
    · change (14 : ZMod 25000009) ^ 88968 ≠ 1
      reduce_mod_char; decide
    · change (14 : ZMod 25000009) ^ 74184 ≠ 1
      reduce_mod_char; decide

theorem prime_100000037 : Nat.Prime 100000037 := by
  apply lucas_primality 100000037 (2 : ZMod 100000037)
  · change (2 : ZMod 100000037) ^ 100000036 = 1
    reduce_mod_char
  · intro q hq hd
    have hfac : 100000037 - 1 = (2 * 2 * 25000009 : ℕ) := by norm_num
    rw [hfac] at hd
    simp only [hq.dvd_mul, Nat.dvd_prime prime_2, Nat.dvd_prime prime_25000009, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl
    · change (2 : ZMod 100000037) ^ 50000018 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 100000037) ^ 50000018 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 100000037) ^ 4 ≠ 1
      reduce_mod_char; decide

theorem prime_152200066968003941981 : Nat.Prime 152200066968003941981 := by
  apply lucas_primality 152200066968003941981 (3 : ZMod 152200066968003941981)
  · change (3 : ZMod 152200066968003941981) ^ 152200066968003941980 = 1
    reduce_mod_char
  · intro q hq hd
    have hfac : 152200066968003941981 - 1 = (2 * 2 * 5 * 761 * 100000007 * 100000037 : ℕ) := by norm_num
    rw [hfac] at hd
    simp only [hq.dvd_mul, Nat.dvd_prime prime_2, Nat.dvd_prime prime_5, Nat.dvd_prime prime_761, Nat.dvd_prime prime_100000007, Nat.dvd_prime prime_100000037, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    · change (3 : ZMod 152200066968003941981) ^ 76100033484001970990 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 152200066968003941981) ^ 76100033484001970990 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 152200066968003941981) ^ 30440013393600788396 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 152200066968003941981) ^ 200000088000005180 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 152200066968003941981) ^ 1522000563140 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 152200066968003941981) ^ 1522000106540 ≠ 1
      reduce_mod_char; decide

theorem prime_103 : Nat.Prime 103 := by norm_num

theorem prime_1031 : Nat.Prime 1031 := by
  apply lucas_primality 1031 (14 : ZMod 1031)
  · change (14 : ZMod 1031) ^ 1030 = 1
    reduce_mod_char
  · intro q hq hd
    have hfac : 1031 - 1 = (2 * 5 * 103 : ℕ) := by norm_num
    rw [hfac] at hd
    simp only [hq.dvd_mul, Nat.dvd_prime prime_2, Nat.dvd_prime prime_5, Nat.dvd_prime prime_103, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl
    · change (14 : ZMod 1031) ^ 515 ≠ 1
      reduce_mod_char; decide
    · change (14 : ZMod 1031) ^ 206 ≠ 1
      reduce_mod_char; decide
    · change (14 : ZMod 1031) ^ 10 ≠ 1
      reduce_mod_char; decide

theorem prime_1175340517149630441307 : Nat.Prime 1175340517149630441307 := by
  apply lucas_primality 1175340517149630441307 (3 : ZMod 1175340517149630441307)
  · change (3 : ZMod 1175340517149630441307) ^ 1175340517149630441306 = 1
    reduce_mod_char
  · intro q hq hd
    have hfac : 1175340517149630441307 - 1 = (2 * 3 * 19 * 1031 * 100000007 * 100000037 : ℕ) := by norm_num
    rw [hfac] at hd
    simp only [hq.dvd_mul, Nat.dvd_prime prime_2, Nat.dvd_prime prime_3, Nat.dvd_prime prime_19, Nat.dvd_prime prime_1031, Nat.dvd_prime prime_100000007, Nat.dvd_prime prime_100000037, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    · change (3 : ZMod 1175340517149630441307) ^ 587670258574815220653 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 1175340517149630441307) ^ 391780172383210147102 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 1175340517149630441307) ^ 61860027218401602174 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 1175340517149630441307) ^ 1140000501600029526 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 1175340517149630441307) ^ 11753404348758 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 1175340517149630441307) ^ 11753400822738 ≠ 1
      reduce_mod_char; decide

theorem prime_3969001746360102797101 : Nat.Prime 3969001746360102797101 := by
  apply lucas_primality 3969001746360102797101 (2 : ZMod 3969001746360102797101)
  · change (2 : ZMod 3969001746360102797101) ^ 3969001746360102797100 = 1
    reduce_mod_char
  · intro q hq hd
    have hfac : 3969001746360102797101 - 1 = (2 * 2 * 3 * 3 * 3 * 3 * 5 * 5 * 7 * 7 * 100000007 * 100000037 : ℕ) := by norm_num
    rw [hfac] at hd
    simp only [hq.dvd_mul, Nat.dvd_prime prime_2, Nat.dvd_prime prime_3, Nat.dvd_prime prime_5, Nat.dvd_prime prime_7, Nat.dvd_prime prime_100000007, Nat.dvd_prime prime_100000037, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (2 : ZMod 3969001746360102797101) ^ 1984500873180051398550 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 3969001746360102797101) ^ 1984500873180051398550 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 3969001746360102797101) ^ 1323000582120034265700 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 3969001746360102797101) ^ 1323000582120034265700 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 3969001746360102797101) ^ 1323000582120034265700 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 3969001746360102797101) ^ 1323000582120034265700 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 3969001746360102797101) ^ 793800349272020559420 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 3969001746360102797101) ^ 793800349272020559420 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 3969001746360102797101) ^ 567000249480014685300 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 3969001746360102797101) ^ 567000249480014685300 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 3969001746360102797101) ^ 39690014685300 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 3969001746360102797101) ^ 39690002778300 ≠ 1
      reduce_mod_char; decide

theorem prime_8189103603204212097691 : Nat.Prime 8189103603204212097691 := by
  apply lucas_primality 8189103603204212097691 (2 : ZMod 8189103603204212097691)
  · change (2 : ZMod 8189103603204212097691) ^ 8189103603204212097690 = 1
    reduce_mod_char
  · intro q hq hd
    have hfac : 8189103603204212097691 - 1 = (2 * 3 * 3 * 3 * 3 * 3 * 5 * 337 * 100000007 * 100000037 : ℕ) := by norm_num
    rw [hfac] at hd
    simp only [hq.dvd_mul, Nat.dvd_prime prime_2, Nat.dvd_prime prime_3, Nat.dvd_prime prime_5, Nat.dvd_prime prime_337, Nat.dvd_prime prime_100000007, Nat.dvd_prime prime_100000037, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (2 : ZMod 8189103603204212097691) ^ 4094551801602106048845 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 8189103603204212097691) ^ 2729701201068070699230 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 8189103603204212097691) ^ 2729701201068070699230 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 8189103603204212097691) ^ 2729701201068070699230 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 8189103603204212097691) ^ 2729701201068070699230 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 8189103603204212097691) ^ 2729701201068070699230 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 8189103603204212097691) ^ 1637820720640842419538 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 8189103603204212097691) ^ 24300010692000629370 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 8189103603204212097691) ^ 81891030299670 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 8189103603204212097691) ^ 81891005732370 ≠ 1
      reduce_mod_char; decide

theorem prime_353 : Nat.Prime 353 := by norm_num

theorem prime_12602105544924326394391 : Nat.Prime 12602105544924326394391 := by
  apply lucas_primality 12602105544924326394391 (6 : ZMod 12602105544924326394391)
  · change (6 : ZMod 12602105544924326394391) ^ 12602105544924326394390 = 1
    reduce_mod_char
  · intro q hq hd
    have hfac : 12602105544924326394391 - 1 = (2 * 3 * 5 * 7 * 17 * 353 * 100000007 * 100000037 : ℕ) := by norm_num
    rw [hfac] at hd
    simp only [hq.dvd_mul, Nat.dvd_prime prime_2, Nat.dvd_prime prime_3, Nat.dvd_prime prime_5, Nat.dvd_prime prime_7, Nat.dvd_prime prime_17, Nat.dvd_prime prime_353, Nat.dvd_prime prime_100000007, Nat.dvd_prime prime_100000037, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (6 : ZMod 12602105544924326394391) ^ 6301052772462163197195 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 12602105544924326394391) ^ 4200701848308108798130 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 12602105544924326394391) ^ 2520421108984865278878 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 12602105544924326394391) ^ 1800300792132046627770 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 12602105544924326394391) ^ 741300326172019199670 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 12602105544924326394391) ^ 35700015708000924630 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 12602105544924326394391) ^ 126021046627770 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 12602105544924326394391) ^ 126021008821470 ≠ 1
      reduce_mod_char; decide

theorem prime_135731 : Nat.Prime 135731 := by
  apply lucas_primality 135731 (6 : ZMod 135731)
  · change (6 : ZMod 135731) ^ 135730 = 1
    reduce_mod_char
  · intro q hq hd
    have hfac : 135731 - 1 = (2 * 5 * 7 * 7 * 277 : ℕ) := by norm_num
    rw [hfac] at hd
    simp only [hq.dvd_mul, Nat.dvd_prime prime_2, Nat.dvd_prime prime_5, Nat.dvd_prime prime_7, Nat.dvd_prime prime_277, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · change (6 : ZMod 135731) ^ 67865 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 135731) ^ 27146 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 135731) ^ 19390 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 135731) ^ 19390 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 135731) ^ 490 ≠ 1
      reduce_mod_char; decide

theorem prime_16287727166597221851949 : Nat.Prime 16287727166597221851949 := by
  apply lucas_primality 16287727166597221851949 (2 : ZMod 16287727166597221851949)
  · change (2 : ZMod 16287727166597221851949) ^ 16287727166597221851948 = 1
    reduce_mod_char
  · intro q hq hd
    have hfac : 16287727166597221851949 - 1 = (2 * 2 * 3 * 135731 * 100000007 * 100000037 : ℕ) := by norm_num
    rw [hfac] at hd
    simp only [hq.dvd_mul, Nat.dvd_prime prime_2, Nat.dvd_prime prime_3, Nat.dvd_prime prime_135731, Nat.dvd_prime prime_100000007, Nat.dvd_prime prime_100000037, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    · change (2 : ZMod 16287727166597221851949) ^ 8143863583298610925974 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 16287727166597221851949) ^ 8143863583298610925974 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 16287727166597221851949) ^ 5429242388865740617316 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 16287727166597221851949) ^ 120000052800003108 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 16287727166597221851949) ^ 162877260264564 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 16287727166597221851949) ^ 162877211401404 ≠ 1
      reduce_mod_char; decide

theorem prime_9883 : Nat.Prime 9883 := by
  apply lucas_primality 9883 (2 : ZMod 9883)
  · change (2 : ZMod 9883) ^ 9882 = 1
    reduce_mod_char
  · intro q hq hd
    have hfac : 9883 - 1 = (2 * 3 * 3 * 3 * 3 * 61 : ℕ) := by norm_num
    rw [hfac] at hd
    simp only [hq.dvd_mul, Nat.dvd_prime prime_2, Nat.dvd_prime prime_3, Nat.dvd_prime prime_61, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    · change (2 : ZMod 9883) ^ 4941 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 9883) ^ 3294 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 9883) ^ 3294 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 9883) ^ 3294 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 9883) ^ 3294 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 9883) ^ 162 ≠ 1
      reduce_mod_char; decide

theorem prime_158129 : Nat.Prime 158129 := by
  apply lucas_primality 158129 (3 : ZMod 158129)
  · change (3 : ZMod 158129) ^ 158128 = 1
    reduce_mod_char
  · intro q hq hd
    have hfac : 158129 - 1 = (2 * 2 * 2 * 2 * 9883 : ℕ) := by norm_num
    rw [hfac] at hd
    simp only [hq.dvd_mul, Nat.dvd_prime prime_2, Nat.dvd_prime prime_9883, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · change (3 : ZMod 158129) ^ 79064 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 158129) ^ 79064 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 158129) ^ 79064 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 158129) ^ 79064 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 158129) ^ 16 ≠ 1
      reduce_mod_char; decide

theorem prime_18975488349211691464933 : Nat.Prime 18975488349211691464933 := by
  apply lucas_primality 18975488349211691464933 (2 : ZMod 18975488349211691464933)
  · change (2 : ZMod 18975488349211691464933) ^ 18975488349211691464932 = 1
    reduce_mod_char
  · intro q hq hd
    have hfac : 18975488349211691464933 - 1 = (2 * 2 * 3 * 158129 * 100000007 * 100000037 : ℕ) := by norm_num
    rw [hfac] at hd
    simp only [hq.dvd_mul, Nat.dvd_prime prime_2, Nat.dvd_prime prime_3, Nat.dvd_prime prime_158129, Nat.dvd_prime prime_100000007, Nat.dvd_prime prime_100000037, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    · change (2 : ZMod 18975488349211691464933) ^ 9487744174605845732466 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 18975488349211691464933) ^ 9487744174605845732466 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 18975488349211691464933) ^ 6325162783070563821644 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 18975488349211691464933) ^ 120000052800003108 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 18975488349211691464933) ^ 189754870209276 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 18975488349211691464933) ^ 189754813282836 ≠ 1
      reduce_mod_char; decide

theorem prime_199 : Nat.Prime 199 := by norm_num

theorem prime_3583 : Nat.Prime 3583 := by
  apply lucas_primality 3583 (3 : ZMod 3583)
  · change (3 : ZMod 3583) ^ 3582 = 1
    reduce_mod_char
  · intro q hq hd
    have hfac : 3583 - 1 = (2 * 3 * 3 * 199 : ℕ) := by norm_num
    rw [hfac] at hd
    simp only [hq.dvd_mul, Nat.dvd_prime prime_2, Nat.dvd_prime prime_3, Nat.dvd_prime prime_199, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · change (3 : ZMod 3583) ^ 1791 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 3583) ^ 1194 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 3583) ^ 1194 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 3583) ^ 18 ≠ 1
      reduce_mod_char; decide

theorem prime_20781409143816538238261 : Nat.Prime 20781409143816538238261 := by
  apply lucas_primality 20781409143816538238261 (2 : ZMod 20781409143816538238261)
  · change (2 : ZMod 20781409143816538238261) ^ 20781409143816538238260 = 1
    reduce_mod_char
  · intro q hq hd
    have hfac : 20781409143816538238261 - 1 = (2 * 2 * 5 * 29 * 3583 * 100000007 * 100000037 : ℕ) := by norm_num
    rw [hfac] at hd
    simp only [hq.dvd_mul, Nat.dvd_prime prime_2, Nat.dvd_prime prime_5, Nat.dvd_prime prime_29, Nat.dvd_prime prime_3583, Nat.dvd_prime prime_100000007, Nat.dvd_prime prime_100000037, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (2 : ZMod 20781409143816538238261) ^ 10390704571908269119130 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 20781409143816538238261) ^ 10390704571908269119130 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 20781409143816538238261) ^ 4156281828763307647652 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 20781409143816538238261) ^ 716600315304018559940 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 20781409143816538238261) ^ 5800002552000150220 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 20781409143816538238261) ^ 207814076891180 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 20781409143816538238261) ^ 207814014546980 ≠ 1
      reduce_mod_char; decide

theorem prime_2917 : Nat.Prime 2917 := by
  apply lucas_primality 2917 (5 : ZMod 2917)
  · change (5 : ZMod 2917) ^ 2916 = 1
    reduce_mod_char
  · intro q hq hd
    have hfac : 2917 - 1 = (2 * 2 * 3 * 3 * 3 * 3 * 3 * 3 : ℕ) := by norm_num
    rw [hfac] at hd
    simp only [hq.dvd_mul, Nat.dvd_prime prime_2, Nat.dvd_prime prime_3, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (5 : ZMod 2917) ^ 1458 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 2917) ^ 1458 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 2917) ^ 972 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 2917) ^ 972 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 2917) ^ 972 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 2917) ^ 972 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 2917) ^ 972 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 2917) ^ 972 ≠ 1
      reduce_mod_char; decide

theorem prime_274199 : Nat.Prime 274199 := by
  apply lucas_primality 274199 (7 : ZMod 274199)
  · change (7 : ZMod 274199) ^ 274198 = 1
    reduce_mod_char
  · intro q hq hd
    have hfac : 274199 - 1 = (2 * 47 * 2917 : ℕ) := by norm_num
    rw [hfac] at hd
    simp only [hq.dvd_mul, Nat.dvd_prime prime_2, Nat.dvd_prime prime_47, Nat.dvd_prime prime_2917, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl
    · change (7 : ZMod 274199) ^ 137099 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 274199) ^ 5834 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 274199) ^ 94 ≠ 1
      reduce_mod_char; decide

theorem prime_21935929651805368140329 : Nat.Prime 21935929651805368140329 := by
  apply lucas_primality 21935929651805368140329 (3 : ZMod 21935929651805368140329)
  · change (3 : ZMod 21935929651805368140329) ^ 21935929651805368140328 = 1
    reduce_mod_char
  · intro q hq hd
    have hfac : 21935929651805368140329 - 1 = (2 * 2 * 2 * 274199 * 100000007 * 100000037 : ℕ) := by norm_num
    rw [hfac] at hd
    simp only [hq.dvd_mul, Nat.dvd_prime prime_2, Nat.dvd_prime prime_274199, Nat.dvd_prime prime_100000007, Nat.dvd_prime prime_100000037, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    · change (3 : ZMod 21935929651805368140329) ^ 10967964825902684070164 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 21935929651805368140329) ^ 10967964825902684070164 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 21935929651805368140329) ^ 10967964825902684070164 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 21935929651805368140329) ^ 80000035200002072 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 21935929651805368140329) ^ 219359281162904 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 21935929651805368140329) ^ 219359215355144 ≠ 1
      reduce_mod_char; decide

theorem prime_157 : Nat.Prime 157 := by norm_num

theorem prime_1571 : Nat.Prime 1571 := by
  apply lucas_primality 1571 (2 : ZMod 1571)
  · change (2 : ZMod 1571) ^ 1570 = 1
    reduce_mod_char
  · intro q hq hd
    have hfac : 1571 - 1 = (2 * 5 * 157 : ℕ) := by norm_num
    rw [hfac] at hd
    simp only [hq.dvd_mul, Nat.dvd_prime prime_2, Nat.dvd_prime prime_5, Nat.dvd_prime prime_157, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl
    · change (2 : ZMod 1571) ^ 785 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 1571) ^ 314 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 1571) ^ 10 ≠ 1
      reduce_mod_char; decide

theorem prime_22653829967681386733939 : Nat.Prime 22653829967681386733939 := by
  apply lucas_primality 22653829967681386733939 (6 : ZMod 22653829967681386733939)
  · change (6 : ZMod 22653829967681386733939) ^ 22653829967681386733938 = 1
    reduce_mod_char
  · intro q hq hd
    have hfac : 22653829967681386733939 - 1 = (2 * 7 * 103 * 1571 * 100000007 * 100000037 : ℕ) := by norm_num
    rw [hfac] at hd
    simp only [hq.dvd_mul, Nat.dvd_prime prime_2, Nat.dvd_prime prime_7, Nat.dvd_prime prime_103, Nat.dvd_prime prime_1571, Nat.dvd_prime prime_100000007, Nat.dvd_prime prime_100000037, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    · change (6 : ZMod 22653829967681386733939) ^ 11326914983840693366969 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 22653829967681386733939) ^ 3236261423954483819134 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 22653829967681386733939) ^ 219940096773605696446 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 22653829967681386733939) ^ 14420006344800373478 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 22653829967681386733939) ^ 226538283819134 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 22653829967681386733939) ^ 226538215857674 ≠ 1
      reduce_mod_char; decide

theorem prime_191 : Nat.Prime 191 := by norm_num

theorem prime_23091910160436598080211 : Nat.Prime 23091910160436598080211 := by
  apply lucas_primality 23091910160436598080211 (2 : ZMod 23091910160436598080211)
  · change (2 : ZMod 23091910160436598080211) ^ 23091910160436598080210 = 1
    reduce_mod_char
  · intro q hq hd
    have hfac : 23091910160436598080211 - 1 = (2 * 3 * 5 * 13 * 31 * 191 * 100000007 * 100000037 : ℕ) := by norm_num
    rw [hfac] at hd
    simp only [hq.dvd_mul, Nat.dvd_prime prime_2, Nat.dvd_prime prime_3, Nat.dvd_prime prime_5, Nat.dvd_prime prime_13, Nat.dvd_prime prime_31, Nat.dvd_prime prime_191, Nat.dvd_prime prime_100000007, Nat.dvd_prime prime_100000037, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (2 : ZMod 23091910160436598080211) ^ 11545955080218299040105 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 23091910160436598080211) ^ 7697303386812199360070 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 23091910160436598080211) ^ 4618382032087319616042 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 23091910160436598080211) ^ 1776300781572046006170 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 23091910160436598080211) ^ 744900327756019292910 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 23091910160436598080211) ^ 120900053196003131310 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 23091910160436598080211) ^ 230919085440030 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 23091910160436598080211) ^ 230919016164330 ≠ 1
      reduce_mod_char; decide

theorem prime_487 : Nat.Prime 487 := by norm_num

theorem prime_788941 : Nat.Prime 788941 := by
  apply lucas_primality 788941 (2 : ZMod 788941)
  · change (2 : ZMod 788941) ^ 788940 = 1
    reduce_mod_char
  · intro q hq hd
    have hfac : 788941 - 1 = (2 * 2 * 3 * 3 * 3 * 3 * 5 * 487 : ℕ) := by norm_num
    rw [hfac] at hd
    simp only [hq.dvd_mul, Nat.dvd_prime prime_2, Nat.dvd_prime prime_3, Nat.dvd_prime prime_5, Nat.dvd_prime prime_487, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (2 : ZMod 788941) ^ 394470 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 788941) ^ 394470 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 788941) ^ 262980 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 788941) ^ 262980 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 788941) ^ 262980 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 788941) ^ 262980 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 788941) ^ 157788 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 788941) ^ 1620 ≠ 1
      reduce_mod_char; decide

theorem prime_449696371 : Nat.Prime 449696371 := by
  apply lucas_primality 449696371 (3 : ZMod 449696371)
  · change (3 : ZMod 449696371) ^ 449696370 = 1
    reduce_mod_char
  · intro q hq hd
    have hfac : 449696371 - 1 = (2 * 3 * 5 * 19 * 788941 : ℕ) := by norm_num
    rw [hfac] at hd
    simp only [hq.dvd_mul, Nat.dvd_prime prime_2, Nat.dvd_prime prime_3, Nat.dvd_prime prime_5, Nat.dvd_prime prime_19, Nat.dvd_prime prime_788941, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · change (3 : ZMod 449696371) ^ 224848185 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 449696371) ^ 149898790 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 449696371) ^ 89939274 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 449696371) ^ 23668230 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 449696371) ^ 570 ≠ 1
      reduce_mod_char; decide

theorem prime_24081240667051 : Nat.Prime 24081240667051 := by
  apply lucas_primality 24081240667051 (2 : ZMod 24081240667051)
  · change (2 : ZMod 24081240667051) ^ 24081240667050 = 1
    reduce_mod_char
  · intro q hq hd
    have hfac : 24081240667051 - 1 = (2 * 3 * 3 * 5 * 5 * 7 * 17 * 449696371 : ℕ) := by norm_num
    rw [hfac] at hd
    simp only [hq.dvd_mul, Nat.dvd_prime prime_2, Nat.dvd_prime prime_3, Nat.dvd_prime prime_5, Nat.dvd_prime prime_7, Nat.dvd_prime prime_17, Nat.dvd_prime prime_449696371, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (2 : ZMod 24081240667051) ^ 12040620333525 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 24081240667051) ^ 8027080222350 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 24081240667051) ^ 8027080222350 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 24081240667051) ^ 4816248133410 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 24081240667051) ^ 4816248133410 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 24081240667051) ^ 3440177238150 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 24081240667051) ^ 1416543568650 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 24081240667051) ^ 53550 ≠ 1
      reduce_mod_char; decide

theorem prime_6449 : Nat.Prime 6449 := by
  apply lucas_primality 6449 (3 : ZMod 6449)
  · change (3 : ZMod 6449) ^ 6448 = 1
    reduce_mod_char
  · intro q hq hd
    have hfac : 6449 - 1 = (2 * 2 * 2 * 2 * 13 * 31 : ℕ) := by norm_num
    rw [hfac] at hd
    simp only [hq.dvd_mul, Nat.dvd_prime prime_2, Nat.dvd_prime prime_13, Nat.dvd_prime prime_31, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    · change (3 : ZMod 6449) ^ 3224 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 6449) ^ 3224 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 6449) ^ 3224 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 6449) ^ 3224 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 6449) ^ 496 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 6449) ^ 208 ≠ 1
      reduce_mod_char; decide

theorem prime_2708581 : Nat.Prime 2708581 := by
  apply lucas_primality 2708581 (2 : ZMod 2708581)
  · change (2 : ZMod 2708581) ^ 2708580 = 1
    reduce_mod_char
  · intro q hq hd
    have hfac : 2708581 - 1 = (2 * 2 * 3 * 5 * 7 * 6449 : ℕ) := by norm_num
    rw [hfac] at hd
    simp only [hq.dvd_mul, Nat.dvd_prime prime_2, Nat.dvd_prime prime_3, Nat.dvd_prime prime_5, Nat.dvd_prime prime_7, Nat.dvd_prime prime_6449, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    · change (2 : ZMod 2708581) ^ 1354290 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 2708581) ^ 1354290 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 2708581) ^ 902860 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 2708581) ^ 541716 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 2708581) ^ 386940 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 2708581) ^ 420 ≠ 1
      reduce_mod_char; decide

theorem prime_47671028936971793 : Nat.Prime 47671028936971793 := by
  apply lucas_primality 47671028936971793 (3 : ZMod 47671028936971793)
  · change (3 : ZMod 47671028936971793) ^ 47671028936971792 = 1
    reduce_mod_char
  · intro q hq hd
    have hfac : 47671028936971793 - 1 = (2 * 2 * 2 * 2 * 11 * 2708581 * 100000007 : ℕ) := by norm_num
    rw [hfac] at hd
    simp only [hq.dvd_mul, Nat.dvd_prime prime_2, Nat.dvd_prime prime_11, Nat.dvd_prime prime_2708581, Nat.dvd_prime prime_100000007, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (3 : ZMod 47671028936971793) ^ 23835514468485896 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 47671028936971793) ^ 23835514468485896 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 47671028936971793) ^ 23835514468485896 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 47671028936971793) ^ 23835514468485896 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 47671028936971793) ^ 4333729903361072 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 47671028936971793) ^ 17600001232 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 47671028936971793) ^ 476710256 ≠ 1
      reduce_mod_char; decide

theorem prime_71 : Nat.Prime 71 := by norm_num

theorem prime_373 : Nat.Prime 373 := by norm_num

theorem prime_20143 : Nat.Prime 20143 := by
  apply lucas_primality 20143 (5 : ZMod 20143)
  · change (5 : ZMod 20143) ^ 20142 = 1
    reduce_mod_char
  · intro q hq hd
    have hfac : 20143 - 1 = (2 * 3 * 3 * 3 * 373 : ℕ) := by norm_num
    rw [hfac] at hd
    simp only [hq.dvd_mul, Nat.dvd_prime prime_2, Nat.dvd_prime prime_3, Nat.dvd_prime prime_373, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · change (5 : ZMod 20143) ^ 10071 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 20143) ^ 6714 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 20143) ^ 6714 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 20143) ^ 6714 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 20143) ^ 54 ≠ 1
      reduce_mod_char; decide

theorem prime_4421461324302271037 : Nat.Prime 4421461324302271037 := by
  apply lucas_primality 4421461324302271037 (2 : ZMod 4421461324302271037)
  · change (2 : ZMod 4421461324302271037) ^ 4421461324302271036 = 1
    reduce_mod_char
  · intro q hq hd
    have hfac : 4421461324302271037 - 1 = (2 * 2 * 59 * 71 * 131 * 20143 * 100000007 : ℕ) := by norm_num
    rw [hfac] at hd
    simp only [hq.dvd_mul, Nat.dvd_prime prime_2, Nat.dvd_prime prime_59, Nat.dvd_prime prime_71, Nat.dvd_prime prime_131, Nat.dvd_prime prime_20143, Nat.dvd_prime prime_100000007, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (2 : ZMod 4421461324302271037) ^ 2210730662151135518 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 4421461324302271037) ^ 2210730662151135518 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 4421461324302271037) ^ 74940022445801204 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 4421461324302271037) ^ 62274103159186916 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 4421461324302271037) ^ 33751613162612756 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 4421461324302271037) ^ 219503615365252 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 4421461324302271037) ^ 44214610148 ≠ 1
      reduce_mod_char; decide

theorem prime_131880058027203415693 : Nat.Prime 131880058027203415693 := by
  apply lucas_primality 131880058027203415693 (2 : ZMod 131880058027203415693)
  · change (2 : ZMod 131880058027203415693) ^ 131880058027203415692 = 1
    reduce_mod_char
  · intro q hq hd
    have hfac : 131880058027203415693 - 1 = (2 * 2 * 3 * 7 * 157 * 100000007 * 100000037 : ℕ) := by norm_num
    rw [hfac] at hd
    simp only [hq.dvd_mul, Nat.dvd_prime prime_2, Nat.dvd_prime prime_3, Nat.dvd_prime prime_7, Nat.dvd_prime prime_157, Nat.dvd_prime prime_100000007, Nat.dvd_prime prime_100000037, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (2 : ZMod 131880058027203415693) ^ 65940029013601707846 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 131880058027203415693) ^ 65940029013601707846 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 131880058027203415693) ^ 43960019342401138564 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 131880058027203415693) ^ 18840008289600487956 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 131880058027203415693) ^ 840000369600021756 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 131880058027203415693) ^ 1318800487956 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 131880058027203415693) ^ 1318800092316 ≠ 1
      reduce_mod_char; decide

theorem prime_1000980440431225925383 : Nat.Prime 1000980440431225925383 := by
  apply lucas_primality 1000980440431225925383 (10 : ZMod 1000980440431225925383)
  · change (10 : ZMod 1000980440431225925383) ^ 1000980440431225925382 = 1
    reduce_mod_char
  · intro q hq hd
    have hfac : 1000980440431225925383 - 1 = (2 * 3 * 3 * 67 * 83 * 100000007 * 100000037 : ℕ) := by norm_num
    rw [hfac] at hd
    simp only [hq.dvd_mul, Nat.dvd_prime prime_2, Nat.dvd_prime prime_3, Nat.dvd_prime prime_67, Nat.dvd_prime prime_83, Nat.dvd_prime prime_100000007, Nat.dvd_prime prime_100000037, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (10 : ZMod 1000980440431225925383) ^ 500490220215612962691 ≠ 1
      reduce_mod_char; decide
    · change (10 : ZMod 1000980440431225925383) ^ 333660146810408641794 ≠ 1
      reduce_mod_char; decide
    · change (10 : ZMod 1000980440431225925383) ^ 333660146810408641794 ≠ 1
      reduce_mod_char; decide
    · change (10 : ZMod 1000980440431225925383) ^ 14940006573600386946 ≠ 1
      reduce_mod_char; decide
    · change (10 : ZMod 1000980440431225925383) ^ 12060005306400312354 ≠ 1
      reduce_mod_char; decide
    · change (10 : ZMod 1000980440431225925383) ^ 10009803703626 ≠ 1
      reduce_mod_char; decide
    · change (10 : ZMod 1000980440431225925383) ^ 10009800700686 ≠ 1
      reduce_mod_char; decide

theorem prime_1049 : Nat.Prime 1049 := by
  apply lucas_primality 1049 (3 : ZMod 1049)
  · change (3 : ZMod 1049) ^ 1048 = 1
    reduce_mod_char
  · intro q hq hd
    have hfac : 1049 - 1 = (2 * 2 * 2 * 131 : ℕ) := by norm_num
    rw [hfac] at hd
    simp only [hq.dvd_mul, Nat.dvd_prime prime_2, Nat.dvd_prime prime_131, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · change (3 : ZMod 1049) ^ 524 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 1049) ^ 524 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 1049) ^ 524 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 1049) ^ 8 ≠ 1
      reduce_mod_char; decide

theorem prime_3356801476992086941121 : Nat.Prime 3356801476992086941121 := by
  apply lucas_primality 3356801476992086941121 (3 : ZMod 3356801476992086941121)
  · change (3 : ZMod 3356801476992086941121) ^ 3356801476992086941120 = 1
    reduce_mod_char
  · intro q hq hd
    have hfac : 3356801476992086941121 - 1 = (2 * 2 * 2 * 2 * 2 * 2 * 5 * 1049 * 100000007 * 100000037 : ℕ) := by norm_num
    rw [hfac] at hd
    simp only [hq.dvd_mul, Nat.dvd_prime prime_2, Nat.dvd_prime prime_5, Nat.dvd_prime prime_1049, Nat.dvd_prime prime_100000007, Nat.dvd_prime prime_100000037, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (3 : ZMod 3356801476992086941121) ^ 1678400738496043470560 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 3356801476992086941121) ^ 1678400738496043470560 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 3356801476992086941121) ^ 1678400738496043470560 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 3356801476992086941121) ^ 1678400738496043470560 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 3356801476992086941121) ^ 1678400738496043470560 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 3356801476992086941121) ^ 1678400738496043470560 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 3356801476992086941121) ^ 671360295398417388224 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 3356801476992086941121) ^ 3200001408000082880 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 3356801476992086941121) ^ 33568012420160 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 3356801476992086941121) ^ 33568002349760 ≠ 1
      reduce_mod_char; decide

theorem prime_6910203040488178974181 : Nat.Prime 6910203040488178974181 := by
  apply lucas_primality 6910203040488178974181 (2 : ZMod 6910203040488178974181)
  · change (2 : ZMod 6910203040488178974181) ^ 6910203040488178974180 = 1
    reduce_mod_char
  · intro q hq hd
    have hfac : 6910203040488178974181 - 1 = (2 * 2 * 3 * 3 * 5 * 11 * 349 * 100000007 * 100000037 : ℕ) := by norm_num
    rw [hfac] at hd
    simp only [hq.dvd_mul, Nat.dvd_prime prime_2, Nat.dvd_prime prime_3, Nat.dvd_prime prime_5, Nat.dvd_prime prime_11, Nat.dvd_prime prime_349, Nat.dvd_prime prime_100000007, Nat.dvd_prime prime_100000037, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (2 : ZMod 6910203040488178974181) ^ 3455101520244089487090 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 6910203040488178974181) ^ 3455101520244089487090 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 6910203040488178974181) ^ 2303401013496059658060 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 6910203040488178974181) ^ 2303401013496059658060 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 6910203040488178974181) ^ 1382040608097635794836 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 6910203040488178974181) ^ 628200276408016270380 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 6910203040488178974181) ^ 19800008712000512820 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 6910203040488178974181) ^ 69102025567740 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 6910203040488178974181) ^ 69102004837140 ≠ 1
      reduce_mod_char; decide

theorem prime_10633144678581875398327 : Nat.Prime 10633144678581875398327 := by
  apply lucas_primality 10633144678581875398327 (5 : ZMod 10633144678581875398327)
  · change (5 : ZMod 10633144678581875398327) ^ 10633144678581875398326 = 1
    reduce_mod_char
  · intro q hq hd
    have hfac : 10633144678581875398327 - 1 = (2 * 3 * 3 * 3 * 7 * 29 * 97 * 100000007 * 100000037 : ℕ) := by norm_num
    rw [hfac] at hd
    simp only [hq.dvd_mul, Nat.dvd_prime prime_2, Nat.dvd_prime prime_3, Nat.dvd_prime prime_7, Nat.dvd_prime prime_29, Nat.dvd_prime prime_97, Nat.dvd_prime prime_100000007, Nat.dvd_prime prime_100000037, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (5 : ZMod 10633144678581875398327) ^ 5316572339290937699163 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 10633144678581875398327) ^ 3544381559527291799442 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 10633144678581875398327) ^ 3544381559527291799442 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 10633144678581875398327) ^ 3544381559527291799442 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 10633144678581875398327) ^ 1519020668368839342618 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 10633144678581875398327) ^ 366660161330409496494 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 10633144678581875398327) ^ 109620048232802839158 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 10633144678581875398327) ^ 106331439342618 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 10633144678581875398327) ^ 106331407443198 ≠ 1
      reduce_mod_char; decide

theorem prime_4093 : Nat.Prime 4093 := by
  apply lucas_primality 4093 (2 : ZMod 4093)
  · change (2 : ZMod 4093) ^ 4092 = 1
    reduce_mod_char
  · intro q hq hd
    have hfac : 4093 - 1 = (2 * 2 * 3 * 11 * 31 : ℕ) := by norm_num
    rw [hfac] at hd
    simp only [hq.dvd_mul, Nat.dvd_prime prime_2, Nat.dvd_prime prime_3, Nat.dvd_prime prime_11, Nat.dvd_prime prime_31, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · change (2 : ZMod 4093) ^ 2046 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 4093) ^ 2046 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 4093) ^ 1364 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 4093) ^ 372 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 4093) ^ 132 ≠ 1
      reduce_mod_char; decide

theorem prime_13752486051091556189233 : Nat.Prime 13752486051091556189233 := by
  apply lucas_primality 13752486051091556189233 (5 : ZMod 13752486051091556189233)
  · change (5 : ZMod 13752486051091556189233) ^ 13752486051091556189232 = 1
    reduce_mod_char
  · intro q hq hd
    have hfac : 13752486051091556189233 - 1 = (2 * 2 * 2 * 2 * 3 * 7 * 4093 * 100000007 * 100000037 : ℕ) := by norm_num
    rw [hfac] at hd
    simp only [hq.dvd_mul, Nat.dvd_prime prime_2, Nat.dvd_prime prime_3, Nat.dvd_prime prime_7, Nat.dvd_prime prime_4093, Nat.dvd_prime prime_100000007, Nat.dvd_prime prime_100000037, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (5 : ZMod 13752486051091556189233) ^ 6876243025545778094616 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 13752486051091556189233) ^ 6876243025545778094616 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 13752486051091556189233) ^ 6876243025545778094616 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 13752486051091556189233) ^ 6876243025545778094616 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 13752486051091556189233) ^ 4584162017030518729744 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 13752486051091556189233) ^ 1964640864441650884176 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 13752486051091556189233) ^ 3360001478400087024 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 13752486051091556189233) ^ 137524850884176 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 13752486051091556189233) ^ 137524809626736 ≠ 1
      reduce_mod_char; decide

theorem prime_389 : Nat.Prime 389 := by norm_num

theorem prime_16034587055215615295623 : Nat.Prime 16034587055215615295623 := by
  apply lucas_primality 16034587055215615295623 (3 : ZMod 16034587055215615295623)
  · change (3 : ZMod 16034587055215615295623) ^ 16034587055215615295622 = 1
    reduce_mod_char
  · intro q hq hd
    have hfac : 16034587055215615295623 - 1 = (2 * 3 * 3 * 229 * 389 * 100000007 * 100000037 : ℕ) := by norm_num
    rw [hfac] at hd
    simp only [hq.dvd_mul, Nat.dvd_prime prime_2, Nat.dvd_prime prime_3, Nat.dvd_prime prime_229, Nat.dvd_prime prime_389, Nat.dvd_prime prime_100000007, Nat.dvd_prime prime_100000037, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (3 : ZMod 16034587055215615295623) ^ 8017293527607807647811 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 16034587055215615295623) ^ 5344862351738538431874 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 16034587055215615295623) ^ 5344862351738538431874 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 16034587055215615295623) ^ 70020030808801813518 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 16034587055215615295623) ^ 41220018136801067598 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 16034587055215615295623) ^ 160345859327946 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 16034587055215615295623) ^ 160345811224206 ≠ 1
      reduce_mod_char; decide

theorem prime_307 : Nat.Prime 307 := by norm_num

theorem prime_17572687731979655132413 : Nat.Prime 17572687731979655132413 := by
  apply lucas_primality 17572687731979655132413 (2 : ZMod 17572687731979655132413)
  · change (2 : ZMod 17572687731979655132413) ^ 17572687731979655132412 = 1
    reduce_mod_char
  · intro q hq hd
    have hfac : 17572687731979655132413 - 1 = (2 * 2 * 3 * 3 * 3 * 53 * 307 * 100000007 * 100000037 : ℕ) := by norm_num
    rw [hfac] at hd
    simp only [hq.dvd_mul, Nat.dvd_prime prime_2, Nat.dvd_prime prime_3, Nat.dvd_prime prime_53, Nat.dvd_prime prime_307, Nat.dvd_prime prime_100000007, Nat.dvd_prime prime_100000037, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (2 : ZMod 17572687731979655132413) ^ 8786343865989827566206 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 17572687731979655132413) ^ 8786343865989827566206 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 17572687731979655132413) ^ 5857562577326551710804 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 17572687731979655132413) ^ 5857562577326551710804 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 17572687731979655132413) ^ 5857562577326551710804 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 17572687731979655132413) ^ 331560145886408587404 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 17572687731979655132413) ^ 57240025185601482516 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 17572687731979655132413) ^ 175726865018916 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 17572687731979655132413) ^ 175726812300876 ≠ 1
      reduce_mod_char; decide

theorem prime_167 : Nat.Prime 167 := by norm_num

theorem prime_463 : Nat.Prime 463 := by norm_num

theorem prime_5557 : Nat.Prime 5557 := by
  apply lucas_primality 5557 (2 : ZMod 5557)
  · change (2 : ZMod 5557) ^ 5556 = 1
    reduce_mod_char
  · intro q hq hd
    have hfac : 5557 - 1 = (2 * 2 * 3 * 463 : ℕ) := by norm_num
    rw [hfac] at hd
    simp only [hq.dvd_mul, Nat.dvd_prime prime_2, Nat.dvd_prime prime_3, Nat.dvd_prime prime_463, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · change (2 : ZMod 5557) ^ 2778 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 5557) ^ 2778 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 5557) ^ 1852 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 5557) ^ 12 ≠ 1
      reduce_mod_char; decide

theorem prime_18560388166567680713843 : Nat.Prime 18560388166567680713843 := by
  apply lucas_primality 18560388166567680713843 (2 : ZMod 18560388166567680713843)
  · change (2 : ZMod 18560388166567680713843) ^ 18560388166567680713842 = 1
    reduce_mod_char
  · intro q hq hd
    have hfac : 18560388166567680713843 - 1 = (2 * 167 * 5557 * 100000007 * 100000037 : ℕ) := by norm_num
    rw [hfac] at hd
    simp only [hq.dvd_mul, Nat.dvd_prime prime_2, Nat.dvd_prime prime_167, Nat.dvd_prime prime_5557, Nat.dvd_prime prime_100000007, Nat.dvd_prime prime_100000037, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · change (2 : ZMod 18560388166567680713843) ^ 9280194083283840356921 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 18560388166567680713843) ^ 111140048901602878526 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 18560388166567680713843) ^ 3340001469600086506 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 18560388166567680713843) ^ 185603868673406 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 18560388166567680713843) ^ 185603812992266 ≠ 1
      reduce_mod_char; decide

theorem prime_3329 : Nat.Prime 3329 := by
  apply lucas_primality 3329 (3 : ZMod 3329)
  · change (3 : ZMod 3329) ^ 3328 = 1
    reduce_mod_char
  · intro q hq hd
    have hfac : 3329 - 1 = (2 * 2 * 2 * 2 * 2 * 2 * 2 * 2 * 13 : ℕ) := by norm_num
    rw [hfac] at hd
    simp only [hq.dvd_mul, Nat.dvd_prime prime_2, Nat.dvd_prime prime_13, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (3 : ZMod 3329) ^ 1664 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 3329) ^ 1664 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 3329) ^ 1664 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 3329) ^ 1664 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 3329) ^ 1664 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 3329) ^ 1664 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 3329) ^ 1664 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 3329) ^ 1664 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 3329) ^ 256 ≠ 1
      reduce_mod_char; decide

theorem prime_26633 : Nat.Prime 26633 := by
  apply lucas_primality 26633 (3 : ZMod 26633)
  · change (3 : ZMod 26633) ^ 26632 = 1
    reduce_mod_char
  · intro q hq hd
    have hfac : 26633 - 1 = (2 * 2 * 2 * 3329 : ℕ) := by norm_num
    rw [hfac] at hd
    simp only [hq.dvd_mul, Nat.dvd_prime prime_2, Nat.dvd_prime prime_3329, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · change (3 : ZMod 26633) ^ 13316 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 26633) ^ 13316 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 26633) ^ 13316 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 26633) ^ 8 ≠ 1
      reduce_mod_char; decide

theorem prime_159799 : Nat.Prime 159799 := by
  apply lucas_primality 159799 (3 : ZMod 159799)
  · change (3 : ZMod 159799) ^ 159798 = 1
    reduce_mod_char
  · intro q hq hd
    have hfac : 159799 - 1 = (2 * 3 * 26633 : ℕ) := by norm_num
    rw [hfac] at hd
    simp only [hq.dvd_mul, Nat.dvd_prime prime_2, Nat.dvd_prime prime_3, Nat.dvd_prime prime_26633, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl
    · change (3 : ZMod 159799) ^ 79899 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 159799) ^ 53266 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 159799) ^ 6 ≠ 1
      reduce_mod_char; decide

theorem prime_19175888437387696655293 : Nat.Prime 19175888437387696655293 := by
  apply lucas_primality 19175888437387696655293 (2 : ZMod 19175888437387696655293)
  · change (2 : ZMod 19175888437387696655293) ^ 19175888437387696655292 = 1
    reduce_mod_char
  · intro q hq hd
    have hfac : 19175888437387696655293 - 1 = (2 * 2 * 3 * 159799 * 100000007 * 100000037 : ℕ) := by norm_num
    rw [hfac] at hd
    simp only [hq.dvd_mul, Nat.dvd_prime prime_2, Nat.dvd_prime prime_3, Nat.dvd_prime prime_159799, Nat.dvd_prime prime_100000007, Nat.dvd_prime prime_100000037, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    · change (2 : ZMod 19175888437387696655293) ^ 9587944218693848327646 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 19175888437387696655293) ^ 9587944218693848327646 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 19175888437387696655293) ^ 6391962812462565551764 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 19175888437387696655293) ^ 120000052800003108 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 19175888437387696655293) ^ 191758870950756 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 19175888437387696655293) ^ 191758813423116 ≠ 1
      reduce_mod_char; decide

theorem prime_251 : Nat.Prime 251 := by norm_num

theorem prime_19552908603276506420111 : Nat.Prime 19552908603276506420111 := by
  apply lucas_primality 19552908603276506420111 (7 : ZMod 19552908603276506420111)
  · change (7 : ZMod 19552908603276506420111) ^ 19552908603276506420110 = 1
    reduce_mod_char
  · intro q hq hd
    have hfac : 19552908603276506420111 - 1 = (2 * 5 * 19 * 41 * 251 * 100000007 * 100000037 : ℕ) := by norm_num
    rw [hfac] at hd
    simp only [hq.dvd_mul, Nat.dvd_prime prime_2, Nat.dvd_prime prime_5, Nat.dvd_prime prime_19, Nat.dvd_prime prime_41, Nat.dvd_prime prime_251, Nat.dvd_prime prime_100000007, Nat.dvd_prime prime_100000037, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (7 : ZMod 19552908603276506420111) ^ 9776454301638253210055 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 19552908603276506420111) ^ 3910581720655301284022 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 19552908603276506420111) ^ 1029100452804026653690 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 19552908603276506420111) ^ 476900209836012351710 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 19552908603276506420111) ^ 77900034276002017610 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 19552908603276506420111) ^ 195529072345730 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 19552908603276506420111) ^ 195529013687030 ≠ 1
      reduce_mod_char; decide

end Subcubic
