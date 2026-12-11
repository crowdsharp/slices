import Mathlib.Data.Nat.Squarefree
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Basic.Real.Basic
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.NormNum.Prime

namespace SharpBounds

/-- Granville abc-Frontier Sextic Squarefree Count #{1 ≤ n ≤ 200 : Squarefree(n⁶ + n + 1)} ≥ C (Exact 170) (`|{1 <= n <= 200 : Squarefree(n^6 + n + 1)}| >= C  (160 -> sharp 170)`). -/
def target_pred (C : ℝ) : Prop :=
  C ≤ ((((Finset.Icc 1 200).filter (fun n => Squarefree (n ^ 6 + n + 1))).card : ℕ) : ℝ)

end SharpBounds

namespace SharpBounds

private theorem powViaMod (a e p r : ℕ) (h : Nat.powMod a e p = r) :
    (a : ZMod p)^e = r := by
  rw [← h, Nat.powMod_def, ZMod.natCast_mod, Nat.cast_pow]
private theorem primeValue3 : Nat.Prime 3 := by norm_num

private theorem primeValue7 : Nat.Prime 7 := by norm_num

private theorem primeValue11 : Nat.Prime 11 := by norm_num

private theorem primeValue17 : Nat.Prime 17 := by norm_num

private theorem primeValue29 : Nat.Prime 29 := by norm_num

private theorem primeValue31 : Nat.Prime 31 := by norm_num

private theorem primeValue41 : Nat.Prime 41 := by norm_num

private theorem primeValue53 : Nat.Prime 53 := by norm_num

private theorem primeValue59 : Nat.Prime 59 := by norm_num

private theorem primeValue67 : Nat.Prime 67 := by norm_num

private theorem primeValue71 : Nat.Prime 71 := by norm_num

private theorem primeValue79 : Nat.Prime 79 := by norm_num

private theorem primeValue83 : Nat.Prime 83 := by norm_num

private theorem primeValue97 : Nat.Prime 97 := by norm_num

private theorem primeValue101 : Nat.Prime 101 := by norm_num

private theorem primeValue103 : Nat.Prime 103 := by norm_num

private theorem primeValue113 : Nat.Prime 113 := by norm_num

private theorem primeValue127 : Nat.Prime 127 := by norm_num

private theorem primeValue137 : Nat.Prime 137 := by norm_num

private theorem primeValue139 : Nat.Prime 139 := by norm_num

private theorem primeValue149 : Nat.Prime 149 := by norm_num

private theorem primeValue157 : Nat.Prime 157 := by norm_num

private theorem primeValue163 : Nat.Prime 163 := by norm_num

private theorem primeValue167 : Nat.Prime 167 := by norm_num

private theorem primeValue179 : Nat.Prime 179 := by norm_num

private theorem primeValue191 : Nat.Prime 191 := by norm_num

private theorem primeValue193 : Nat.Prime 193 := by norm_num

private theorem primeValue197 : Nat.Prime 197 := by norm_num

private theorem primeValue199 : Nat.Prime 199 := by norm_num

private theorem primeValue233 : Nat.Prime 233 := by norm_num

private theorem primeValue239 : Nat.Prime 239 := by norm_num

private theorem primeValue257 : Nat.Prime 257 := by norm_num

private theorem primeValue269 : Nat.Prime 269 := by norm_num

private theorem primeValue293 : Nat.Prime 293 := by norm_num

private theorem primeValue311 : Nat.Prime 311 := by norm_num

private theorem primeValue373 : Nat.Prime 373 := by norm_num

private theorem primeValue409 : Nat.Prime 409 := by norm_num

private theorem primeValue421 : Nat.Prime 421 := by norm_num

private theorem primeValue431 : Nat.Prime 431 := by norm_num

private theorem primeValue463 : Nat.Prime 463 := by norm_num

private theorem primeValue487 : Nat.Prime 487 := by norm_num

private theorem primeValue491 : Nat.Prime 491 := by norm_num

private theorem primeValue521 : Nat.Prime 521 := by norm_num

private theorem primeValue541 : Nat.Prime 541 := by norm_num

private theorem primeValue571 : Nat.Prime 571 := by norm_num

private theorem primeValue601 : Nat.Prime 601 := by norm_num

private theorem primeValue653 : Nat.Prime 653 := by norm_num

private theorem primeValue659 : Nat.Prime 659 := by norm_num

private theorem primeValue733 : Nat.Prime 733 := by norm_num

private theorem primeValue757 : Nat.Prime 757 := by norm_num

private theorem primeValue761 : Nat.Prime 761 := by norm_num

private theorem primeValue773 : Nat.Prime 773 := by norm_num

private theorem primeValue829 : Nat.Prime 829 := by norm_num

private theorem primeValue883 : Nat.Prime 883 := by norm_num

private theorem primeValue953 : Nat.Prime 953 := by norm_num

private theorem primeValue997 : Nat.Prime 997 := by norm_num

private theorem primeValue1063 : Nat.Prime 1063 := by norm_num

private theorem primeValue1069 : Nat.Prime 1069 := by norm_num

private theorem primeValue1117 : Nat.Prime 1117 := by norm_num

private theorem primeValue1223 : Nat.Prime 1223 := by norm_num

private theorem primeValue1259 : Nat.Prime 1259 := by norm_num

private theorem primeValue1297 : Nat.Prime 1297 := by norm_num

private theorem primeValue1361 : Nat.Prime 1361 := by norm_num

private theorem primeValue1367 : Nat.Prime 1367 := by norm_num

private theorem primeValue1373 : Nat.Prime 1373 := by norm_num

private theorem primeValue1409 : Nat.Prime 1409 := by norm_num

private theorem primeValue1423 : Nat.Prime 1423 := by norm_num

private theorem primeValue1459 : Nat.Prime 1459 := by norm_num

private theorem primeValue1493 : Nat.Prime 1493 := by norm_num

private theorem primeValue1543 : Nat.Prime 1543 := by norm_num

private theorem primeValue1567 : Nat.Prime 1567 := by norm_num

private theorem primeValue1747 : Nat.Prime 1747 := by norm_num

private theorem primeValue1787 : Nat.Prime 1787 := by norm_num

private theorem primeValue1877 : Nat.Prime 1877 := by norm_num

private theorem primeValue1889 : Nat.Prime 1889 := by norm_num

private theorem primeValue1907 : Nat.Prime 1907 := by norm_num

private theorem primeValue2129 : Nat.Prime 2129 := by norm_num

private theorem primeValue2137 : Nat.Prime 2137 := by norm_num

private theorem primeValue2251 : Nat.Prime 2251 := by norm_num

private theorem primeValue2311 : Nat.Prime 2311 := by norm_num

private theorem primeValue2411 : Nat.Prime 2411 := by norm_num

private theorem primeValue2617 : Nat.Prime 2617 := by norm_num

private theorem primeValue2693 : Nat.Prime 2693 := by norm_num

private theorem primeValue2803 : Nat.Prime 2803 := by norm_num

private theorem primeValue2939 : Nat.Prime 2939 := by norm_num

private theorem primeValue2969 : Nat.Prime 2969 := by norm_num

private theorem primeValue3389 : Nat.Prime 3389 := by norm_num

private theorem primeValue3461 : Nat.Prime 3461 := by norm_num

private theorem primeValue3463 : Nat.Prime 3463 := by norm_num

private theorem primeValue3529 : Nat.Prime 3529 := by norm_num

private theorem primeValue3767 : Nat.Prime 3767 := by norm_num

private theorem primeValue3779 : Nat.Prime 3779 := by norm_num

private theorem primeValue3881 : Nat.Prime 3881 := by norm_num

private theorem primeValue4001 : Nat.Prime 4001 := by norm_num

private theorem primeValue4019 : Nat.Prime 4019 := by norm_num

private theorem primeValue4127 : Nat.Prime 4127 := by norm_num

private theorem primeValue4507 : Nat.Prime 4507 := by norm_num

private theorem primeValue4523 : Nat.Prime 4523 := by norm_num

private theorem primeValue4801 : Nat.Prime 4801 := by norm_num

private theorem primeValue5101 : Nat.Prime 5101 := by norm_num

private theorem primeValue5573 : Nat.Prime 5573 := by norm_num

private theorem primeValue5693 : Nat.Prime 5693 := by norm_num

private theorem primeValue6007 : Nat.Prime 6007 := by norm_num

private theorem primeValue6841 : Nat.Prime 6841 := by norm_num

private theorem primeValue6869 : Nat.Prime 6869 := by norm_num

private theorem primeValue6977 : Nat.Prime 6977 := by norm_num

private theorem primeValue7079 : Nat.Prime 7079 := by norm_num

private theorem primeValue7219 : Nat.Prime 7219 := by norm_num

private theorem primeValue7283 : Nat.Prime 7283 := by norm_num

private theorem primeValue7681 : Nat.Prime 7681 := by norm_num

private theorem primeValue7841 : Nat.Prime 7841 := by norm_num

private theorem primeValue9029 : Nat.Prime 9029 := by norm_num

private theorem primeValue9173 : Nat.Prime 9173 := by norm_num

private theorem primeValue9187 : Nat.Prime 9187 := by norm_num

private theorem primeValue9293 : Nat.Prime 9293 := by norm_num

private theorem primeValue9467 : Nat.Prime 9467 := by norm_num

private theorem primeValue9767 : Nat.Prime 9767 := by norm_num

private theorem primeValue2 : Nat.Prime 2 := by norm_num

private theorem primeValue5 : Nat.Prime 5 := by norm_num

private theorem primeValue10781 : Nat.Prime 10781 := by
  apply lucas_primality 10781 (10:ZMod 10781)
  · exact powViaMod 10 (10781-1) 10781 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 10781-1=(2^2 * 5 * 7^2 * 11:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with (((h | h) | h) | h)
    · have hq : r ∣ 2 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 10 ((10781-1)/2) 10781 10780 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (10780:ZMod 10781)≠1) (hx.symm.trans h)
    · have hq : r ∣ 5 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue5).mp hq
      have hx := powViaMod 10 ((10781-1)/5) 10781 6875 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (6875:ZMod 10781)≠1) (hx.symm.trans h)
    · have hq : r ∣ 7 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue7).mp hq
      have hx := powViaMod 10 ((10781-1)/7) 10781 10252 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (10252:ZMod 10781)≠1) (hx.symm.trans h)
    · have hq : r ∣ 11 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue11).mp hq
      have hx := powViaMod 10 ((10781-1)/11) 10781 1350 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (1350:ZMod 10781)≠1) (hx.symm.trans h)

private theorem primeValue13 : Nat.Prime 13 := by norm_num

private theorem primeValue11701 : Nat.Prime 11701 := by
  apply lucas_primality 11701 (6:ZMod 11701)
  · exact powViaMod 6 (11701-1) 11701 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 11701-1=(2^2 * 3^2 * 5^2 * 13:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with (((h | h) | h) | h)
    · have hq : r ∣ 2 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 6 ((11701-1)/2) 11701 11700 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (11700:ZMod 11701)≠1) (hx.symm.trans h)
    · have hq : r ∣ 3 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue3).mp hq
      have hx := powViaMod 6 ((11701-1)/3) 11701 4057 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (4057:ZMod 11701)≠1) (hx.symm.trans h)
    · have hq : r ∣ 5 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue5).mp hq
      have hx := powViaMod 6 ((11701-1)/5) 11701 2063 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (2063:ZMod 11701)≠1) (hx.symm.trans h)
    · have hq : r ∣ 13 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue13).mp hq
      have hx := powViaMod 6 ((11701-1)/13) 11701 2440 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (2440:ZMod 11701)≠1) (hx.symm.trans h)

private theorem primeValue467 : Nat.Prime 467 := by norm_num

private theorem primeValue12143 : Nat.Prime 12143 := by
  apply lucas_primality 12143 (10:ZMod 12143)
  · exact powViaMod 10 (12143-1) 12143 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 12143-1=(2 * 13 * 467:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with ((h | h) | h)
    · have hq : r ∣ 2 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 10 ((12143-1)/2) 12143 12142 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (12142:ZMod 12143)≠1) (hx.symm.trans h)
    · have hq : r ∣ 13 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue13).mp hq
      have hx := powViaMod 10 ((12143-1)/13) 12143 7518 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (7518:ZMod 12143)≠1) (hx.symm.trans h)
    · have hq : r ∣ 467 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue467).mp hq
      have hx := powViaMod 10 ((12143-1)/467) 12143 9882 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (9882:ZMod 12143)≠1) (hx.symm.trans h)

private theorem primeValue14221 : Nat.Prime 14221 := by
  apply lucas_primality 14221 (2:ZMod 14221)
  · exact powViaMod 2 (14221-1) 14221 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 14221-1=(2^2 * 3^2 * 5 * 79:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with (((h | h) | h) | h)
    · have hq : r ∣ 2 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 2 ((14221-1)/2) 14221 14220 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (14220:ZMod 14221)≠1) (hx.symm.trans h)
    · have hq : r ∣ 3 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue3).mp hq
      have hx := powViaMod 2 ((14221-1)/3) 14221 9375 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (9375:ZMod 14221)≠1) (hx.symm.trans h)
    · have hq : r ∣ 5 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue5).mp hq
      have hx := powViaMod 2 ((14221-1)/5) 14221 1230 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (1230:ZMod 14221)≠1) (hx.symm.trans h)
    · have hq : r ∣ 79 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue79).mp hq
      have hx := powViaMod 2 ((14221-1)/79) 14221 4928 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (4928:ZMod 14221)≠1) (hx.symm.trans h)

private theorem primeValue7151 : Nat.Prime 7151 := by norm_num

private theorem primeValue14303 : Nat.Prime 14303 := by
  apply lucas_primality 14303 (5:ZMod 14303)
  · exact powViaMod 5 (14303-1) 14303 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 14303-1=(2 * 7151:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with (h | h)
    · have hq : r ∣ 2 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 5 ((14303-1)/2) 14303 14302 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (14302:ZMod 14303)≠1) (hx.symm.trans h)
    · have hq : r ∣ 7151 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue7151).mp hq
      have hx := powViaMod 5 ((14303-1)/7151) 14303 25 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (25:ZMod 14303)≠1) (hx.symm.trans h)

private theorem primeValue1097 : Nat.Prime 1097 := by norm_num

private theorem primeValue15359 : Nat.Prime 15359 := by
  apply lucas_primality 15359 (11:ZMod 15359)
  · exact powViaMod 11 (15359-1) 15359 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 15359-1=(2 * 7 * 1097:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with ((h | h) | h)
    · have hq : r ∣ 2 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 11 ((15359-1)/2) 15359 15358 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (15358:ZMod 15359)≠1) (hx.symm.trans h)
    · have hq : r ∣ 7 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue7).mp hq
      have hx := powViaMod 11 ((15359-1)/7) 15359 13034 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (13034:ZMod 15359)≠1) (hx.symm.trans h)
    · have hq : r ∣ 1097 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue1097).mp hq
      have hx := powViaMod 11 ((15359-1)/1097) 15359 10032 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (10032:ZMod 15359)≠1) (hx.symm.trans h)

private theorem primeValue241 : Nat.Prime 241 := by norm_num

private theorem primeValue15907 : Nat.Prime 15907 := by
  apply lucas_primality 15907 (2:ZMod 15907)
  · exact powViaMod 2 (15907-1) 15907 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 15907-1=(2 * 3 * 11 * 241:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with (((h | h) | h) | h)
    · have hq : r ∣ 2 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 2 ((15907-1)/2) 15907 15906 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (15906:ZMod 15907)≠1) (hx.symm.trans h)
    · have hq : r ∣ 3 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue3).mp hq
      have hx := powViaMod 2 ((15907-1)/3) 15907 12210 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (12210:ZMod 15907)≠1) (hx.symm.trans h)
    · have hq : r ∣ 11 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue11).mp hq
      have hx := powViaMod 2 ((15907-1)/11) 15907 8923 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (8923:ZMod 15907)≠1) (hx.symm.trans h)
    · have hq : r ∣ 241 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue241).mp hq
      have hx := powViaMod 2 ((15907-1)/241) 15907 9664 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (9664:ZMod 15907)≠1) (hx.symm.trans h)

private theorem primeValue43 : Nat.Prime 43 := by norm_num

private theorem primeValue17029 : Nat.Prime 17029 := by
  apply lucas_primality 17029 (10:ZMod 17029)
  · exact powViaMod 10 (17029-1) 17029 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 17029-1=(2^2 * 3^2 * 11 * 43:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with (((h | h) | h) | h)
    · have hq : r ∣ 2 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 10 ((17029-1)/2) 17029 17028 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (17028:ZMod 17029)≠1) (hx.symm.trans h)
    · have hq : r ∣ 3 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue3).mp hq
      have hx := powViaMod 10 ((17029-1)/3) 17029 5519 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (5519:ZMod 17029)≠1) (hx.symm.trans h)
    · have hq : r ∣ 11 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue11).mp hq
      have hx := powViaMod 10 ((17029-1)/11) 17029 9525 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (9525:ZMod 17029)≠1) (hx.symm.trans h)
    · have hq : r ∣ 43 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue43).mp hq
      have hx := powViaMod 10 ((17029-1)/43) 17029 4742 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (4742:ZMod 17029)≠1) (hx.symm.trans h)

private theorem primeValue17477 : Nat.Prime 17477 := by
  apply lucas_primality 17477 (2:ZMod 17477)
  · exact powViaMod 2 (17477-1) 17477 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 17477-1=(2^2 * 17 * 257:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with ((h | h) | h)
    · have hq : r ∣ 2 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 2 ((17477-1)/2) 17477 17476 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (17476:ZMod 17477)≠1) (hx.symm.trans h)
    · have hq : r ∣ 17 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue17).mp hq
      have hx := powViaMod 2 ((17477-1)/17) 17477 1274 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (1274:ZMod 17477)≠1) (hx.symm.trans h)
    · have hq : r ∣ 257 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue257).mp hq
      have hx := powViaMod 2 ((17477-1)/257) 17477 4192 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (4192:ZMod 17477)≠1) (hx.symm.trans h)

private theorem primeValue73 : Nat.Prime 73 := by norm_num

private theorem primeValue19273 : Nat.Prime 19273 := by
  apply lucas_primality 19273 (5:ZMod 19273)
  · exact powViaMod 5 (19273-1) 19273 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 19273-1=(2^3 * 3 * 11 * 73:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with (((h | h) | h) | h)
    · have hq : r ∣ 2 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 5 ((19273-1)/2) 19273 19272 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (19272:ZMod 19273)≠1) (hx.symm.trans h)
    · have hq : r ∣ 3 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue3).mp hq
      have hx := powViaMod 5 ((19273-1)/3) 19273 17533 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (17533:ZMod 19273)≠1) (hx.symm.trans h)
    · have hq : r ∣ 11 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue11).mp hq
      have hx := powViaMod 5 ((19273-1)/11) 19273 19115 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (19115:ZMod 19273)≠1) (hx.symm.trans h)
    · have hq : r ∣ 73 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue73).mp hq
      have hx := powViaMod 5 ((19273-1)/73) 19273 5974 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (5974:ZMod 19273)≠1) (hx.symm.trans h)

private theorem primeValue227 : Nat.Prime 227 := by norm_num

private theorem primeValue20431 : Nat.Prime 20431 := by
  apply lucas_primality 20431 (3:ZMod 20431)
  · exact powViaMod 3 (20431-1) 20431 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 20431-1=(2 * 3^2 * 5 * 227:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with (((h | h) | h) | h)
    · have hq : r ∣ 2 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 3 ((20431-1)/2) 20431 20430 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (20430:ZMod 20431)≠1) (hx.symm.trans h)
    · have hq : r ∣ 3 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue3).mp hq
      have hx := powViaMod 3 ((20431-1)/3) 20431 11639 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (11639:ZMod 20431)≠1) (hx.symm.trans h)
    · have hq : r ∣ 5 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue5).mp hq
      have hx := powViaMod 3 ((20431-1)/5) 20431 3697 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (3697:ZMod 20431)≠1) (hx.symm.trans h)
    · have hq : r ∣ 227 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue227).mp hq
      have hx := powViaMod 3 ((20431-1)/227) 20431 13097 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (13097:ZMod 20431)≠1) (hx.symm.trans h)

private theorem primeValue607 : Nat.Prime 607 := by norm_num

private theorem primeValue20639 : Nat.Prime 20639 := by
  apply lucas_primality 20639 (11:ZMod 20639)
  · exact powViaMod 11 (20639-1) 20639 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 20639-1=(2 * 17 * 607:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with ((h | h) | h)
    · have hq : r ∣ 2 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 11 ((20639-1)/2) 20639 20638 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (20638:ZMod 20639)≠1) (hx.symm.trans h)
    · have hq : r ∣ 17 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue17).mp hq
      have hx := powViaMod 11 ((20639-1)/17) 20639 6560 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (6560:ZMod 20639)≠1) (hx.symm.trans h)
    · have hq : r ∣ 607 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue607).mp hq
      have hx := powViaMod 11 ((20639-1)/607) 20639 14674 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (14674:ZMod 20639)≠1) (hx.symm.trans h)

private theorem primeValue211 : Nat.Prime 211 := by norm_num

private theorem primeValue21101 : Nat.Prime 21101 := by
  apply lucas_primality 21101 (2:ZMod 21101)
  · exact powViaMod 2 (21101-1) 21101 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 21101-1=(2^2 * 5^2 * 211:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with ((h | h) | h)
    · have hq : r ∣ 2 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 2 ((21101-1)/2) 21101 21100 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (21100:ZMod 21101)≠1) (hx.symm.trans h)
    · have hq : r ∣ 5 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue5).mp hq
      have hx := powViaMod 2 ((21101-1)/5) 21101 4980 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (4980:ZMod 21101)≠1) (hx.symm.trans h)
    · have hq : r ∣ 211 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue211).mp hq
      have hx := powViaMod 2 ((21101-1)/211) 21101 4004 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (4004:ZMod 21101)≠1) (hx.symm.trans h)

private theorem primeValue21577 : Nat.Prime 21577 := by
  apply lucas_primality 21577 (5:ZMod 21577)
  · exact powViaMod 5 (21577-1) 21577 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 21577-1=(2^3 * 3 * 29 * 31:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with (((h | h) | h) | h)
    · have hq : r ∣ 2 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 5 ((21577-1)/2) 21577 21576 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (21576:ZMod 21577)≠1) (hx.symm.trans h)
    · have hq : r ∣ 3 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue3).mp hq
      have hx := powViaMod 5 ((21577-1)/3) 21577 6894 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (6894:ZMod 21577)≠1) (hx.symm.trans h)
    · have hq : r ∣ 29 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue29).mp hq
      have hx := powViaMod 5 ((21577-1)/29) 21577 16651 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (16651:ZMod 21577)≠1) (hx.symm.trans h)
    · have hq : r ∣ 31 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue31).mp hq
      have hx := powViaMod 5 ((21577-1)/31) 21577 14250 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (14250:ZMod 21577)≠1) (hx.symm.trans h)

private theorem primeValue22721 : Nat.Prime 22721 := by
  apply lucas_primality 22721 (3:ZMod 22721)
  · exact powViaMod 3 (22721-1) 22721 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 22721-1=(2^6 * 5 * 71:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with ((h | h) | h)
    · have hq : r ∣ 2 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 3 ((22721-1)/2) 22721 22720 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (22720:ZMod 22721)≠1) (hx.symm.trans h)
    · have hq : r ∣ 5 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue5).mp hq
      have hx := powViaMod 3 ((22721-1)/5) 22721 10969 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (10969:ZMod 22721)≠1) (hx.symm.trans h)
    · have hq : r ∣ 71 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue71).mp hq
      have hx := powViaMod 3 ((22721-1)/71) 22721 1725 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (1725:ZMod 22721)≠1) (hx.symm.trans h)

private theorem primeValue23201 : Nat.Prime 23201 := by
  apply lucas_primality 23201 (3:ZMod 23201)
  · exact powViaMod 3 (23201-1) 23201 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 23201-1=(2^5 * 5^2 * 29:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with ((h | h) | h)
    · have hq : r ∣ 2 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 3 ((23201-1)/2) 23201 23200 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (23200:ZMod 23201)≠1) (hx.symm.trans h)
    · have hq : r ∣ 5 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue5).mp hq
      have hx := powViaMod 3 ((23201-1)/5) 23201 23159 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (23159:ZMod 23201)≠1) (hx.symm.trans h)
    · have hq : r ∣ 29 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue29).mp hq
      have hx := powViaMod 3 ((23201-1)/29) 23201 19199 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (19199:ZMod 23201)≠1) (hx.symm.trans h)

private theorem primeValue24181 : Nat.Prime 24181 := by
  apply lucas_primality 24181 (17:ZMod 24181)
  · exact powViaMod 17 (24181-1) 24181 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 24181-1=(2^2 * 3 * 5 * 13 * 31:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with ((((h | h) | h) | h) | h)
    · have hq : r ∣ 2 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 17 ((24181-1)/2) 24181 24180 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (24180:ZMod 24181)≠1) (hx.symm.trans h)
    · have hq : r ∣ 3 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue3).mp hq
      have hx := powViaMod 17 ((24181-1)/3) 24181 155 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (155:ZMod 24181)≠1) (hx.symm.trans h)
    · have hq : r ∣ 5 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue5).mp hq
      have hx := powViaMod 17 ((24181-1)/5) 24181 19696 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (19696:ZMod 24181)≠1) (hx.symm.trans h)
    · have hq : r ∣ 13 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue13).mp hq
      have hx := powViaMod 17 ((24181-1)/13) 24181 10960 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (10960:ZMod 24181)≠1) (hx.symm.trans h)
    · have hq : r ∣ 31 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue31).mp hq
      have hx := powViaMod 17 ((24181-1)/31) 24181 4287 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (4287:ZMod 24181)≠1) (hx.symm.trans h)

private theorem primeValue1171 : Nat.Prime 1171 := by norm_num

private theorem primeValue25763 : Nat.Prime 25763 := by
  apply lucas_primality 25763 (5:ZMod 25763)
  · exact powViaMod 5 (25763-1) 25763 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 25763-1=(2 * 11 * 1171:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with ((h | h) | h)
    · have hq : r ∣ 2 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 5 ((25763-1)/2) 25763 25762 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (25762:ZMod 25763)≠1) (hx.symm.trans h)
    · have hq : r ∣ 11 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue11).mp hq
      have hx := powViaMod 5 ((25763-1)/11) 25763 12511 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (12511:ZMod 25763)≠1) (hx.symm.trans h)
    · have hq : r ∣ 1171 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue1171).mp hq
      have hx := powViaMod 5 ((25763-1)/1171) 25763 15658 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (15658:ZMod 25763)≠1) (hx.symm.trans h)

private theorem primeValue25913 : Nat.Prime 25913 := by
  apply lucas_primality 25913 (3:ZMod 25913)
  · exact powViaMod 3 (25913-1) 25913 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 25913-1=(2^3 * 41 * 79:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with ((h | h) | h)
    · have hq : r ∣ 2 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 3 ((25913-1)/2) 25913 25912 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (25912:ZMod 25913)≠1) (hx.symm.trans h)
    · have hq : r ∣ 41 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue41).mp hq
      have hx := powViaMod 3 ((25913-1)/41) 25913 8204 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (8204:ZMod 25913)≠1) (hx.symm.trans h)
    · have hq : r ∣ 79 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue79).mp hq
      have hx := powViaMod 3 ((25913-1)/79) 25913 3518 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (3518:ZMod 25913)≠1) (hx.symm.trans h)

private theorem primeValue5431 : Nat.Prime 5431 := by norm_num

private theorem primeValue32587 : Nat.Prime 32587 := by
  apply lucas_primality 32587 (2:ZMod 32587)
  · exact powViaMod 2 (32587-1) 32587 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 32587-1=(2 * 3 * 5431:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with ((h | h) | h)
    · have hq : r ∣ 2 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 2 ((32587-1)/2) 32587 32586 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (32586:ZMod 32587)≠1) (hx.symm.trans h)
    · have hq : r ∣ 3 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue3).mp hq
      have hx := powViaMod 2 ((32587-1)/3) 32587 21664 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (21664:ZMod 32587)≠1) (hx.symm.trans h)
    · have hq : r ∣ 5431 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue5431).mp hq
      have hx := powViaMod 2 ((32587-1)/5431) 32587 64 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (64:ZMod 32587)≠1) (hx.symm.trans h)

private theorem primeValue1723 : Nat.Prime 1723 := by norm_num

private theorem primeValue37907 : Nat.Prime 37907 := by
  apply lucas_primality 37907 (2:ZMod 37907)
  · exact powViaMod 2 (37907-1) 37907 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 37907-1=(2 * 11 * 1723:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with ((h | h) | h)
    · have hq : r ∣ 2 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 2 ((37907-1)/2) 37907 37906 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (37906:ZMod 37907)≠1) (hx.symm.trans h)
    · have hq : r ∣ 11 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue11).mp hq
      have hx := powViaMod 2 ((37907-1)/11) 37907 10008 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (10008:ZMod 37907)≠1) (hx.symm.trans h)
    · have hq : r ∣ 1723 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue1723).mp hq
      have hx := powViaMod 2 ((37907-1)/1723) 37907 24534 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (24534:ZMod 37907)≠1) (hx.symm.trans h)

private theorem primeValue499 : Nat.Prime 499 := by norm_num

private theorem primeValue38923 : Nat.Prime 38923 := by
  apply lucas_primality 38923 (2:ZMod 38923)
  · exact powViaMod 2 (38923-1) 38923 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 38923-1=(2 * 3 * 13 * 499:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with (((h | h) | h) | h)
    · have hq : r ∣ 2 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 2 ((38923-1)/2) 38923 38922 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (38922:ZMod 38923)≠1) (hx.symm.trans h)
    · have hq : r ∣ 3 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue3).mp hq
      have hx := powViaMod 2 ((38923-1)/3) 38923 1489 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (1489:ZMod 38923)≠1) (hx.symm.trans h)
    · have hq : r ∣ 13 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue13).mp hq
      have hx := powViaMod 2 ((38923-1)/13) 38923 1395 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (1395:ZMod 38923)≠1) (hx.symm.trans h)
    · have hq : r ∣ 499 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue499).mp hq
      have hx := powViaMod 2 ((38923-1)/499) 38923 23001 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (23001:ZMod 38923)≠1) (hx.symm.trans h)

private theorem primeValue39313 : Nat.Prime 39313 := by
  apply lucas_primality 39313 (10:ZMod 39313)
  · exact powViaMod 10 (39313-1) 39313 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 39313-1=(2^4 * 3^3 * 7 * 13:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with (((h | h) | h) | h)
    · have hq : r ∣ 2 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 10 ((39313-1)/2) 39313 39312 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (39312:ZMod 39313)≠1) (hx.symm.trans h)
    · have hq : r ∣ 3 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue3).mp hq
      have hx := powViaMod 10 ((39313-1)/3) 39313 32117 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (32117:ZMod 39313)≠1) (hx.symm.trans h)
    · have hq : r ∣ 7 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue7).mp hq
      have hx := powViaMod 10 ((39313-1)/7) 39313 33981 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (33981:ZMod 39313)≠1) (hx.symm.trans h)
    · have hq : r ∣ 13 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue13).mp hq
      have hx := powViaMod 10 ((39313-1)/13) 39313 13511 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (13511:ZMod 39313)≠1) (hx.symm.trans h)

private theorem primeValue7541 : Nat.Prime 7541 := by norm_num

private theorem primeValue45247 : Nat.Prime 45247 := by
  apply lucas_primality 45247 (5:ZMod 45247)
  · exact powViaMod 5 (45247-1) 45247 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 45247-1=(2 * 3 * 7541:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with ((h | h) | h)
    · have hq : r ∣ 2 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 5 ((45247-1)/2) 45247 45246 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (45246:ZMod 45247)≠1) (hx.symm.trans h)
    · have hq : r ∣ 3 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue3).mp hq
      have hx := powViaMod 5 ((45247-1)/3) 45247 24699 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (24699:ZMod 45247)≠1) (hx.symm.trans h)
    · have hq : r ∣ 7541 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue7541).mp hq
      have hx := powViaMod 5 ((45247-1)/7541) 45247 15625 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (15625:ZMod 45247)≠1) (hx.symm.trans h)

private theorem primeValue22853 : Nat.Prime 22853 := by
  apply lucas_primality 22853 (2:ZMod 22853)
  · exact powViaMod 2 (22853-1) 22853 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 22853-1=(2^2 * 29 * 197:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with ((h | h) | h)
    · have hq : r ∣ 2 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 2 ((22853-1)/2) 22853 22852 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (22852:ZMod 22853)≠1) (hx.symm.trans h)
    · have hq : r ∣ 29 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue29).mp hq
      have hx := powViaMod 2 ((22853-1)/29) 22853 6568 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (6568:ZMod 22853)≠1) (hx.symm.trans h)
    · have hq : r ∣ 197 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue197).mp hq
      have hx := powViaMod 2 ((22853-1)/197) 22853 7523 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (7523:ZMod 22853)≠1) (hx.symm.trans h)

private theorem primeValue45707 : Nat.Prime 45707 := by
  apply lucas_primality 45707 (2:ZMod 45707)
  · exact powViaMod 2 (45707-1) 45707 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 45707-1=(2 * 22853:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with (h | h)
    · have hq : r ∣ 2 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 2 ((45707-1)/2) 45707 45706 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (45706:ZMod 45707)≠1) (hx.symm.trans h)
    · have hq : r ∣ 22853 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue22853).mp hq
      have hx := powViaMod 2 ((45707-1)/22853) 45707 4 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (4:ZMod 45707)≠1) (hx.symm.trans h)

private theorem primeValue46663 : Nat.Prime 46663 := by
  apply lucas_primality 46663 (5:ZMod 46663)
  · exact powViaMod 5 (46663-1) 46663 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 46663-1=(2 * 3 * 7 * 11 * 101:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with ((((h | h) | h) | h) | h)
    · have hq : r ∣ 2 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 5 ((46663-1)/2) 46663 46662 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (46662:ZMod 46663)≠1) (hx.symm.trans h)
    · have hq : r ∣ 3 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue3).mp hq
      have hx := powViaMod 5 ((46663-1)/3) 46663 6868 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (6868:ZMod 46663)≠1) (hx.symm.trans h)
    · have hq : r ∣ 7 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue7).mp hq
      have hx := powViaMod 5 ((46663-1)/7) 46663 21582 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (21582:ZMod 46663)≠1) (hx.symm.trans h)
    · have hq : r ∣ 11 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue11).mp hq
      have hx := powViaMod 5 ((46663-1)/11) 46663 44208 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (44208:ZMod 46663)≠1) (hx.symm.trans h)
    · have hq : r ∣ 101 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue101).mp hq
      have hx := powViaMod 5 ((46663-1)/101) 46663 13576 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (13576:ZMod 46663)≠1) (hx.symm.trans h)

private theorem primeValue47777 : Nat.Prime 47777 := by
  apply lucas_primality 47777 (3:ZMod 47777)
  · exact powViaMod 3 (47777-1) 47777 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 47777-1=(2^5 * 1493:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with (h | h)
    · have hq : r ∣ 2 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 3 ((47777-1)/2) 47777 47776 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (47776:ZMod 47777)≠1) (hx.symm.trans h)
    · have hq : r ∣ 1493 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue1493).mp hq
      have hx := powViaMod 3 ((47777-1)/1493) 47777 31182 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (31182:ZMod 47777)≠1) (hx.symm.trans h)

private theorem primeValue49811 : Nat.Prime 49811 := by
  apply lucas_primality 49811 (6:ZMod 49811)
  · exact powViaMod 6 (49811-1) 49811 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 49811-1=(2 * 5 * 17 * 293:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with (((h | h) | h) | h)
    · have hq : r ∣ 2 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 6 ((49811-1)/2) 49811 49810 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (49810:ZMod 49811)≠1) (hx.symm.trans h)
    · have hq : r ∣ 5 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue5).mp hq
      have hx := powViaMod 6 ((49811-1)/5) 49811 40823 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (40823:ZMod 49811)≠1) (hx.symm.trans h)
    · have hq : r ∣ 17 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue17).mp hq
      have hx := powViaMod 6 ((49811-1)/17) 49811 21692 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (21692:ZMod 49811)≠1) (hx.symm.trans h)
    · have hq : r ∣ 293 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue293).mp hq
      have hx := powViaMod 6 ((49811-1)/293) 49811 48510 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (48510:ZMod 49811)≠1) (hx.symm.trans h)

private theorem primeValue37 : Nat.Prime 37 := by norm_num

private theorem primeValue337 : Nat.Prime 337 := by norm_num

private theorem primeValue49877 : Nat.Prime 49877 := by
  apply lucas_primality 49877 (2:ZMod 49877)
  · exact powViaMod 2 (49877-1) 49877 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 49877-1=(2^2 * 37 * 337:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with ((h | h) | h)
    · have hq : r ∣ 2 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 2 ((49877-1)/2) 49877 49876 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (49876:ZMod 49877)≠1) (hx.symm.trans h)
    · have hq : r ∣ 37 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue37).mp hq
      have hx := powViaMod 2 ((49877-1)/37) 49877 34696 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (34696:ZMod 49877)≠1) (hx.symm.trans h)
    · have hq : r ∣ 337 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue337).mp hq
      have hx := powViaMod 2 ((49877-1)/337) 49877 7392 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (7392:ZMod 49877)≠1) (hx.symm.trans h)

private theorem primeValue2341 : Nat.Prime 2341 := by norm_num

private theorem primeValue51503 : Nat.Prime 51503 := by
  apply lucas_primality 51503 (5:ZMod 51503)
  · exact powViaMod 5 (51503-1) 51503 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 51503-1=(2 * 11 * 2341:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with ((h | h) | h)
    · have hq : r ∣ 2 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 5 ((51503-1)/2) 51503 51502 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (51502:ZMod 51503)≠1) (hx.symm.trans h)
    · have hq : r ∣ 11 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue11).mp hq
      have hx := powViaMod 5 ((51503-1)/11) 51503 4986 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (4986:ZMod 51503)≠1) (hx.symm.trans h)
    · have hq : r ∣ 2341 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2341).mp hq
      have hx := powViaMod 5 ((51503-1)/2341) 51503 834 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (834:ZMod 51503)≠1) (hx.symm.trans h)

private theorem primeValue4481 : Nat.Prime 4481 := by norm_num

private theorem primeValue53773 : Nat.Prime 53773 := by
  apply lucas_primality 53773 (2:ZMod 53773)
  · exact powViaMod 2 (53773-1) 53773 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 53773-1=(2^2 * 3 * 4481:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with ((h | h) | h)
    · have hq : r ∣ 2 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 2 ((53773-1)/2) 53773 53772 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (53772:ZMod 53773)≠1) (hx.symm.trans h)
    · have hq : r ∣ 3 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue3).mp hq
      have hx := powViaMod 2 ((53773-1)/3) 53773 24570 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (24570:ZMod 53773)≠1) (hx.symm.trans h)
    · have hq : r ∣ 4481 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue4481).mp hq
      have hx := powViaMod 2 ((53773-1)/4481) 53773 4096 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (4096:ZMod 53773)≠1) (hx.symm.trans h)

private theorem primeValue19 : Nat.Prime 19 := by norm_num

private theorem primeValue65437 : Nat.Prime 65437 := by
  apply lucas_primality 65437 (6:ZMod 65437)
  · exact powViaMod 6 (65437-1) 65437 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 65437-1=(2^2 * 3 * 7 * 19 * 41:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with ((((h | h) | h) | h) | h)
    · have hq : r ∣ 2 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 6 ((65437-1)/2) 65437 65436 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (65436:ZMod 65437)≠1) (hx.symm.trans h)
    · have hq : r ∣ 3 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue3).mp hq
      have hx := powViaMod 6 ((65437-1)/3) 65437 18924 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (18924:ZMod 65437)≠1) (hx.symm.trans h)
    · have hq : r ∣ 7 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue7).mp hq
      have hx := powViaMod 6 ((65437-1)/7) 65437 32187 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (32187:ZMod 65437)≠1) (hx.symm.trans h)
    · have hq : r ∣ 19 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue19).mp hq
      have hx := powViaMod 6 ((65437-1)/19) 65437 35058 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (35058:ZMod 65437)≠1) (hx.symm.trans h)
    · have hq : r ∣ 41 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue41).mp hq
      have hx := powViaMod 6 ((65437-1)/41) 65437 19785 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (19785:ZMod 65437)≠1) (hx.symm.trans h)

private theorem primeValue2953 : Nat.Prime 2953 := by norm_num

private theorem primeValue11813 : Nat.Prime 11813 := by
  apply lucas_primality 11813 (2:ZMod 11813)
  · exact powViaMod 2 (11813-1) 11813 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 11813-1=(2^2 * 2953:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with (h | h)
    · have hq : r ∣ 2 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 2 ((11813-1)/2) 11813 11812 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (11812:ZMod 11813)≠1) (hx.symm.trans h)
    · have hq : r ∣ 2953 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2953).mp hq
      have hx := powViaMod 2 ((11813-1)/2953) 11813 16 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (16:ZMod 11813)≠1) (hx.symm.trans h)

private theorem primeValue70879 : Nat.Prime 70879 := by
  apply lucas_primality 70879 (3:ZMod 70879)
  · exact powViaMod 3 (70879-1) 70879 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 70879-1=(2 * 3 * 11813:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with ((h | h) | h)
    · have hq : r ∣ 2 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 3 ((70879-1)/2) 70879 70878 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (70878:ZMod 70879)≠1) (hx.symm.trans h)
    · have hq : r ∣ 3 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue3).mp hq
      have hx := powViaMod 3 ((70879-1)/3) 70879 36444 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (36444:ZMod 70879)≠1) (hx.symm.trans h)
    · have hq : r ∣ 11813 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue11813).mp hq
      have hx := powViaMod 3 ((70879-1)/11813) 70879 729 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (729:ZMod 70879)≠1) (hx.symm.trans h)

private theorem primeValue72689 : Nat.Prime 72689 := by
  apply lucas_primality 72689 (3:ZMod 72689)
  · exact powViaMod 3 (72689-1) 72689 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 72689-1=(2^4 * 7 * 11 * 59:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with (((h | h) | h) | h)
    · have hq : r ∣ 2 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 3 ((72689-1)/2) 72689 72688 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (72688:ZMod 72689)≠1) (hx.symm.trans h)
    · have hq : r ∣ 7 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue7).mp hq
      have hx := powViaMod 3 ((72689-1)/7) 72689 40023 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (40023:ZMod 72689)≠1) (hx.symm.trans h)
    · have hq : r ∣ 11 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue11).mp hq
      have hx := powViaMod 3 ((72689-1)/11) 72689 66329 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (66329:ZMod 72689)≠1) (hx.symm.trans h)
    · have hq : r ∣ 59 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue59).mp hq
      have hx := powViaMod 3 ((72689-1)/59) 72689 46815 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (46815:ZMod 72689)≠1) (hx.symm.trans h)

private theorem primeValue3067 : Nat.Prime 3067 := by norm_num

private theorem primeValue73609 : Nat.Prime 73609 := by
  apply lucas_primality 73609 (19:ZMod 73609)
  · exact powViaMod 19 (73609-1) 73609 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 73609-1=(2^3 * 3 * 3067:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with ((h | h) | h)
    · have hq : r ∣ 2 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 19 ((73609-1)/2) 73609 73608 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (73608:ZMod 73609)≠1) (hx.symm.trans h)
    · have hq : r ∣ 3 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue3).mp hq
      have hx := powViaMod 19 ((73609-1)/3) 73609 41625 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (41625:ZMod 73609)≠1) (hx.symm.trans h)
    · have hq : r ∣ 3067 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue3067).mp hq
      have hx := powViaMod 19 ((73609-1)/3067) 73609 71073 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (71073:ZMod 73609)≠1) (hx.symm.trans h)

private theorem primeValue78653 : Nat.Prime 78653 := by
  apply lucas_primality 78653 (3:ZMod 78653)
  · exact powViaMod 3 (78653-1) 78653 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 78653-1=(2^2 * 7 * 53^2:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with ((h | h) | h)
    · have hq : r ∣ 2 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 3 ((78653-1)/2) 78653 78652 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (78652:ZMod 78653)≠1) (hx.symm.trans h)
    · have hq : r ∣ 7 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue7).mp hq
      have hx := powViaMod 3 ((78653-1)/7) 78653 53183 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (53183:ZMod 78653)≠1) (hx.symm.trans h)
    · have hq : r ∣ 53 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue53).mp hq
      have hx := powViaMod 3 ((78653-1)/53) 78653 58776 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (58776:ZMod 78653)≠1) (hx.symm.trans h)

private theorem primeValue83869 : Nat.Prime 83869 := by
  apply lucas_primality 83869 (6:ZMod 83869)
  · exact powViaMod 6 (83869-1) 83869 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 83869-1=(2^2 * 3 * 29 * 241:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with (((h | h) | h) | h)
    · have hq : r ∣ 2 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 6 ((83869-1)/2) 83869 83868 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (83868:ZMod 83869)≠1) (hx.symm.trans h)
    · have hq : r ∣ 3 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue3).mp hq
      have hx := powViaMod 6 ((83869-1)/3) 83869 61705 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (61705:ZMod 83869)≠1) (hx.symm.trans h)
    · have hq : r ∣ 29 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue29).mp hq
      have hx := powViaMod 6 ((83869-1)/29) 83869 32866 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (32866:ZMod 83869)≠1) (hx.symm.trans h)
    · have hq : r ∣ 241 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue241).mp hq
      have hx := powViaMod 6 ((83869-1)/241) 83869 49829 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (49829:ZMod 83869)≠1) (hx.symm.trans h)

private theorem primeValue2557 : Nat.Prime 2557 := by norm_num

private theorem primeValue86939 : Nat.Prime 86939 := by
  apply lucas_primality 86939 (2:ZMod 86939)
  · exact powViaMod 2 (86939-1) 86939 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 86939-1=(2 * 17 * 2557:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with ((h | h) | h)
    · have hq : r ∣ 2 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 2 ((86939-1)/2) 86939 86938 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (86938:ZMod 86939)≠1) (hx.symm.trans h)
    · have hq : r ∣ 17 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue17).mp hq
      have hx := powViaMod 2 ((86939-1)/17) 86939 19352 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (19352:ZMod 86939)≠1) (hx.symm.trans h)
    · have hq : r ∣ 2557 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2557).mp hq
      have hx := powViaMod 2 ((86939-1)/2557) 86939 27272 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (27272:ZMod 86939)≠1) (hx.symm.trans h)

private theorem primeValue4889 : Nat.Prime 4889 := by norm_num

private theorem primeValue88003 : Nat.Prime 88003 := by
  apply lucas_primality 88003 (2:ZMod 88003)
  · exact powViaMod 2 (88003-1) 88003 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 88003-1=(2 * 3^2 * 4889:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with ((h | h) | h)
    · have hq : r ∣ 2 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 2 ((88003-1)/2) 88003 88002 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (88002:ZMod 88003)≠1) (hx.symm.trans h)
    · have hq : r ∣ 3 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue3).mp hq
      have hx := powViaMod 2 ((88003-1)/3) 88003 16027 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (16027:ZMod 88003)≠1) (hx.symm.trans h)
    · have hq : r ∣ 4889 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue4889).mp hq
      have hx := powViaMod 2 ((88003-1)/4889) 88003 86138 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (86138:ZMod 88003)≠1) (hx.symm.trans h)

private theorem primeValue7883 : Nat.Prime 7883 := by norm_num

private theorem primeValue94597 : Nat.Prime 94597 := by
  apply lucas_primality 94597 (5:ZMod 94597)
  · exact powViaMod 5 (94597-1) 94597 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 94597-1=(2^2 * 3 * 7883:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with ((h | h) | h)
    · have hq : r ∣ 2 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 5 ((94597-1)/2) 94597 94596 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (94596:ZMod 94597)≠1) (hx.symm.trans h)
    · have hq : r ∣ 3 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue3).mp hq
      have hx := powViaMod 5 ((94597-1)/3) 94597 41164 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (41164:ZMod 94597)≠1) (hx.symm.trans h)
    · have hq : r ∣ 7883 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue7883).mp hq
      have hx := powViaMod 5 ((94597-1)/7883) 94597 80365 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (80365:ZMod 94597)≠1) (hx.symm.trans h)

private theorem primeValue2833 : Nat.Prime 2833 := by norm_num

private theorem primeValue96323 : Nat.Prime 96323 := by
  apply lucas_primality 96323 (2:ZMod 96323)
  · exact powViaMod 2 (96323-1) 96323 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 96323-1=(2 * 17 * 2833:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with ((h | h) | h)
    · have hq : r ∣ 2 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 2 ((96323-1)/2) 96323 96322 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (96322:ZMod 96323)≠1) (hx.symm.trans h)
    · have hq : r ∣ 17 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue17).mp hq
      have hx := powViaMod 2 ((96323-1)/17) 96323 48029 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (48029:ZMod 96323)≠1) (hx.symm.trans h)
    · have hq : r ∣ 2833 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2833).mp hq
      have hx := powViaMod 2 ((96323-1)/2833) 96323 84196 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (84196:ZMod 96323)≠1) (hx.symm.trans h)

private theorem primeValue5867 : Nat.Prime 5867 := by norm_num

private theorem primeValue105607 : Nat.Prime 105607 := by
  apply lucas_primality 105607 (3:ZMod 105607)
  · exact powViaMod 3 (105607-1) 105607 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 105607-1=(2 * 3^2 * 5867:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with ((h | h) | h)
    · have hq : r ∣ 2 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 3 ((105607-1)/2) 105607 105606 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (105606:ZMod 105607)≠1) (hx.symm.trans h)
    · have hq : r ∣ 3 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue3).mp hq
      have hx := powViaMod 3 ((105607-1)/3) 105607 93715 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (93715:ZMod 105607)≠1) (hx.symm.trans h)
    · have hq : r ∣ 5867 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue5867).mp hq
      have hx := powViaMod 3 ((105607-1)/5867) 105607 54013 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (54013:ZMod 105607)≠1) (hx.symm.trans h)

private theorem primeValue105649 : Nat.Prime 105649 := by
  apply lucas_primality 105649 (7:ZMod 105649)
  · exact powViaMod 7 (105649-1) 105649 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 105649-1=(2^4 * 3 * 31 * 71:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with (((h | h) | h) | h)
    · have hq : r ∣ 2 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 7 ((105649-1)/2) 105649 105648 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (105648:ZMod 105649)≠1) (hx.symm.trans h)
    · have hq : r ∣ 3 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue3).mp hq
      have hx := powViaMod 7 ((105649-1)/3) 105649 42557 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (42557:ZMod 105649)≠1) (hx.symm.trans h)
    · have hq : r ∣ 31 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue31).mp hq
      have hx := powViaMod 7 ((105649-1)/31) 105649 46189 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (46189:ZMod 105649)≠1) (hx.symm.trans h)
    · have hq : r ∣ 71 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue71).mp hq
      have hx := powViaMod 7 ((105649-1)/71) 105649 53490 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (53490:ZMod 105649)≠1) (hx.symm.trans h)

private theorem primeValue397 : Nat.Prime 397 := by norm_num

private theorem primeValue106397 : Nat.Prime 106397 := by
  apply lucas_primality 106397 (2:ZMod 106397)
  · exact powViaMod 2 (106397-1) 106397 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 106397-1=(2^2 * 67 * 397:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with ((h | h) | h)
    · have hq : r ∣ 2 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 2 ((106397-1)/2) 106397 106396 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (106396:ZMod 106397)≠1) (hx.symm.trans h)
    · have hq : r ∣ 67 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue67).mp hq
      have hx := powViaMod 2 ((106397-1)/67) 106397 59932 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (59932:ZMod 106397)≠1) (hx.symm.trans h)
    · have hq : r ∣ 397 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue397).mp hq
      have hx := powViaMod 2 ((106397-1)/397) 106397 73057 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (73057:ZMod 106397)≠1) (hx.symm.trans h)

private theorem primeValue223 : Nat.Prime 223 := by norm_num

private theorem primeValue108379 : Nat.Prime 108379 := by
  apply lucas_primality 108379 (2:ZMod 108379)
  · exact powViaMod 2 (108379-1) 108379 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 108379-1=(2 * 3^5 * 223:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with ((h | h) | h)
    · have hq : r ∣ 2 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 2 ((108379-1)/2) 108379 108378 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (108378:ZMod 108379)≠1) (hx.symm.trans h)
    · have hq : r ∣ 3 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue3).mp hq
      have hx := powViaMod 2 ((108379-1)/3) 108379 81066 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (81066:ZMod 108379)≠1) (hx.symm.trans h)
    · have hq : r ∣ 223 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue223).mp hq
      have hx := powViaMod 2 ((108379-1)/223) 108379 72022 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (72022:ZMod 108379)≠1) (hx.symm.trans h)

private theorem primeValue111623 : Nat.Prime 111623 := by
  apply lucas_primality 111623 (5:ZMod 111623)
  · exact powViaMod 5 (111623-1) 111623 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 111623-1=(2 * 7^2 * 17 * 67:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with (((h | h) | h) | h)
    · have hq : r ∣ 2 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 5 ((111623-1)/2) 111623 111622 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (111622:ZMod 111623)≠1) (hx.symm.trans h)
    · have hq : r ∣ 7 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue7).mp hq
      have hx := powViaMod 5 ((111623-1)/7) 111623 8162 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (8162:ZMod 111623)≠1) (hx.symm.trans h)
    · have hq : r ∣ 17 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue17).mp hq
      have hx := powViaMod 5 ((111623-1)/17) 111623 24075 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (24075:ZMod 111623)≠1) (hx.symm.trans h)
    · have hq : r ∣ 67 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue67).mp hq
      have hx := powViaMod 5 ((111623-1)/67) 111623 90060 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (90060:ZMod 111623)≠1) (hx.symm.trans h)

private theorem primeValue111973 : Nat.Prime 111973 := by
  apply lucas_primality 111973 (2:ZMod 111973)
  · exact powViaMod 2 (111973-1) 111973 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 111973-1=(2^2 * 3 * 7 * 31 * 43:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with ((((h | h) | h) | h) | h)
    · have hq : r ∣ 2 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 2 ((111973-1)/2) 111973 111972 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (111972:ZMod 111973)≠1) (hx.symm.trans h)
    · have hq : r ∣ 3 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue3).mp hq
      have hx := powViaMod 2 ((111973-1)/3) 111973 37726 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (37726:ZMod 111973)≠1) (hx.symm.trans h)
    · have hq : r ∣ 7 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue7).mp hq
      have hx := powViaMod 2 ((111973-1)/7) 111973 72837 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (72837:ZMod 111973)≠1) (hx.symm.trans h)
    · have hq : r ∣ 31 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue31).mp hq
      have hx := powViaMod 2 ((111973-1)/31) 111973 106798 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (106798:ZMod 111973)≠1) (hx.symm.trans h)
    · have hq : r ∣ 43 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue43).mp hq
      have hx := powViaMod 2 ((111973-1)/43) 111973 39936 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (39936:ZMod 111973)≠1) (hx.symm.trans h)

private theorem primeValue359 : Nat.Prime 359 := by norm_num

private theorem primeValue118471 : Nat.Prime 118471 := by
  apply lucas_primality 118471 (3:ZMod 118471)
  · exact powViaMod 3 (118471-1) 118471 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 118471-1=(2 * 3 * 5 * 11 * 359:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with ((((h | h) | h) | h) | h)
    · have hq : r ∣ 2 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 3 ((118471-1)/2) 118471 118470 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (118470:ZMod 118471)≠1) (hx.symm.trans h)
    · have hq : r ∣ 3 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue3).mp hq
      have hx := powViaMod 3 ((118471-1)/3) 118471 71512 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (71512:ZMod 118471)≠1) (hx.symm.trans h)
    · have hq : r ∣ 5 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue5).mp hq
      have hx := powViaMod 3 ((118471-1)/5) 118471 26874 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (26874:ZMod 118471)≠1) (hx.symm.trans h)
    · have hq : r ∣ 11 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue11).mp hq
      have hx := powViaMod 3 ((118471-1)/11) 118471 41904 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (41904:ZMod 118471)≠1) (hx.symm.trans h)
    · have hq : r ∣ 359 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue359).mp hq
      have hx := powViaMod 3 ((118471-1)/359) 118471 91912 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (91912:ZMod 118471)≠1) (hx.symm.trans h)

private theorem primeValue47 : Nat.Prime 47 := by norm_num

private theorem primeValue123517 : Nat.Prime 123517 := by
  apply lucas_primality 123517 (2:ZMod 123517)
  · exact powViaMod 2 (123517-1) 123517 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 123517-1=(2^2 * 3^2 * 47 * 73:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with (((h | h) | h) | h)
    · have hq : r ∣ 2 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 2 ((123517-1)/2) 123517 123516 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (123516:ZMod 123517)≠1) (hx.symm.trans h)
    · have hq : r ∣ 3 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue3).mp hq
      have hx := powViaMod 2 ((123517-1)/3) 123517 97731 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (97731:ZMod 123517)≠1) (hx.symm.trans h)
    · have hq : r ∣ 47 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue47).mp hq
      have hx := powViaMod 2 ((123517-1)/47) 123517 103812 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (103812:ZMod 123517)≠1) (hx.symm.trans h)
    · have hq : r ∣ 73 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue73).mp hq
      have hx := powViaMod 2 ((123517-1)/73) 123517 56036 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (56036:ZMod 123517)≠1) (hx.symm.trans h)

private theorem primeValue797 : Nat.Prime 797 := by norm_num

private theorem primeValue125927 : Nat.Prime 125927 := by
  apply lucas_primality 125927 (5:ZMod 125927)
  · exact powViaMod 5 (125927-1) 125927 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 125927-1=(2 * 79 * 797:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with ((h | h) | h)
    · have hq : r ∣ 2 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 5 ((125927-1)/2) 125927 125926 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (125926:ZMod 125927)≠1) (hx.symm.trans h)
    · have hq : r ∣ 79 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue79).mp hq
      have hx := powViaMod 5 ((125927-1)/79) 125927 122622 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (122622:ZMod 125927)≠1) (hx.symm.trans h)
    · have hq : r ∣ 797 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue797).mp hq
      have hx := powViaMod 5 ((125927-1)/797) 125927 118932 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (118932:ZMod 125927)≠1) (hx.symm.trans h)

private theorem primeValue331 : Nat.Prime 331 := by norm_num

private theorem primeValue126443 : Nat.Prime 126443 := by
  apply lucas_primality 126443 (2:ZMod 126443)
  · exact powViaMod 2 (126443-1) 126443 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 126443-1=(2 * 191 * 331:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with ((h | h) | h)
    · have hq : r ∣ 2 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 2 ((126443-1)/2) 126443 126442 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (126442:ZMod 126443)≠1) (hx.symm.trans h)
    · have hq : r ∣ 191 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue191).mp hq
      have hx := powViaMod 2 ((126443-1)/191) 126443 39312 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (39312:ZMod 126443)≠1) (hx.symm.trans h)
    · have hq : r ∣ 331 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue331).mp hq
      have hx := powViaMod 2 ((126443-1)/331) 126443 18464 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (18464:ZMod 126443)≠1) (hx.symm.trans h)

private theorem primeValue251 : Nat.Prime 251 := by norm_num

private theorem primeValue283 : Nat.Prime 283 := by norm_num

private theorem primeValue142067 : Nat.Prime 142067 := by
  apply lucas_primality 142067 (2:ZMod 142067)
  · exact powViaMod 2 (142067-1) 142067 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 142067-1=(2 * 251 * 283:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with ((h | h) | h)
    · have hq : r ∣ 2 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 2 ((142067-1)/2) 142067 142066 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (142066:ZMod 142067)≠1) (hx.symm.trans h)
    · have hq : r ∣ 251 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue251).mp hq
      have hx := powViaMod 2 ((142067-1)/251) 142067 32661 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (32661:ZMod 142067)≠1) (hx.symm.trans h)
    · have hq : r ∣ 283 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue283).mp hq
      have hx := powViaMod 2 ((142067-1)/283) 142067 36104 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (36104:ZMod 142067)≠1) (hx.symm.trans h)

private theorem primeValue379 : Nat.Prime 379 := by norm_num

private theorem primeValue168277 : Nat.Prime 168277 := by
  apply lucas_primality 168277 (2:ZMod 168277)
  · exact powViaMod 2 (168277-1) 168277 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 168277-1=(2^2 * 3 * 37 * 379:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with (((h | h) | h) | h)
    · have hq : r ∣ 2 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 2 ((168277-1)/2) 168277 168276 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (168276:ZMod 168277)≠1) (hx.symm.trans h)
    · have hq : r ∣ 3 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue3).mp hq
      have hx := powViaMod 2 ((168277-1)/3) 168277 19016 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (19016:ZMod 168277)≠1) (hx.symm.trans h)
    · have hq : r ∣ 37 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue37).mp hq
      have hx := powViaMod 2 ((168277-1)/37) 168277 21733 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (21733:ZMod 168277)≠1) (hx.symm.trans h)
    · have hq : r ∣ 379 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue379).mp hq
      have hx := powViaMod 2 ((168277-1)/379) 168277 109593 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (109593:ZMod 168277)≠1) (hx.symm.trans h)

private theorem primeValue170047 : Nat.Prime 170047 := by
  apply lucas_primality 170047 (5:ZMod 170047)
  · exact powViaMod 5 (170047-1) 170047 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 170047-1=(2 * 3^3 * 47 * 67:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with (((h | h) | h) | h)
    · have hq : r ∣ 2 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 5 ((170047-1)/2) 170047 170046 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (170046:ZMod 170047)≠1) (hx.symm.trans h)
    · have hq : r ∣ 3 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue3).mp hq
      have hx := powViaMod 5 ((170047-1)/3) 170047 148927 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (148927:ZMod 170047)≠1) (hx.symm.trans h)
    · have hq : r ∣ 47 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue47).mp hq
      have hx := powViaMod 5 ((170047-1)/47) 170047 152139 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (152139:ZMod 170047)≠1) (hx.symm.trans h)
    · have hq : r ∣ 67 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue67).mp hq
      have hx := powViaMod 5 ((170047-1)/67) 170047 25808 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (25808:ZMod 170047)≠1) (hx.symm.trans h)

private theorem primeValue23 : Nat.Prime 23 := by norm_num

private theorem primeValue182713 : Nat.Prime 182713 := by
  apply lucas_primality 182713 (13:ZMod 182713)
  · exact powViaMod 13 (182713-1) 182713 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 182713-1=(2^3 * 3 * 23 * 331:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with (((h | h) | h) | h)
    · have hq : r ∣ 2 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 13 ((182713-1)/2) 182713 182712 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (182712:ZMod 182713)≠1) (hx.symm.trans h)
    · have hq : r ∣ 3 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue3).mp hq
      have hx := powViaMod 13 ((182713-1)/3) 182713 176132 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (176132:ZMod 182713)≠1) (hx.symm.trans h)
    · have hq : r ∣ 23 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue23).mp hq
      have hx := powViaMod 13 ((182713-1)/23) 182713 92234 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (92234:ZMod 182713)≠1) (hx.symm.trans h)
    · have hq : r ∣ 331 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue331).mp hq
      have hx := powViaMod 13 ((182713-1)/331) 182713 109542 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (109542:ZMod 182713)≠1) (hx.symm.trans h)

private theorem primeValue224677 : Nat.Prime 224677 := by
  apply lucas_primality 224677 (2:ZMod 224677)
  · exact powViaMod 2 (224677-1) 224677 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 224677-1=(2^2 * 3^2 * 79^2:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with ((h | h) | h)
    · have hq : r ∣ 2 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 2 ((224677-1)/2) 224677 224676 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (224676:ZMod 224677)≠1) (hx.symm.trans h)
    · have hq : r ∣ 3 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue3).mp hq
      have hx := powViaMod 2 ((224677-1)/3) 224677 60410 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (60410:ZMod 224677)≠1) (hx.symm.trans h)
    · have hq : r ∣ 79 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue79).mp hq
      have hx := powViaMod 2 ((224677-1)/79) 224677 66280 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (66280:ZMod 224677)≠1) (hx.symm.trans h)

private theorem primeValue241919 : Nat.Prime 241919 := by
  apply lucas_primality 241919 (13:ZMod 241919)
  · exact powViaMod 13 (241919-1) 241919 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 241919-1=(2 * 29 * 43 * 97:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with (((h | h) | h) | h)
    · have hq : r ∣ 2 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 13 ((241919-1)/2) 241919 241918 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (241918:ZMod 241919)≠1) (hx.symm.trans h)
    · have hq : r ∣ 29 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue29).mp hq
      have hx := powViaMod 13 ((241919-1)/29) 241919 179940 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (179940:ZMod 241919)≠1) (hx.symm.trans h)
    · have hq : r ∣ 43 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue43).mp hq
      have hx := powViaMod 13 ((241919-1)/43) 241919 36249 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (36249:ZMod 241919)≠1) (hx.symm.trans h)
    · have hq : r ∣ 97 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue97).mp hq
      have hx := powViaMod 13 ((241919-1)/97) 241919 153882 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (153882:ZMod 241919)≠1) (hx.symm.trans h)

private theorem primeValue262153 : Nat.Prime 262153 := by
  apply lucas_primality 262153 (10:ZMod 262153)
  · exact powViaMod 10 (262153-1) 262153 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 262153-1=(2^3 * 3^2 * 11 * 331:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with (((h | h) | h) | h)
    · have hq : r ∣ 2 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 10 ((262153-1)/2) 262153 262152 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (262152:ZMod 262153)≠1) (hx.symm.trans h)
    · have hq : r ∣ 3 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue3).mp hq
      have hx := powViaMod 10 ((262153-1)/3) 262153 217087 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (217087:ZMod 262153)≠1) (hx.symm.trans h)
    · have hq : r ∣ 11 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue11).mp hq
      have hx := powViaMod 10 ((262153-1)/11) 262153 38128 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (38128:ZMod 262153)≠1) (hx.symm.trans h)
    · have hq : r ∣ 331 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue331).mp hq
      have hx := powViaMod 10 ((262153-1)/331) 262153 196973 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (196973:ZMod 262153)≠1) (hx.symm.trans h)

private theorem primeValue2591 : Nat.Prime 2591 := by norm_num

private theorem primeValue264283 : Nat.Prime 264283 := by
  apply lucas_primality 264283 (12:ZMod 264283)
  · exact powViaMod 12 (264283-1) 264283 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 264283-1=(2 * 3 * 17 * 2591:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with (((h | h) | h) | h)
    · have hq : r ∣ 2 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 12 ((264283-1)/2) 264283 264282 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (264282:ZMod 264283)≠1) (hx.symm.trans h)
    · have hq : r ∣ 3 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue3).mp hq
      have hx := powViaMod 12 ((264283-1)/3) 264283 139805 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (139805:ZMod 264283)≠1) (hx.symm.trans h)
    · have hq : r ∣ 17 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue17).mp hq
      have hx := powViaMod 12 ((264283-1)/17) 264283 18955 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (18955:ZMod 264283)≠1) (hx.symm.trans h)
    · have hq : r ∣ 2591 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2591).mp hq
      have hx := powViaMod 12 ((264283-1)/2591) 264283 90456 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (90456:ZMod 264283)≠1) (hx.symm.trans h)

private theorem primeValue317 : Nat.Prime 317 := by norm_num

private theorem primeValue285301 : Nat.Prime 285301 := by
  apply lucas_primality 285301 (17:ZMod 285301)
  · exact powViaMod 17 (285301-1) 285301 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 285301-1=(2^2 * 3^2 * 5^2 * 317:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with (((h | h) | h) | h)
    · have hq : r ∣ 2 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 17 ((285301-1)/2) 285301 285300 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (285300:ZMod 285301)≠1) (hx.symm.trans h)
    · have hq : r ∣ 3 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue3).mp hq
      have hx := powViaMod 17 ((285301-1)/3) 285301 195822 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (195822:ZMod 285301)≠1) (hx.symm.trans h)
    · have hq : r ∣ 5 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue5).mp hq
      have hx := powViaMod 17 ((285301-1)/5) 285301 71550 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (71550:ZMod 285301)≠1) (hx.symm.trans h)
    · have hq : r ∣ 317 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue317).mp hq
      have hx := powViaMod 17 ((285301-1)/317) 285301 150320 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (150320:ZMod 285301)≠1) (hx.symm.trans h)

private theorem primeValue4789 : Nat.Prime 4789 := by norm_num

private theorem primeValue287341 : Nat.Prime 287341 := by
  apply lucas_primality 287341 (2:ZMod 287341)
  · exact powViaMod 2 (287341-1) 287341 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 287341-1=(2^2 * 3 * 5 * 4789:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with (((h | h) | h) | h)
    · have hq : r ∣ 2 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 2 ((287341-1)/2) 287341 287340 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (287340:ZMod 287341)≠1) (hx.symm.trans h)
    · have hq : r ∣ 3 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue3).mp hq
      have hx := powViaMod 2 ((287341-1)/3) 287341 232751 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (232751:ZMod 287341)≠1) (hx.symm.trans h)
    · have hq : r ∣ 5 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue5).mp hq
      have hx := powViaMod 2 ((287341-1)/5) 287341 60698 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (60698:ZMod 287341)≠1) (hx.symm.trans h)
    · have hq : r ∣ 4789 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue4789).mp hq
      have hx := powViaMod 2 ((287341-1)/4789) 287341 233642 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (233642:ZMod 287341)≠1) (hx.symm.trans h)

private theorem primeValue61 : Nat.Prime 61 := by norm_num

private theorem primeValue294997 : Nat.Prime 294997 := by
  apply lucas_primality 294997 (2:ZMod 294997)
  · exact powViaMod 2 (294997-1) 294997 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 294997-1=(2^2 * 3 * 13 * 31 * 61:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with ((((h | h) | h) | h) | h)
    · have hq : r ∣ 2 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 2 ((294997-1)/2) 294997 294996 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (294996:ZMod 294997)≠1) (hx.symm.trans h)
    · have hq : r ∣ 3 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue3).mp hq
      have hx := powViaMod 2 ((294997-1)/3) 294997 195055 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (195055:ZMod 294997)≠1) (hx.symm.trans h)
    · have hq : r ∣ 13 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue13).mp hq
      have hx := powViaMod 2 ((294997-1)/13) 294997 64558 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (64558:ZMod 294997)≠1) (hx.symm.trans h)
    · have hq : r ∣ 31 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue31).mp hq
      have hx := powViaMod 2 ((294997-1)/31) 294997 225296 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (225296:ZMod 294997)≠1) (hx.symm.trans h)
    · have hq : r ∣ 61 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue61).mp hq
      have hx := powViaMod 2 ((294997-1)/61) 294997 257832 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (257832:ZMod 294997)≠1) (hx.symm.trans h)

private theorem primeValue333337 : Nat.Prime 333337 := by
  apply lucas_primality 333337 (5:ZMod 333337)
  · exact powViaMod 5 (333337-1) 333337 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 333337-1=(2^3 * 3 * 17 * 19 * 43:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with ((((h | h) | h) | h) | h)
    · have hq : r ∣ 2 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 5 ((333337-1)/2) 333337 333336 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (333336:ZMod 333337)≠1) (hx.symm.trans h)
    · have hq : r ∣ 3 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue3).mp hq
      have hx := powViaMod 5 ((333337-1)/3) 333337 68879 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (68879:ZMod 333337)≠1) (hx.symm.trans h)
    · have hq : r ∣ 17 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue17).mp hq
      have hx := powViaMod 5 ((333337-1)/17) 333337 148771 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (148771:ZMod 333337)≠1) (hx.symm.trans h)
    · have hq : r ∣ 19 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue19).mp hq
      have hx := powViaMod 5 ((333337-1)/19) 333337 91704 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (91704:ZMod 333337)≠1) (hx.symm.trans h)
    · have hq : r ∣ 43 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue43).mp hq
      have hx := powViaMod 5 ((333337-1)/43) 333337 93953 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (93953:ZMod 333337)≠1) (hx.symm.trans h)

private theorem primeValue263 : Nat.Prime 263 := by norm_num

private theorem primeValue347161 : Nat.Prime 347161 := by
  apply lucas_primality 347161 (7:ZMod 347161)
  · exact powViaMod 7 (347161-1) 347161 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 347161-1=(2^3 * 3 * 5 * 11 * 263:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with ((((h | h) | h) | h) | h)
    · have hq : r ∣ 2 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 7 ((347161-1)/2) 347161 347160 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (347160:ZMod 347161)≠1) (hx.symm.trans h)
    · have hq : r ∣ 3 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue3).mp hq
      have hx := powViaMod 7 ((347161-1)/3) 347161 82195 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (82195:ZMod 347161)≠1) (hx.symm.trans h)
    · have hq : r ∣ 5 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue5).mp hq
      have hx := powViaMod 7 ((347161-1)/5) 347161 44125 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (44125:ZMod 347161)≠1) (hx.symm.trans h)
    · have hq : r ∣ 11 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue11).mp hq
      have hx := powViaMod 7 ((347161-1)/11) 347161 279067 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (279067:ZMod 347161)≠1) (hx.symm.trans h)
    · have hq : r ∣ 263 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue263).mp hq
      have hx := powViaMod 7 ((347161-1)/263) 347161 134167 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (134167:ZMod 347161)≠1) (hx.symm.trans h)

private theorem primeValue9931 : Nat.Prime 9931 := by norm_num

private theorem primeValue357517 : Nat.Prime 357517 := by
  apply lucas_primality 357517 (2:ZMod 357517)
  · exact powViaMod 2 (357517-1) 357517 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 357517-1=(2^2 * 3^2 * 9931:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with ((h | h) | h)
    · have hq : r ∣ 2 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 2 ((357517-1)/2) 357517 357516 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (357516:ZMod 357517)≠1) (hx.symm.trans h)
    · have hq : r ∣ 3 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue3).mp hq
      have hx := powViaMod 2 ((357517-1)/3) 357517 132182 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (132182:ZMod 357517)≠1) (hx.symm.trans h)
    · have hq : r ∣ 9931 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue9931).mp hq
      have hx := powViaMod 2 ((357517-1)/9931) 357517 61615 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (61615:ZMod 357517)≠1) (hx.symm.trans h)

private theorem primeValue461 : Nat.Prime 461 := by norm_num

private theorem primeValue367879 : Nat.Prime 367879 := by
  apply lucas_primality 367879 (6:ZMod 367879)
  · exact powViaMod 6 (367879-1) 367879 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 367879-1=(2 * 3 * 7 * 19 * 461:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with ((((h | h) | h) | h) | h)
    · have hq : r ∣ 2 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 6 ((367879-1)/2) 367879 367878 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (367878:ZMod 367879)≠1) (hx.symm.trans h)
    · have hq : r ∣ 3 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue3).mp hq
      have hx := powViaMod 6 ((367879-1)/3) 367879 315411 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (315411:ZMod 367879)≠1) (hx.symm.trans h)
    · have hq : r ∣ 7 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue7).mp hq
      have hx := powViaMod 6 ((367879-1)/7) 367879 144281 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (144281:ZMod 367879)≠1) (hx.symm.trans h)
    · have hq : r ∣ 19 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue19).mp hq
      have hx := powViaMod 6 ((367879-1)/19) 367879 14725 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (14725:ZMod 367879)≠1) (hx.symm.trans h)
    · have hq : r ∣ 461 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue461).mp hq
      have hx := powViaMod 6 ((367879-1)/461) 367879 186208 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (186208:ZMod 367879)≠1) (hx.symm.trans h)

private theorem primeValue412193 : Nat.Prime 412193 := by
  apply lucas_primality 412193 (3:ZMod 412193)
  · exact powViaMod 3 (412193-1) 412193 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 412193-1=(2^5 * 11 * 1171:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with ((h | h) | h)
    · have hq : r ∣ 2 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 3 ((412193-1)/2) 412193 412192 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (412192:ZMod 412193)≠1) (hx.symm.trans h)
    · have hq : r ∣ 11 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue11).mp hq
      have hx := powViaMod 3 ((412193-1)/11) 412193 44303 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (44303:ZMod 412193)≠1) (hx.symm.trans h)
    · have hq : r ∣ 1171 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue1171).mp hq
      have hx := powViaMod 3 ((412193-1)/1171) 412193 253548 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (253548:ZMod 412193)≠1) (hx.symm.trans h)

private theorem primeValue430081 : Nat.Prime 430081 := by
  apply lucas_primality 430081 (13:ZMod 430081)
  · exact powViaMod 13 (430081-1) 430081 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 430081-1=(2^12 * 3 * 5 * 7:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with (((h | h) | h) | h)
    · have hq : r ∣ 2 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 13 ((430081-1)/2) 430081 430080 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (430080:ZMod 430081)≠1) (hx.symm.trans h)
    · have hq : r ∣ 3 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue3).mp hq
      have hx := powViaMod 13 ((430081-1)/3) 430081 217724 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (217724:ZMod 430081)≠1) (hx.symm.trans h)
    · have hq : r ∣ 5 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue5).mp hq
      have hx := powViaMod 13 ((430081-1)/5) 430081 34827 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (34827:ZMod 430081)≠1) (hx.symm.trans h)
    · have hq : r ∣ 7 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue7).mp hq
      have hx := powViaMod 13 ((430081-1)/7) 430081 156258 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (156258:ZMod 430081)≠1) (hx.symm.trans h)

private theorem primeValue1627 : Nat.Prime 1627 := by norm_num

private theorem primeValue445799 : Nat.Prime 445799 := by
  apply lucas_primality 445799 (7:ZMod 445799)
  · exact powViaMod 7 (445799-1) 445799 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 445799-1=(2 * 137 * 1627:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with ((h | h) | h)
    · have hq : r ∣ 2 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 7 ((445799-1)/2) 445799 445798 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (445798:ZMod 445799)≠1) (hx.symm.trans h)
    · have hq : r ∣ 137 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue137).mp hq
      have hx := powViaMod 7 ((445799-1)/137) 445799 76413 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (76413:ZMod 445799)≠1) (hx.symm.trans h)
    · have hq : r ∣ 1627 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue1627).mp hq
      have hx := powViaMod 7 ((445799-1)/1627) 445799 36406 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (36406:ZMod 445799)≠1) (hx.symm.trans h)

private theorem primeValue588433 : Nat.Prime 588433 := by
  apply lucas_primality 588433 (5:ZMod 588433)
  · exact powViaMod 5 (588433-1) 588433 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 588433-1=(2^4 * 3 * 13 * 23 * 41:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with ((((h | h) | h) | h) | h)
    · have hq : r ∣ 2 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 5 ((588433-1)/2) 588433 588432 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (588432:ZMod 588433)≠1) (hx.symm.trans h)
    · have hq : r ∣ 3 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue3).mp hq
      have hx := powViaMod 5 ((588433-1)/3) 588433 572768 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (572768:ZMod 588433)≠1) (hx.symm.trans h)
    · have hq : r ∣ 13 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue13).mp hq
      have hx := powViaMod 5 ((588433-1)/13) 588433 396541 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (396541:ZMod 588433)≠1) (hx.symm.trans h)
    · have hq : r ∣ 23 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue23).mp hq
      have hx := powViaMod 5 ((588433-1)/23) 588433 94806 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (94806:ZMod 588433)≠1) (hx.symm.trans h)
    · have hq : r ∣ 41 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue41).mp hq
      have hx := powViaMod 5 ((588433-1)/41) 588433 169553 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (169553:ZMod 588433)≠1) (hx.symm.trans h)

private theorem primeValue611879 : Nat.Prime 611879 := by
  apply lucas_primality 611879 (7:ZMod 611879)
  · exact powViaMod 7 (611879-1) 611879 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 611879-1=(2 * 31 * 71 * 139:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with (((h | h) | h) | h)
    · have hq : r ∣ 2 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 7 ((611879-1)/2) 611879 611878 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (611878:ZMod 611879)≠1) (hx.symm.trans h)
    · have hq : r ∣ 31 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue31).mp hq
      have hx := powViaMod 7 ((611879-1)/31) 611879 60190 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (60190:ZMod 611879)≠1) (hx.symm.trans h)
    · have hq : r ∣ 71 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue71).mp hq
      have hx := powViaMod 7 ((611879-1)/71) 611879 484131 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (484131:ZMod 611879)≠1) (hx.symm.trans h)
    · have hq : r ∣ 139 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue139).mp hq
      have hx := powViaMod 7 ((611879-1)/139) 611879 270597 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (270597:ZMod 611879)≠1) (hx.symm.trans h)

private theorem primeValue277 : Nat.Prime 277 := by norm_num

private theorem primeValue629899 : Nat.Prime 629899 := by
  apply lucas_primality 629899 (2:ZMod 629899)
  · exact powViaMod 2 (629899-1) 629899 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 629899-1=(2 * 3 * 277 * 379:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with (((h | h) | h) | h)
    · have hq : r ∣ 2 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 2 ((629899-1)/2) 629899 629898 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (629898:ZMod 629899)≠1) (hx.symm.trans h)
    · have hq : r ∣ 3 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue3).mp hq
      have hx := powViaMod 2 ((629899-1)/3) 629899 452976 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (452976:ZMod 629899)≠1) (hx.symm.trans h)
    · have hq : r ∣ 277 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue277).mp hq
      have hx := powViaMod 2 ((629899-1)/277) 629899 213964 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (213964:ZMod 629899)≠1) (hx.symm.trans h)
    · have hq : r ∣ 379 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue379).mp hq
      have hx := powViaMod 2 ((629899-1)/379) 629899 216538 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (216538:ZMod 629899)≠1) (hx.symm.trans h)

private theorem primeValue2659 : Nat.Prime 2659 := by norm_num

private theorem primeValue90407 : Nat.Prime 90407 := by
  apply lucas_primality 90407 (5:ZMod 90407)
  · exact powViaMod 5 (90407-1) 90407 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 90407-1=(2 * 17 * 2659:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with ((h | h) | h)
    · have hq : r ∣ 2 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 5 ((90407-1)/2) 90407 90406 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (90406:ZMod 90407)≠1) (hx.symm.trans h)
    · have hq : r ∣ 17 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue17).mp hq
      have hx := powViaMod 5 ((90407-1)/17) 90407 55087 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (55087:ZMod 90407)≠1) (hx.symm.trans h)
    · have hq : r ∣ 2659 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2659).mp hq
      have hx := powViaMod 5 ((90407-1)/2659) 90407 15158 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (15158:ZMod 90407)≠1) (hx.symm.trans h)

private theorem primeValue723257 : Nat.Prime 723257 := by
  apply lucas_primality 723257 (3:ZMod 723257)
  · exact powViaMod 3 (723257-1) 723257 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 723257-1=(2^3 * 90407:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with (h | h)
    · have hq : r ∣ 2 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 3 ((723257-1)/2) 723257 723256 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (723256:ZMod 723257)≠1) (hx.symm.trans h)
    · have hq : r ∣ 90407 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue90407).mp hq
      have hx := powViaMod 3 ((723257-1)/90407) 723257 6561 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (6561:ZMod 723257)≠1) (hx.symm.trans h)

private theorem primeValue433 : Nat.Prime 433 := by norm_num

private theorem primeValue781999 : Nat.Prime 781999 := by
  apply lucas_primality 781999 (3:ZMod 781999)
  · exact powViaMod 3 (781999-1) 781999 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 781999-1=(2 * 3 * 7 * 43 * 433:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with ((((h | h) | h) | h) | h)
    · have hq : r ∣ 2 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 3 ((781999-1)/2) 781999 781998 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (781998:ZMod 781999)≠1) (hx.symm.trans h)
    · have hq : r ∣ 3 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue3).mp hq
      have hx := powViaMod 3 ((781999-1)/3) 781999 549806 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (549806:ZMod 781999)≠1) (hx.symm.trans h)
    · have hq : r ∣ 7 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue7).mp hq
      have hx := powViaMod 3 ((781999-1)/7) 781999 276888 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (276888:ZMod 781999)≠1) (hx.symm.trans h)
    · have hq : r ∣ 43 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue43).mp hq
      have hx := powViaMod 3 ((781999-1)/43) 781999 633760 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (633760:ZMod 781999)≠1) (hx.symm.trans h)
    · have hq : r ∣ 433 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue433).mp hq
      have hx := powViaMod 3 ((781999-1)/433) 781999 96116 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (96116:ZMod 781999)≠1) (hx.symm.trans h)

private theorem primeValue1597 : Nat.Prime 1597 := by norm_num

private theorem primeValue804889 : Nat.Prime 804889 := by
  apply lucas_primality 804889 (13:ZMod 804889)
  · exact powViaMod 13 (804889-1) 804889 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 804889-1=(2^3 * 3^2 * 7 * 1597:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with (((h | h) | h) | h)
    · have hq : r ∣ 2 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 13 ((804889-1)/2) 804889 804888 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (804888:ZMod 804889)≠1) (hx.symm.trans h)
    · have hq : r ∣ 3 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue3).mp hq
      have hx := powViaMod 13 ((804889-1)/3) 804889 493242 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (493242:ZMod 804889)≠1) (hx.symm.trans h)
    · have hq : r ∣ 7 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue7).mp hq
      have hx := powViaMod 13 ((804889-1)/7) 804889 737340 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (737340:ZMod 804889)≠1) (hx.symm.trans h)
    · have hq : r ∣ 1597 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue1597).mp hq
      have hx := powViaMod 13 ((804889-1)/1597) 804889 355429 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (355429:ZMod 804889)≠1) (hx.symm.trans h)

private theorem primeValue349 : Nat.Prime 349 := by norm_num

private theorem primeValue136111 : Nat.Prime 136111 := by
  apply lucas_primality 136111 (3:ZMod 136111)
  · exact powViaMod 3 (136111-1) 136111 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 136111-1=(2 * 3 * 5 * 13 * 349:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with ((((h | h) | h) | h) | h)
    · have hq : r ∣ 2 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 3 ((136111-1)/2) 136111 136110 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (136110:ZMod 136111)≠1) (hx.symm.trans h)
    · have hq : r ∣ 3 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue3).mp hq
      have hx := powViaMod 3 ((136111-1)/3) 136111 101923 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (101923:ZMod 136111)≠1) (hx.symm.trans h)
    · have hq : r ∣ 5 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue5).mp hq
      have hx := powViaMod 3 ((136111-1)/5) 136111 108103 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (108103:ZMod 136111)≠1) (hx.symm.trans h)
    · have hq : r ∣ 13 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue13).mp hq
      have hx := powViaMod 3 ((136111-1)/13) 136111 57927 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (57927:ZMod 136111)≠1) (hx.symm.trans h)
    · have hq : r ∣ 349 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue349).mp hq
      have hx := powViaMod 3 ((136111-1)/349) 136111 132850 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (132850:ZMod 136111)≠1) (hx.symm.trans h)

private theorem primeValue816667 : Nat.Prime 816667 := by
  apply lucas_primality 816667 (2:ZMod 816667)
  · exact powViaMod 2 (816667-1) 816667 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 816667-1=(2 * 3 * 136111:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with ((h | h) | h)
    · have hq : r ∣ 2 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 2 ((816667-1)/2) 816667 816666 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (816666:ZMod 816667)≠1) (hx.symm.trans h)
    · have hq : r ∣ 3 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue3).mp hq
      have hx := powViaMod 2 ((816667-1)/3) 816667 797054 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (797054:ZMod 816667)≠1) (hx.symm.trans h)
    · have hq : r ∣ 136111 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue136111).mp hq
      have hx := powViaMod 2 ((816667-1)/136111) 816667 64 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (64:ZMod 816667)≠1) (hx.symm.trans h)

private theorem primeValue832681 : Nat.Prime 832681 := by
  apply lucas_primality 832681 (13:ZMod 832681)
  · exact powViaMod 13 (832681-1) 832681 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 832681-1=(2^3 * 3^4 * 5 * 257:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with (((h | h) | h) | h)
    · have hq : r ∣ 2 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 13 ((832681-1)/2) 832681 832680 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (832680:ZMod 832681)≠1) (hx.symm.trans h)
    · have hq : r ∣ 3 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue3).mp hq
      have hx := powViaMod 13 ((832681-1)/3) 832681 265870 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (265870:ZMod 832681)≠1) (hx.symm.trans h)
    · have hq : r ∣ 5 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue5).mp hq
      have hx := powViaMod 13 ((832681-1)/5) 832681 783865 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (783865:ZMod 832681)≠1) (hx.symm.trans h)
    · have hq : r ∣ 257 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue257).mp hq
      have hx := powViaMod 13 ((832681-1)/257) 832681 476669 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (476669:ZMod 832681)≠1) (hx.symm.trans h)

private theorem primeValue54869 : Nat.Prime 54869 := by
  apply lucas_primality 54869 (2:ZMod 54869)
  · exact powViaMod 2 (54869-1) 54869 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 54869-1=(2^2 * 11 * 29 * 43:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with (((h | h) | h) | h)
    · have hq : r ∣ 2 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 2 ((54869-1)/2) 54869 54868 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (54868:ZMod 54869)≠1) (hx.symm.trans h)
    · have hq : r ∣ 11 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue11).mp hq
      have hx := powViaMod 2 ((54869-1)/11) 54869 24268 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (24268:ZMod 54869)≠1) (hx.symm.trans h)
    · have hq : r ∣ 29 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue29).mp hq
      have hx := powViaMod 2 ((54869-1)/29) 54869 39632 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (39632:ZMod 54869)≠1) (hx.symm.trans h)
    · have hq : r ∣ 43 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue43).mp hq
      have hx := powViaMod 2 ((54869-1)/43) 54869 4610 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (4610:ZMod 54869)≠1) (hx.symm.trans h)

private theorem primeValue438953 : Nat.Prime 438953 := by
  apply lucas_primality 438953 (3:ZMod 438953)
  · exact powViaMod 3 (438953-1) 438953 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 438953-1=(2^3 * 54869:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with (h | h)
    · have hq : r ∣ 2 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 3 ((438953-1)/2) 438953 438952 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (438952:ZMod 438953)≠1) (hx.symm.trans h)
    · have hq : r ∣ 54869 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue54869).mp hq
      have hx := powViaMod 3 ((438953-1)/54869) 438953 6561 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (6561:ZMod 438953)≠1) (hx.symm.trans h)

private theorem primeValue877907 : Nat.Prime 877907 := by
  apply lucas_primality 877907 (2:ZMod 877907)
  · exact powViaMod 2 (877907-1) 877907 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 877907-1=(2 * 438953:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with (h | h)
    · have hq : r ∣ 2 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 2 ((877907-1)/2) 877907 877906 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (877906:ZMod 877907)≠1) (hx.symm.trans h)
    · have hq : r ∣ 438953 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue438953).mp hq
      have hx := powViaMod 2 ((877907-1)/438953) 877907 4 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (4:ZMod 877907)≠1) (hx.symm.trans h)

private theorem primeValue4603 : Nat.Prime 4603 := by norm_num

private theorem primeValue966631 : Nat.Prime 966631 := by
  apply lucas_primality 966631 (3:ZMod 966631)
  · exact powViaMod 3 (966631-1) 966631 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 966631-1=(2 * 3 * 5 * 7 * 4603:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with ((((h | h) | h) | h) | h)
    · have hq : r ∣ 2 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 3 ((966631-1)/2) 966631 966630 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (966630:ZMod 966631)≠1) (hx.symm.trans h)
    · have hq : r ∣ 3 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue3).mp hq
      have hx := powViaMod 3 ((966631-1)/3) 966631 741793 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (741793:ZMod 966631)≠1) (hx.symm.trans h)
    · have hq : r ∣ 5 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue5).mp hq
      have hx := powViaMod 3 ((966631-1)/5) 966631 39258 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (39258:ZMod 966631)≠1) (hx.symm.trans h)
    · have hq : r ∣ 7 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue7).mp hq
      have hx := powViaMod 3 ((966631-1)/7) 966631 440018 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (440018:ZMod 966631)≠1) (hx.symm.trans h)
    · have hq : r ∣ 4603 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue4603).mp hq
      have hx := powViaMod 3 ((966631-1)/4603) 966631 9369 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (9369:ZMod 966631)≠1) (hx.symm.trans h)

private theorem primeValue1143101 : Nat.Prime 1143101 := by
  apply lucas_primality 1143101 (10:ZMod 1143101)
  · exact powViaMod 10 (1143101-1) 1143101 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 1143101-1=(2^2 * 5^2 * 7 * 23 * 71:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with ((((h | h) | h) | h) | h)
    · have hq : r ∣ 2 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 10 ((1143101-1)/2) 1143101 1143100 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (1143100:ZMod 1143101)≠1) (hx.symm.trans h)
    · have hq : r ∣ 5 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue5).mp hq
      have hx := powViaMod 10 ((1143101-1)/5) 1143101 124119 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (124119:ZMod 1143101)≠1) (hx.symm.trans h)
    · have hq : r ∣ 7 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue7).mp hq
      have hx := powViaMod 10 ((1143101-1)/7) 1143101 71317 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (71317:ZMod 1143101)≠1) (hx.symm.trans h)
    · have hq : r ∣ 23 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue23).mp hq
      have hx := powViaMod 10 ((1143101-1)/23) 1143101 926187 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (926187:ZMod 1143101)≠1) (hx.symm.trans h)
    · have hq : r ∣ 71 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue71).mp hq
      have hx := powViaMod 10 ((1143101-1)/71) 1143101 701165 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (701165:ZMod 1143101)≠1) (hx.symm.trans h)

private theorem primeValue1192109 : Nat.Prime 1192109 := by
  apply lucas_primality 1192109 (2:ZMod 1192109)
  · exact powViaMod 2 (1192109-1) 1192109 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 1192109-1=(2^2 * 17 * 47 * 373:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with (((h | h) | h) | h)
    · have hq : r ∣ 2 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 2 ((1192109-1)/2) 1192109 1192108 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (1192108:ZMod 1192109)≠1) (hx.symm.trans h)
    · have hq : r ∣ 17 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue17).mp hq
      have hx := powViaMod 2 ((1192109-1)/17) 1192109 451084 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (451084:ZMod 1192109)≠1) (hx.symm.trans h)
    · have hq : r ∣ 47 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue47).mp hq
      have hx := powViaMod 2 ((1192109-1)/47) 1192109 11097 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (11097:ZMod 1192109)≠1) (hx.symm.trans h)
    · have hq : r ∣ 373 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue373).mp hq
      have hx := powViaMod 2 ((1192109-1)/373) 1192109 251313 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (251313:ZMod 1192109)≠1) (hx.symm.trans h)

private theorem primeValue15199 : Nat.Prime 15199 := by
  apply lucas_primality 15199 (6:ZMod 15199)
  · exact powViaMod 6 (15199-1) 15199 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 15199-1=(2 * 3 * 17 * 149:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with (((h | h) | h) | h)
    · have hq : r ∣ 2 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 6 ((15199-1)/2) 15199 15198 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (15198:ZMod 15199)≠1) (hx.symm.trans h)
    · have hq : r ∣ 3 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue3).mp hq
      have hx := powViaMod 6 ((15199-1)/3) 15199 9984 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (9984:ZMod 15199)≠1) (hx.symm.trans h)
    · have hq : r ∣ 17 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue17).mp hq
      have hx := powViaMod 6 ((15199-1)/17) 15199 2561 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (2561:ZMod 15199)≠1) (hx.symm.trans h)
    · have hq : r ∣ 149 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue149).mp hq
      have hx := powViaMod 6 ((15199-1)/149) 15199 6859 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (6859:ZMod 15199)≠1) (hx.symm.trans h)

private theorem primeValue1246319 : Nat.Prime 1246319 := by
  apply lucas_primality 1246319 (7:ZMod 1246319)
  · exact powViaMod 7 (1246319-1) 1246319 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 1246319-1=(2 * 41 * 15199:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with ((h | h) | h)
    · have hq : r ∣ 2 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 7 ((1246319-1)/2) 1246319 1246318 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (1246318:ZMod 1246319)≠1) (hx.symm.trans h)
    · have hq : r ∣ 41 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue41).mp hq
      have hx := powViaMod 7 ((1246319-1)/41) 1246319 412719 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (412719:ZMod 1246319)≠1) (hx.symm.trans h)
    · have hq : r ∣ 15199 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue15199).mp hq
      have hx := powViaMod 7 ((1246319-1)/15199) 1246319 615411 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (615411:ZMod 1246319)≠1) (hx.symm.trans h)

private theorem primeValue2069 : Nat.Prime 2069 := by norm_num

private theorem primeValue1282781 : Nat.Prime 1282781 := by
  apply lucas_primality 1282781 (2:ZMod 1282781)
  · exact powViaMod 2 (1282781-1) 1282781 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 1282781-1=(2^2 * 5 * 31 * 2069:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with (((h | h) | h) | h)
    · have hq : r ∣ 2 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 2 ((1282781-1)/2) 1282781 1282780 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (1282780:ZMod 1282781)≠1) (hx.symm.trans h)
    · have hq : r ∣ 5 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue5).mp hq
      have hx := powViaMod 2 ((1282781-1)/5) 1282781 835230 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (835230:ZMod 1282781)≠1) (hx.symm.trans h)
    · have hq : r ∣ 31 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue31).mp hq
      have hx := powViaMod 2 ((1282781-1)/31) 1282781 560408 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (560408:ZMod 1282781)≠1) (hx.symm.trans h)
    · have hq : r ∣ 2069 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2069).mp hq
      have hx := powViaMod 2 ((1282781-1)/2069) 1282781 253008 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (253008:ZMod 1282781)≠1) (hx.symm.trans h)

private theorem primeValue9551 : Nat.Prime 9551 := by norm_num

private theorem primeValue114613 : Nat.Prime 114613 := by
  apply lucas_primality 114613 (6:ZMod 114613)
  · exact powViaMod 6 (114613-1) 114613 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 114613-1=(2^2 * 3 * 9551:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with ((h | h) | h)
    · have hq : r ∣ 2 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 6 ((114613-1)/2) 114613 114612 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (114612:ZMod 114613)≠1) (hx.symm.trans h)
    · have hq : r ∣ 3 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue3).mp hq
      have hx := powViaMod 6 ((114613-1)/3) 114613 106068 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (106068:ZMod 114613)≠1) (hx.symm.trans h)
    · have hq : r ∣ 9551 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue9551).mp hq
      have hx := powViaMod 6 ((114613-1)/9551) 114613 52240 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (52240:ZMod 114613)≠1) (hx.symm.trans h)

private theorem primeValue1375357 : Nat.Prime 1375357 := by
  apply lucas_primality 1375357 (2:ZMod 1375357)
  · exact powViaMod 2 (1375357-1) 1375357 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 1375357-1=(2^2 * 3 * 114613:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with ((h | h) | h)
    · have hq : r ∣ 2 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 2 ((1375357-1)/2) 1375357 1375356 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (1375356:ZMod 1375357)≠1) (hx.symm.trans h)
    · have hq : r ∣ 3 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue3).mp hq
      have hx := powViaMod 2 ((1375357-1)/3) 1375357 415971 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (415971:ZMod 1375357)≠1) (hx.symm.trans h)
    · have hq : r ∣ 114613 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue114613).mp hq
      have hx := powViaMod 2 ((1375357-1)/114613) 1375357 4096 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (4096:ZMod 1375357)≠1) (hx.symm.trans h)

private theorem primeValue1463353 : Nat.Prime 1463353 := by
  apply lucas_primality 1463353 (5:ZMod 1463353)
  · exact powViaMod 5 (1463353-1) 1463353 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 1463353-1=(2^3 * 3 * 11 * 23 * 241:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with ((((h | h) | h) | h) | h)
    · have hq : r ∣ 2 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 5 ((1463353-1)/2) 1463353 1463352 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (1463352:ZMod 1463353)≠1) (hx.symm.trans h)
    · have hq : r ∣ 3 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue3).mp hq
      have hx := powViaMod 5 ((1463353-1)/3) 1463353 924054 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (924054:ZMod 1463353)≠1) (hx.symm.trans h)
    · have hq : r ∣ 11 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue11).mp hq
      have hx := powViaMod 5 ((1463353-1)/11) 1463353 33787 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (33787:ZMod 1463353)≠1) (hx.symm.trans h)
    · have hq : r ∣ 23 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue23).mp hq
      have hx := powViaMod 5 ((1463353-1)/23) 1463353 154366 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (154366:ZMod 1463353)≠1) (hx.symm.trans h)
    · have hq : r ∣ 241 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue241).mp hq
      have hx := powViaMod 5 ((1463353-1)/241) 1463353 889720 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (889720:ZMod 1463353)≠1) (hx.symm.trans h)

private theorem primeValue281 : Nat.Prime 281 := by norm_num

private theorem primeValue792983 : Nat.Prime 792983 := by
  apply lucas_primality 792983 (5:ZMod 792983)
  · exact powViaMod 5 (792983-1) 792983 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 792983-1=(2 * 17 * 83 * 281:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with (((h | h) | h) | h)
    · have hq : r ∣ 2 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 5 ((792983-1)/2) 792983 792982 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (792982:ZMod 792983)≠1) (hx.symm.trans h)
    · have hq : r ∣ 17 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue17).mp hq
      have hx := powViaMod 5 ((792983-1)/17) 792983 128732 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (128732:ZMod 792983)≠1) (hx.symm.trans h)
    · have hq : r ∣ 83 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue83).mp hq
      have hx := powViaMod 5 ((792983-1)/83) 792983 576916 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (576916:ZMod 792983)≠1) (hx.symm.trans h)
    · have hq : r ∣ 281 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue281).mp hq
      have hx := powViaMod 5 ((792983-1)/281) 792983 409001 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (409001:ZMod 792983)≠1) (hx.symm.trans h)

private theorem primeValue1585967 : Nat.Prime 1585967 := by
  apply lucas_primality 1585967 (5:ZMod 1585967)
  · exact powViaMod 5 (1585967-1) 1585967 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 1585967-1=(2 * 792983:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with (h | h)
    · have hq : r ∣ 2 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 5 ((1585967-1)/2) 1585967 1585966 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (1585966:ZMod 1585967)≠1) (hx.symm.trans h)
    · have hq : r ∣ 792983 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue792983).mp hq
      have hx := powViaMod 5 ((1585967-1)/792983) 1585967 25 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (25:ZMod 1585967)≠1) (hx.symm.trans h)

private theorem primeValue80447 : Nat.Prime 80447 := by
  apply lucas_primality 80447 (5:ZMod 80447)
  · exact powViaMod 5 (80447-1) 80447 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 80447-1=(2 * 19 * 29 * 73:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with (((h | h) | h) | h)
    · have hq : r ∣ 2 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 5 ((80447-1)/2) 80447 80446 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (80446:ZMod 80447)≠1) (hx.symm.trans h)
    · have hq : r ∣ 19 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue19).mp hq
      have hx := powViaMod 5 ((80447-1)/19) 80447 60972 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (60972:ZMod 80447)≠1) (hx.symm.trans h)
    · have hq : r ∣ 29 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue29).mp hq
      have hx := powViaMod 5 ((80447-1)/29) 80447 19103 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (19103:ZMod 80447)≠1) (hx.symm.trans h)
    · have hq : r ∣ 73 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue73).mp hq
      have hx := powViaMod 5 ((80447-1)/73) 80447 43982 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (43982:ZMod 80447)≠1) (hx.symm.trans h)

private theorem primeValue1608941 : Nat.Prime 1608941 := by
  apply lucas_primality 1608941 (3:ZMod 1608941)
  · exact powViaMod 3 (1608941-1) 1608941 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 1608941-1=(2^2 * 5 * 80447:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with ((h | h) | h)
    · have hq : r ∣ 2 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 3 ((1608941-1)/2) 1608941 1608940 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (1608940:ZMod 1608941)≠1) (hx.symm.trans h)
    · have hq : r ∣ 5 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue5).mp hq
      have hx := powViaMod 3 ((1608941-1)/5) 1608941 416325 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (416325:ZMod 1608941)≠1) (hx.symm.trans h)
    · have hq : r ∣ 80447 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue80447).mp hq
      have hx := powViaMod 3 ((1608941-1)/80447) 1608941 209254 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (209254:ZMod 1608941)≠1) (hx.symm.trans h)

private theorem primeValue1649759 : Nat.Prime 1649759 := by
  apply lucas_primality 1649759 (17:ZMod 1649759)
  · exact powViaMod 17 (1649759-1) 1649759 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 1649759-1=(2 * 11 * 31 * 41 * 59:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with ((((h | h) | h) | h) | h)
    · have hq : r ∣ 2 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 17 ((1649759-1)/2) 1649759 1649758 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (1649758:ZMod 1649759)≠1) (hx.symm.trans h)
    · have hq : r ∣ 11 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue11).mp hq
      have hx := powViaMod 17 ((1649759-1)/11) 1649759 39031 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (39031:ZMod 1649759)≠1) (hx.symm.trans h)
    · have hq : r ∣ 31 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue31).mp hq
      have hx := powViaMod 17 ((1649759-1)/31) 1649759 856135 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (856135:ZMod 1649759)≠1) (hx.symm.trans h)
    · have hq : r ∣ 41 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue41).mp hq
      have hx := powViaMod 17 ((1649759-1)/41) 1649759 1226352 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (1226352:ZMod 1649759)≠1) (hx.symm.trans h)
    · have hq : r ∣ 59 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue59).mp hq
      have hx := powViaMod 17 ((1649759-1)/59) 1649759 255634 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (255634:ZMod 1649759)≠1) (hx.symm.trans h)

private theorem primeValue367 : Nat.Prime 367 := by norm_num

private theorem primeValue1816651 : Nat.Prime 1816651 := by
  apply lucas_primality 1816651 (2:ZMod 1816651)
  · exact powViaMod 2 (1816651-1) 1816651 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 1816651-1=(2 * 3^2 * 5^2 * 11 * 367:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with ((((h | h) | h) | h) | h)
    · have hq : r ∣ 2 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 2 ((1816651-1)/2) 1816651 1816650 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (1816650:ZMod 1816651)≠1) (hx.symm.trans h)
    · have hq : r ∣ 3 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue3).mp hq
      have hx := powViaMod 2 ((1816651-1)/3) 1816651 457582 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (457582:ZMod 1816651)≠1) (hx.symm.trans h)
    · have hq : r ∣ 5 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue5).mp hq
      have hx := powViaMod 2 ((1816651-1)/5) 1816651 272406 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (272406:ZMod 1816651)≠1) (hx.symm.trans h)
    · have hq : r ∣ 11 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue11).mp hq
      have hx := powViaMod 2 ((1816651-1)/11) 1816651 357998 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (357998:ZMod 1816651)≠1) (hx.symm.trans h)
    · have hq : r ∣ 367 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue367).mp hq
      have hx := powViaMod 2 ((1816651-1)/367) 1816651 1165077 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (1165077:ZMod 1816651)≠1) (hx.symm.trans h)

private theorem primeValue107 : Nat.Prime 107 := by norm_num

private theorem primeValue1843183 : Nat.Prime 1843183 := by
  apply lucas_primality 1843183 (3:ZMod 1843183)
  · exact powViaMod 3 (1843183-1) 1843183 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 1843183-1=(2 * 3^3 * 11 * 29 * 107:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with ((((h | h) | h) | h) | h)
    · have hq : r ∣ 2 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 3 ((1843183-1)/2) 1843183 1843182 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (1843182:ZMod 1843183)≠1) (hx.symm.trans h)
    · have hq : r ∣ 3 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue3).mp hq
      have hx := powViaMod 3 ((1843183-1)/3) 1843183 1728456 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (1728456:ZMod 1843183)≠1) (hx.symm.trans h)
    · have hq : r ∣ 11 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue11).mp hq
      have hx := powViaMod 3 ((1843183-1)/11) 1843183 523059 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (523059:ZMod 1843183)≠1) (hx.symm.trans h)
    · have hq : r ∣ 29 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue29).mp hq
      have hx := powViaMod 3 ((1843183-1)/29) 1843183 761765 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (761765:ZMod 1843183)≠1) (hx.symm.trans h)
    · have hq : r ∣ 107 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue107).mp hq
      have hx := powViaMod 3 ((1843183-1)/107) 1843183 28326 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (28326:ZMod 1843183)≠1) (hx.symm.trans h)

private theorem primeValue5119 : Nat.Prime 5119 := by norm_num

private theorem primeValue1934983 : Nat.Prime 1934983 := by
  apply lucas_primality 1934983 (5:ZMod 1934983)
  · exact powViaMod 5 (1934983-1) 1934983 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 1934983-1=(2 * 3^3 * 7 * 5119:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with (((h | h) | h) | h)
    · have hq : r ∣ 2 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 5 ((1934983-1)/2) 1934983 1934982 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (1934982:ZMod 1934983)≠1) (hx.symm.trans h)
    · have hq : r ∣ 3 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue3).mp hq
      have hx := powViaMod 5 ((1934983-1)/3) 1934983 780257 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (780257:ZMod 1934983)≠1) (hx.symm.trans h)
    · have hq : r ∣ 7 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue7).mp hq
      have hx := powViaMod 5 ((1934983-1)/7) 1934983 453660 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (453660:ZMod 1934983)≠1) (hx.symm.trans h)
    · have hq : r ∣ 5119 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue5119).mp hq
      have hx := powViaMod 5 ((1934983-1)/5119) 1934983 1178822 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (1178822:ZMod 1934983)≠1) (hx.symm.trans h)

private theorem primeValue1901 : Nat.Prime 1901 := by norm_num

private theorem primeValue2159537 : Nat.Prime 2159537 := by
  apply lucas_primality 2159537 (3:ZMod 2159537)
  · exact powViaMod 3 (2159537-1) 2159537 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 2159537-1=(2^4 * 71 * 1901:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with ((h | h) | h)
    · have hq : r ∣ 2 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 3 ((2159537-1)/2) 2159537 2159536 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (2159536:ZMod 2159537)≠1) (hx.symm.trans h)
    · have hq : r ∣ 71 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue71).mp hq
      have hx := powViaMod 3 ((2159537-1)/71) 2159537 1160418 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (1160418:ZMod 2159537)≠1) (hx.symm.trans h)
    · have hq : r ∣ 1901 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue1901).mp hq
      have hx := powViaMod 3 ((2159537-1)/1901) 2159537 1457643 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (1457643:ZMod 2159537)≠1) (hx.symm.trans h)

private theorem primeValue3559 : Nat.Prime 3559 := by norm_num

private theorem primeValue2213699 : Nat.Prime 2213699 := by
  apply lucas_primality 2213699 (2:ZMod 2213699)
  · exact powViaMod 2 (2213699-1) 2213699 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 2213699-1=(2 * 311 * 3559:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with ((h | h) | h)
    · have hq : r ∣ 2 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 2 ((2213699-1)/2) 2213699 2213698 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (2213698:ZMod 2213699)≠1) (hx.symm.trans h)
    · have hq : r ∣ 311 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue311).mp hq
      have hx := powViaMod 2 ((2213699-1)/311) 2213699 1509542 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (1509542:ZMod 2213699)≠1) (hx.symm.trans h)
    · have hq : r ∣ 3559 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue3559).mp hq
      have hx := powViaMod 2 ((2213699-1)/3559) 2213699 1633598 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (1633598:ZMod 2213699)≠1) (hx.symm.trans h)

private theorem primeValue16883 : Nat.Prime 16883 := by
  apply lucas_primality 16883 (2:ZMod 16883)
  · exact powViaMod 2 (16883-1) 16883 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 16883-1=(2 * 23 * 367:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with ((h | h) | h)
    · have hq : r ∣ 2 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 2 ((16883-1)/2) 16883 16882 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (16882:ZMod 16883)≠1) (hx.symm.trans h)
    · have hq : r ∣ 23 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue23).mp hq
      have hx := powViaMod 2 ((16883-1)/23) 16883 16008 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (16008:ZMod 16883)≠1) (hx.symm.trans h)
    · have hq : r ∣ 367 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue367).mp hq
      have hx := powViaMod 2 ((16883-1)/367) 16883 16798 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (16798:ZMod 16883)≠1) (hx.symm.trans h)

private theorem primeValue2464919 : Nat.Prime 2464919 := by
  apply lucas_primality 2464919 (7:ZMod 2464919)
  · exact powViaMod 7 (2464919-1) 2464919 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 2464919-1=(2 * 73 * 16883:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with ((h | h) | h)
    · have hq : r ∣ 2 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 7 ((2464919-1)/2) 2464919 2464918 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (2464918:ZMod 2464919)≠1) (hx.symm.trans h)
    · have hq : r ∣ 73 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue73).mp hq
      have hx := powViaMod 7 ((2464919-1)/73) 2464919 486085 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (486085:ZMod 2464919)≠1) (hx.symm.trans h)
    · have hq : r ∣ 16883 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue16883).mp hq
      have hx := powViaMod 7 ((2464919-1)/16883) 2464919 353789 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (353789:ZMod 2464919)≠1) (hx.symm.trans h)

private theorem primeValue2647 : Nat.Prime 2647 := by norm_num

private theorem primeValue2588767 : Nat.Prime 2588767 := by
  apply lucas_primality 2588767 (3:ZMod 2588767)
  · exact powViaMod 3 (2588767-1) 2588767 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 2588767-1=(2 * 3 * 163 * 2647:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with (((h | h) | h) | h)
    · have hq : r ∣ 2 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 3 ((2588767-1)/2) 2588767 2588766 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (2588766:ZMod 2588767)≠1) (hx.symm.trans h)
    · have hq : r ∣ 3 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue3).mp hq
      have hx := powViaMod 3 ((2588767-1)/3) 2588767 1011831 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (1011831:ZMod 2588767)≠1) (hx.symm.trans h)
    · have hq : r ∣ 163 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue163).mp hq
      have hx := powViaMod 3 ((2588767-1)/163) 2588767 1239020 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (1239020:ZMod 2588767)≠1) (hx.symm.trans h)
    · have hq : r ∣ 2647 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2647).mp hq
      have hx := powViaMod 3 ((2588767-1)/2647) 2588767 895430 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (895430:ZMod 2588767)≠1) (hx.symm.trans h)

private theorem primeValue1340411 : Nat.Prime 1340411 := by
  apply lucas_primality 1340411 (2:ZMod 1340411)
  · exact powViaMod 2 (1340411-1) 1340411 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 1340411-1=(2 * 5 * 311 * 431:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with (((h | h) | h) | h)
    · have hq : r ∣ 2 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 2 ((1340411-1)/2) 1340411 1340410 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (1340410:ZMod 1340411)≠1) (hx.symm.trans h)
    · have hq : r ∣ 5 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue5).mp hq
      have hx := powViaMod 2 ((1340411-1)/5) 1340411 1027382 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (1027382:ZMod 1340411)≠1) (hx.symm.trans h)
    · have hq : r ∣ 311 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue311).mp hq
      have hx := powViaMod 2 ((1340411-1)/311) 1340411 498208 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (498208:ZMod 1340411)≠1) (hx.symm.trans h)
    · have hq : r ∣ 431 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue431).mp hq
      have hx := powViaMod 2 ((1340411-1)/431) 1340411 110668 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (110668:ZMod 1340411)≠1) (hx.symm.trans h)

private theorem primeValue2680823 : Nat.Prime 2680823 := by
  apply lucas_primality 2680823 (5:ZMod 2680823)
  · exact powViaMod 5 (2680823-1) 2680823 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 2680823-1=(2 * 1340411:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with (h | h)
    · have hq : r ∣ 2 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 5 ((2680823-1)/2) 2680823 2680822 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (2680822:ZMod 2680823)≠1) (hx.symm.trans h)
    · have hq : r ∣ 1340411 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue1340411).mp hq
      have hx := powViaMod 5 ((2680823-1)/1340411) 2680823 25 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (25:ZMod 2680823)≠1) (hx.symm.trans h)

private theorem primeValue587 : Nat.Prime 587 := by norm_num

private theorem primeValue2711941 : Nat.Prime 2711941 := by
  apply lucas_primality 2711941 (22:ZMod 2711941)
  · exact powViaMod 22 (2711941-1) 2711941 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 2711941-1=(2^2 * 3 * 5 * 7 * 11 * 587:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with (((((h | h) | h) | h) | h) | h)
    · have hq : r ∣ 2 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 22 ((2711941-1)/2) 2711941 2711940 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (2711940:ZMod 2711941)≠1) (hx.symm.trans h)
    · have hq : r ∣ 3 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue3).mp hq
      have hx := powViaMod 22 ((2711941-1)/3) 2711941 959226 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (959226:ZMod 2711941)≠1) (hx.symm.trans h)
    · have hq : r ∣ 5 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue5).mp hq
      have hx := powViaMod 22 ((2711941-1)/5) 2711941 633132 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (633132:ZMod 2711941)≠1) (hx.symm.trans h)
    · have hq : r ∣ 7 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue7).mp hq
      have hx := powViaMod 22 ((2711941-1)/7) 2711941 323851 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (323851:ZMod 2711941)≠1) (hx.symm.trans h)
    · have hq : r ∣ 11 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue11).mp hq
      have hx := powViaMod 22 ((2711941-1)/11) 2711941 2461762 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (2461762:ZMod 2711941)≠1) (hx.symm.trans h)
    · have hq : r ∣ 587 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue587).mp hq
      have hx := powViaMod 22 ((2711941-1)/587) 2711941 660602 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (660602:ZMod 2711941)≠1) (hx.symm.trans h)

private theorem primeValue1021 : Nat.Prime 1021 := by norm_num

private theorem primeValue53093 : Nat.Prime 53093 := by
  apply lucas_primality 53093 (2:ZMod 53093)
  · exact powViaMod 2 (53093-1) 53093 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 53093-1=(2^2 * 13 * 1021:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with ((h | h) | h)
    · have hq : r ∣ 2 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 2 ((53093-1)/2) 53093 53092 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (53092:ZMod 53093)≠1) (hx.symm.trans h)
    · have hq : r ∣ 13 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue13).mp hq
      have hx := powViaMod 2 ((53093-1)/13) 53093 38158 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (38158:ZMod 53093)≠1) (hx.symm.trans h)
    · have hq : r ∣ 1021 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue1021).mp hq
      have hx := powViaMod 2 ((53093-1)/1021) 53093 48600 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (48600:ZMod 53093)≠1) (hx.symm.trans h)

private theorem primeValue1380419 : Nat.Prime 1380419 := by
  apply lucas_primality 1380419 (2:ZMod 1380419)
  · exact powViaMod 2 (1380419-1) 1380419 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 1380419-1=(2 * 13 * 53093:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with ((h | h) | h)
    · have hq : r ∣ 2 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 2 ((1380419-1)/2) 1380419 1380418 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (1380418:ZMod 1380419)≠1) (hx.symm.trans h)
    · have hq : r ∣ 13 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue13).mp hq
      have hx := powViaMod 2 ((1380419-1)/13) 1380419 349294 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (349294:ZMod 1380419)≠1) (hx.symm.trans h)
    · have hq : r ∣ 53093 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue53093).mp hq
      have hx := powViaMod 2 ((1380419-1)/53093) 1380419 848752 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (848752:ZMod 1380419)≠1) (hx.symm.trans h)

private theorem primeValue2760839 : Nat.Prime 2760839 := by
  apply lucas_primality 2760839 (7:ZMod 2760839)
  · exact powViaMod 7 (2760839-1) 2760839 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 2760839-1=(2 * 1380419:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with (h | h)
    · have hq : r ∣ 2 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 7 ((2760839-1)/2) 2760839 2760838 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (2760838:ZMod 2760839)≠1) (hx.symm.trans h)
    · have hq : r ∣ 1380419 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue1380419).mp hq
      have hx := powViaMod 7 ((2760839-1)/1380419) 2760839 49 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (49:ZMod 2760839)≠1) (hx.symm.trans h)

private theorem primeValue176417 : Nat.Prime 176417 := by
  apply lucas_primality 176417 (3:ZMod 176417)
  · exact powViaMod 3 (176417-1) 176417 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 176417-1=(2^5 * 37 * 149:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with ((h | h) | h)
    · have hq : r ∣ 2 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 3 ((176417-1)/2) 176417 176416 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (176416:ZMod 176417)≠1) (hx.symm.trans h)
    · have hq : r ∣ 37 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue37).mp hq
      have hx := powViaMod 3 ((176417-1)/37) 176417 156034 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (156034:ZMod 176417)≠1) (hx.symm.trans h)
    · have hq : r ∣ 149 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue149).mp hq
      have hx := powViaMod 3 ((176417-1)/149) 176417 142332 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (142332:ZMod 176417)≠1) (hx.symm.trans h)

private theorem primeValue3528341 : Nat.Prime 3528341 := by
  apply lucas_primality 3528341 (3:ZMod 3528341)
  · exact powViaMod 3 (3528341-1) 3528341 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 3528341-1=(2^2 * 5 * 176417:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with ((h | h) | h)
    · have hq : r ∣ 2 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 3 ((3528341-1)/2) 3528341 3528340 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (3528340:ZMod 3528341)≠1) (hx.symm.trans h)
    · have hq : r ∣ 5 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue5).mp hq
      have hx := powViaMod 3 ((3528341-1)/5) 3528341 859824 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (859824:ZMod 3528341)≠1) (hx.symm.trans h)
    · have hq : r ∣ 176417 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue176417).mp hq
      have hx := powViaMod 3 ((3528341-1)/176417) 3528341 783493 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (783493:ZMod 3528341)≠1) (hx.symm.trans h)

private theorem primeValue12343 : Nat.Prime 12343 := by
  apply lucas_primality 12343 (7:ZMod 12343)
  · exact powViaMod 7 (12343-1) 12343 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 12343-1=(2 * 3 * 11^2 * 17:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with (((h | h) | h) | h)
    · have hq : r ∣ 2 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 7 ((12343-1)/2) 12343 12342 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (12342:ZMod 12343)≠1) (hx.symm.trans h)
    · have hq : r ∣ 3 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue3).mp hq
      have hx := powViaMod 7 ((12343-1)/3) 12343 3422 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (3422:ZMod 12343)≠1) (hx.symm.trans h)
    · have hq : r ∣ 11 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue11).mp hq
      have hx := powViaMod 7 ((12343-1)/11) 12343 10093 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (10093:ZMod 12343)≠1) (hx.symm.trans h)
    · have hq : r ∣ 17 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue17).mp hq
      have hx := powViaMod 7 ((12343-1)/17) 12343 3255 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (3255:ZMod 12343)≠1) (hx.symm.trans h)

private theorem primeValue3530099 : Nat.Prime 3530099 := by
  apply lucas_primality 3530099 (6:ZMod 3530099)
  · exact powViaMod 6 (3530099-1) 3530099 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 3530099-1=(2 * 11 * 13 * 12343:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with (((h | h) | h) | h)
    · have hq : r ∣ 2 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 6 ((3530099-1)/2) 3530099 3530098 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (3530098:ZMod 3530099)≠1) (hx.symm.trans h)
    · have hq : r ∣ 11 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue11).mp hq
      have hx := powViaMod 6 ((3530099-1)/11) 3530099 2198900 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (2198900:ZMod 3530099)≠1) (hx.symm.trans h)
    · have hq : r ∣ 13 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue13).mp hq
      have hx := powViaMod 6 ((3530099-1)/13) 3530099 2835857 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (2835857:ZMod 3530099)≠1) (hx.symm.trans h)
    · have hq : r ∣ 12343 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue12343).mp hq
      have hx := powViaMod 6 ((3530099-1)/12343) 3530099 339561 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (339561:ZMod 3530099)≠1) (hx.symm.trans h)

private theorem primeValue3657691 : Nat.Prime 3657691 := by
  apply lucas_primality 3657691 (3:ZMod 3657691)
  · exact powViaMod 3 (3657691-1) 3657691 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 3657691-1=(2 * 3^3 * 5 * 19 * 23 * 31:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with (((((h | h) | h) | h) | h) | h)
    · have hq : r ∣ 2 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 3 ((3657691-1)/2) 3657691 3657690 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (3657690:ZMod 3657691)≠1) (hx.symm.trans h)
    · have hq : r ∣ 3 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue3).mp hq
      have hx := powViaMod 3 ((3657691-1)/3) 3657691 444233 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (444233:ZMod 3657691)≠1) (hx.symm.trans h)
    · have hq : r ∣ 5 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue5).mp hq
      have hx := powViaMod 3 ((3657691-1)/5) 3657691 829638 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (829638:ZMod 3657691)≠1) (hx.symm.trans h)
    · have hq : r ∣ 19 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue19).mp hq
      have hx := powViaMod 3 ((3657691-1)/19) 3657691 1509268 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (1509268:ZMod 3657691)≠1) (hx.symm.trans h)
    · have hq : r ∣ 23 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue23).mp hq
      have hx := powViaMod 3 ((3657691-1)/23) 3657691 1043457 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (1043457:ZMod 3657691)≠1) (hx.symm.trans h)
    · have hq : r ∣ 31 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue31).mp hq
      have hx := powViaMod 3 ((3657691-1)/31) 3657691 470863 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (470863:ZMod 3657691)≠1) (hx.symm.trans h)

private theorem primeValue23251 : Nat.Prime 23251 := by
  apply lucas_primality 23251 (2:ZMod 23251)
  · exact powViaMod 2 (23251-1) 23251 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 23251-1=(2 * 3 * 5^3 * 31:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with (((h | h) | h) | h)
    · have hq : r ∣ 2 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 2 ((23251-1)/2) 23251 23250 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (23250:ZMod 23251)≠1) (hx.symm.trans h)
    · have hq : r ∣ 3 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue3).mp hq
      have hx := powViaMod 2 ((23251-1)/3) 23251 18279 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (18279:ZMod 23251)≠1) (hx.symm.trans h)
    · have hq : r ∣ 5 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue5).mp hq
      have hx := powViaMod 2 ((23251-1)/5) 23251 16153 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (16153:ZMod 23251)≠1) (hx.symm.trans h)
    · have hq : r ∣ 31 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue31).mp hq
      have hx := powViaMod 2 ((23251-1)/31) 23251 22240 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (22240:ZMod 23251)≠1) (hx.symm.trans h)

private theorem primeValue3906169 : Nat.Prime 3906169 := by
  apply lucas_primality 3906169 (13:ZMod 3906169)
  · exact powViaMod 13 (3906169-1) 3906169 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 3906169-1=(2^3 * 3 * 7 * 23251:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with (((h | h) | h) | h)
    · have hq : r ∣ 2 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 13 ((3906169-1)/2) 3906169 3906168 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (3906168:ZMod 3906169)≠1) (hx.symm.trans h)
    · have hq : r ∣ 3 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue3).mp hq
      have hx := powViaMod 13 ((3906169-1)/3) 3906169 3320696 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (3320696:ZMod 3906169)≠1) (hx.symm.trans h)
    · have hq : r ∣ 7 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue7).mp hq
      have hx := powViaMod 13 ((3906169-1)/7) 3906169 2451953 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (2451953:ZMod 3906169)≠1) (hx.symm.trans h)
    · have hq : r ∣ 23251 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue23251).mp hq
      have hx := powViaMod 13 ((3906169-1)/23251) 3906169 351776 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (351776:ZMod 3906169)≠1) (hx.symm.trans h)

private theorem primeValue27901 : Nat.Prime 27901 := by
  apply lucas_primality 27901 (2:ZMod 27901)
  · exact powViaMod 2 (27901-1) 27901 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 27901-1=(2^2 * 3^2 * 5^2 * 31:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with (((h | h) | h) | h)
    · have hq : r ∣ 2 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 2 ((27901-1)/2) 27901 27900 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (27900:ZMod 27901)≠1) (hx.symm.trans h)
    · have hq : r ∣ 3 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue3).mp hq
      have hx := powViaMod 2 ((27901-1)/3) 27901 6933 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (6933:ZMod 27901)≠1) (hx.symm.trans h)
    · have hq : r ∣ 5 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue5).mp hq
      have hx := powViaMod 2 ((27901-1)/5) 27901 8771 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (8771:ZMod 27901)≠1) (hx.symm.trans h)
    · have hq : r ∣ 31 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue31).mp hq
      have hx := powViaMod 2 ((27901-1)/31) 27901 27522 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (27522:ZMod 27901)≠1) (hx.symm.trans h)

private theorem primeValue3961943 : Nat.Prime 3961943 := by
  apply lucas_primality 3961943 (5:ZMod 3961943)
  · exact powViaMod 5 (3961943-1) 3961943 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 3961943-1=(2 * 71 * 27901:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with ((h | h) | h)
    · have hq : r ∣ 2 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 5 ((3961943-1)/2) 3961943 3961942 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (3961942:ZMod 3961943)≠1) (hx.symm.trans h)
    · have hq : r ∣ 71 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue71).mp hq
      have hx := powViaMod 5 ((3961943-1)/71) 3961943 1009155 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (1009155:ZMod 3961943)≠1) (hx.symm.trans h)
    · have hq : r ∣ 27901 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue27901).mp hq
      have hx := powViaMod 5 ((3961943-1)/27901) 3961943 640438 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (640438:ZMod 3961943)≠1) (hx.symm.trans h)

private theorem primeValue64223 : Nat.Prime 64223 := by
  apply lucas_primality 64223 (5:ZMod 64223)
  · exact powViaMod 5 (64223-1) 64223 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 64223-1=(2 * 163 * 197:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with ((h | h) | h)
    · have hq : r ∣ 2 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 5 ((64223-1)/2) 64223 64222 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (64222:ZMod 64223)≠1) (hx.symm.trans h)
    · have hq : r ∣ 163 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue163).mp hq
      have hx := powViaMod 5 ((64223-1)/163) 64223 60257 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (60257:ZMod 64223)≠1) (hx.symm.trans h)
    · have hq : r ∣ 197 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue197).mp hq
      have hx := powViaMod 5 ((64223-1)/197) 64223 29156 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (29156:ZMod 64223)≠1) (hx.symm.trans h)

private theorem primeValue3981827 : Nat.Prime 3981827 := by
  apply lucas_primality 3981827 (2:ZMod 3981827)
  · exact powViaMod 2 (3981827-1) 3981827 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 3981827-1=(2 * 31 * 64223:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with ((h | h) | h)
    · have hq : r ∣ 2 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 2 ((3981827-1)/2) 3981827 3981826 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (3981826:ZMod 3981827)≠1) (hx.symm.trans h)
    · have hq : r ∣ 31 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue31).mp hq
      have hx := powViaMod 2 ((3981827-1)/31) 3981827 2313297 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (2313297:ZMod 3981827)≠1) (hx.symm.trans h)
    · have hq : r ∣ 64223 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue64223).mp hq
      have hx := powViaMod 2 ((3981827-1)/64223) 3981827 1144332 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (1144332:ZMod 3981827)≠1) (hx.symm.trans h)

private theorem primeValue17911 : Nat.Prime 17911 := by
  apply lucas_primality 17911 (3:ZMod 17911)
  · exact powViaMod 3 (17911-1) 17911 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 17911-1=(2 * 3^2 * 5 * 199:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with (((h | h) | h) | h)
    · have hq : r ∣ 2 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 3 ((17911-1)/2) 17911 17910 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (17910:ZMod 17911)≠1) (hx.symm.trans h)
    · have hq : r ∣ 3 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue3).mp hq
      have hx := powViaMod 3 ((17911-1)/3) 17911 12862 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (12862:ZMod 17911)≠1) (hx.symm.trans h)
    · have hq : r ∣ 5 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue5).mp hq
      have hx := powViaMod 3 ((17911-1)/5) 17911 6713 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (6713:ZMod 17911)≠1) (hx.symm.trans h)
    · have hq : r ∣ 199 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue199).mp hq
      have hx := powViaMod 3 ((17911-1)/199) 17911 2791 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (2791:ZMod 17911)≠1) (hx.symm.trans h)

private theorem primeValue179111 : Nat.Prime 179111 := by
  apply lucas_primality 179111 (7:ZMod 179111)
  · exact powViaMod 7 (179111-1) 179111 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 179111-1=(2 * 5 * 17911:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with ((h | h) | h)
    · have hq : r ∣ 2 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 7 ((179111-1)/2) 179111 179110 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (179110:ZMod 179111)≠1) (hx.symm.trans h)
    · have hq : r ∣ 5 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue5).mp hq
      have hx := powViaMod 7 ((179111-1)/5) 179111 124407 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (124407:ZMod 179111)≠1) (hx.symm.trans h)
    · have hq : r ∣ 17911 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue17911).mp hq
      have hx := powViaMod 7 ((179111-1)/17911) 179111 17202 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (17202:ZMod 179111)≠1) (hx.symm.trans h)

private theorem primeValue358223 : Nat.Prime 358223 := by
  apply lucas_primality 358223 (5:ZMod 358223)
  · exact powViaMod 5 (358223-1) 358223 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 358223-1=(2 * 179111:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with (h | h)
    · have hq : r ∣ 2 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 5 ((358223-1)/2) 358223 358222 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (358222:ZMod 358223)≠1) (hx.symm.trans h)
    · have hq : r ∣ 179111 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue179111).mp hq
      have hx := powViaMod 5 ((358223-1)/179111) 358223 25 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (25:ZMod 358223)≠1) (hx.symm.trans h)

private theorem primeValue716447 : Nat.Prime 716447 := by
  apply lucas_primality 716447 (5:ZMod 716447)
  · exact powViaMod 5 (716447-1) 716447 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 716447-1=(2 * 358223:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with (h | h)
    · have hq : r ∣ 2 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 5 ((716447-1)/2) 716447 716446 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (716446:ZMod 716447)≠1) (hx.symm.trans h)
    · have hq : r ∣ 358223 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue358223).mp hq
      have hx := powViaMod 5 ((716447-1)/358223) 716447 25 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (25:ZMod 716447)≠1) (hx.symm.trans h)

private theorem primeValue4298683 : Nat.Prime 4298683 := by
  apply lucas_primality 4298683 (5:ZMod 4298683)
  · exact powViaMod 5 (4298683-1) 4298683 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 4298683-1=(2 * 3 * 716447:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with ((h | h) | h)
    · have hq : r ∣ 2 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 5 ((4298683-1)/2) 4298683 4298682 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (4298682:ZMod 4298683)≠1) (hx.symm.trans h)
    · have hq : r ∣ 3 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue3).mp hq
      have hx := powViaMod 5 ((4298683-1)/3) 4298683 2820898 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (2820898:ZMod 4298683)≠1) (hx.symm.trans h)
    · have hq : r ∣ 716447 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue716447).mp hq
      have hx := powViaMod 5 ((4298683-1)/716447) 4298683 15625 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (15625:ZMod 4298683)≠1) (hx.symm.trans h)

private theorem primeValue6211 : Nat.Prime 6211 := by norm_num

private theorem primeValue5403571 : Nat.Prime 5403571 := by
  apply lucas_primality 5403571 (10:ZMod 5403571)
  · exact powViaMod 10 (5403571-1) 5403571 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 5403571-1=(2 * 3 * 5 * 29 * 6211:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with ((((h | h) | h) | h) | h)
    · have hq : r ∣ 2 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 10 ((5403571-1)/2) 5403571 5403570 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (5403570:ZMod 5403571)≠1) (hx.symm.trans h)
    · have hq : r ∣ 3 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue3).mp hq
      have hx := powViaMod 10 ((5403571-1)/3) 5403571 3697302 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (3697302:ZMod 5403571)≠1) (hx.symm.trans h)
    · have hq : r ∣ 5 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue5).mp hq
      have hx := powViaMod 10 ((5403571-1)/5) 5403571 2429871 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (2429871:ZMod 5403571)≠1) (hx.symm.trans h)
    · have hq : r ∣ 29 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue29).mp hq
      have hx := powViaMod 10 ((5403571-1)/29) 5403571 1690336 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (1690336:ZMod 5403571)≠1) (hx.symm.trans h)
    · have hq : r ∣ 6211 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue6211).mp hq
      have hx := powViaMod 10 ((5403571-1)/6211) 5403571 4025306 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (4025306:ZMod 5403571)≠1) (hx.symm.trans h)

private theorem primeValue4421 : Nat.Prime 4421 := by norm_num

private theorem primeValue5490883 : Nat.Prime 5490883 := by
  apply lucas_primality 5490883 (5:ZMod 5490883)
  · exact powViaMod 5 (5490883-1) 5490883 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 5490883-1=(2 * 3^3 * 23 * 4421:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with (((h | h) | h) | h)
    · have hq : r ∣ 2 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 5 ((5490883-1)/2) 5490883 5490882 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (5490882:ZMod 5490883)≠1) (hx.symm.trans h)
    · have hq : r ∣ 3 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue3).mp hq
      have hx := powViaMod 5 ((5490883-1)/3) 5490883 5189329 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (5189329:ZMod 5490883)≠1) (hx.symm.trans h)
    · have hq : r ∣ 23 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue23).mp hq
      have hx := powViaMod 5 ((5490883-1)/23) 5490883 2400078 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (2400078:ZMod 5490883)≠1) (hx.symm.trans h)
    · have hq : r ∣ 4421 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue4421).mp hq
      have hx := powViaMod 5 ((5490883-1)/4421) 5490883 1506707 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (1506707:ZMod 5490883)≠1) (hx.symm.trans h)

private theorem primeValue21001 : Nat.Prime 21001 := by
  apply lucas_primality 21001 (11:ZMod 21001)
  · exact powViaMod 11 (21001-1) 21001 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 21001-1=(2^3 * 3 * 5^3 * 7:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with (((h | h) | h) | h)
    · have hq : r ∣ 2 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 11 ((21001-1)/2) 21001 21000 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (21000:ZMod 21001)≠1) (hx.symm.trans h)
    · have hq : r ∣ 3 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue3).mp hq
      have hx := powViaMod 11 ((21001-1)/3) 21001 7174 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (7174:ZMod 21001)≠1) (hx.symm.trans h)
    · have hq : r ∣ 5 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue5).mp hq
      have hx := powViaMod 11 ((21001-1)/5) 21001 13767 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (13767:ZMod 21001)≠1) (hx.symm.trans h)
    · have hq : r ∣ 7 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue7).mp hq
      have hx := powViaMod 11 ((21001-1)/7) 21001 9369 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (9369:ZMod 21001)≠1) (hx.symm.trans h)

private theorem primeValue210011 : Nat.Prime 210011 := by
  apply lucas_primality 210011 (2:ZMod 210011)
  · exact powViaMod 2 (210011-1) 210011 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 210011-1=(2 * 5 * 21001:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with ((h | h) | h)
    · have hq : r ∣ 2 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 2 ((210011-1)/2) 210011 210010 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (210010:ZMod 210011)≠1) (hx.symm.trans h)
    · have hq : r ∣ 5 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue5).mp hq
      have hx := powViaMod 2 ((210011-1)/5) 210011 45925 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (45925:ZMod 210011)≠1) (hx.symm.trans h)
    · have hq : r ∣ 21001 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue21001).mp hq
      have hx := powViaMod 2 ((210011-1)/21001) 210011 1024 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (1024:ZMod 210011)≠1) (hx.symm.trans h)

private theorem primeValue6720353 : Nat.Prime 6720353 := by
  apply lucas_primality 6720353 (3:ZMod 6720353)
  · exact powViaMod 3 (6720353-1) 6720353 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 6720353-1=(2^5 * 210011:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with (h | h)
    · have hq : r ∣ 2 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 3 ((6720353-1)/2) 6720353 6720352 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (6720352:ZMod 6720353)≠1) (hx.symm.trans h)
    · have hq : r ∣ 210011 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue210011).mp hq
      have hx := powViaMod 3 ((6720353-1)/210011) 6720353 5015690 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (5015690:ZMod 6720353)≠1) (hx.symm.trans h)

private theorem primeValue1031 : Nat.Prime 1031 := by norm_num

private theorem primeValue7691261 : Nat.Prime 7691261 := by
  apply lucas_primality 7691261 (2:ZMod 7691261)
  · exact powViaMod 2 (7691261-1) 7691261 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 7691261-1=(2^2 * 5 * 373 * 1031:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with (((h | h) | h) | h)
    · have hq : r ∣ 2 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 2 ((7691261-1)/2) 7691261 7691260 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (7691260:ZMod 7691261)≠1) (hx.symm.trans h)
    · have hq : r ∣ 5 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue5).mp hq
      have hx := powViaMod 2 ((7691261-1)/5) 7691261 3488273 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (3488273:ZMod 7691261)≠1) (hx.symm.trans h)
    · have hq : r ∣ 373 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue373).mp hq
      have hx := powViaMod 2 ((7691261-1)/373) 7691261 1591759 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (1591759:ZMod 7691261)≠1) (hx.symm.trans h)
    · have hq : r ∣ 1031 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue1031).mp hq
      have hx := powViaMod 2 ((7691261-1)/1031) 7691261 5257980 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (5257980:ZMod 7691261)≠1) (hx.symm.trans h)

private theorem primeValue181 : Nat.Prime 181 := by norm_num

private theorem primeValue3119 : Nat.Prime 3119 := by norm_num

private theorem primeValue10161703 : Nat.Prime 10161703 := by
  apply lucas_primality 10161703 (13:ZMod 10161703)
  · exact powViaMod 13 (10161703-1) 10161703 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 10161703-1=(2 * 3^2 * 181 * 3119:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with (((h | h) | h) | h)
    · have hq : r ∣ 2 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 13 ((10161703-1)/2) 10161703 10161702 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (10161702:ZMod 10161703)≠1) (hx.symm.trans h)
    · have hq : r ∣ 3 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue3).mp hq
      have hx := powViaMod 13 ((10161703-1)/3) 10161703 8442711 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (8442711:ZMod 10161703)≠1) (hx.symm.trans h)
    · have hq : r ∣ 181 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue181).mp hq
      have hx := powViaMod 13 ((10161703-1)/181) 10161703 3211237 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (3211237:ZMod 10161703)≠1) (hx.symm.trans h)
    · have hq : r ∣ 3119 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue3119).mp hq
      have hx := powViaMod 13 ((10161703-1)/3119) 10161703 9197968 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (9197968:ZMod 10161703)≠1) (hx.symm.trans h)

private theorem primeValue40153 : Nat.Prime 40153 := by
  apply lucas_primality 40153 (5:ZMod 40153)
  · exact powViaMod 5 (40153-1) 40153 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 40153-1=(2^3 * 3 * 7 * 239:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with (((h | h) | h) | h)
    · have hq : r ∣ 2 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 5 ((40153-1)/2) 40153 40152 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (40152:ZMod 40153)≠1) (hx.symm.trans h)
    · have hq : r ∣ 3 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue3).mp hq
      have hx := powViaMod 5 ((40153-1)/3) 40153 3476 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (3476:ZMod 40153)≠1) (hx.symm.trans h)
    · have hq : r ∣ 7 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue7).mp hq
      have hx := powViaMod 5 ((40153-1)/7) 40153 27094 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (27094:ZMod 40153)≠1) (hx.symm.trans h)
    · have hq : r ∣ 239 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue239).mp hq
      have hx := powViaMod 5 ((40153-1)/239) 40153 26416 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (26416:ZMod 40153)≠1) (hx.symm.trans h)

private theorem primeValue10600393 : Nat.Prime 10600393 := by
  apply lucas_primality 10600393 (5:ZMod 10600393)
  · exact powViaMod 5 (10600393-1) 10600393 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 10600393-1=(2^3 * 3 * 11 * 40153:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with (((h | h) | h) | h)
    · have hq : r ∣ 2 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 5 ((10600393-1)/2) 10600393 10600392 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (10600392:ZMod 10600393)≠1) (hx.symm.trans h)
    · have hq : r ∣ 3 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue3).mp hq
      have hx := powViaMod 5 ((10600393-1)/3) 10600393 3136065 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (3136065:ZMod 10600393)≠1) (hx.symm.trans h)
    · have hq : r ∣ 11 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue11).mp hq
      have hx := powViaMod 5 ((10600393-1)/11) 10600393 2205760 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (2205760:ZMod 10600393)≠1) (hx.symm.trans h)
    · have hq : r ∣ 40153 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue40153).mp hq
      have hx := powViaMod 5 ((10600393-1)/40153) 10600393 9025141 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (9025141:ZMod 10600393)≠1) (hx.symm.trans h)

private theorem primeValue1531 : Nat.Prime 1531 := by norm_num

private theorem primeValue11390641 : Nat.Prime 11390641 := by
  apply lucas_primality 11390641 (7:ZMod 11390641)
  · exact powViaMod 7 (11390641-1) 11390641 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 11390641-1=(2^4 * 3 * 5 * 31 * 1531:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with ((((h | h) | h) | h) | h)
    · have hq : r ∣ 2 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 7 ((11390641-1)/2) 11390641 11390640 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (11390640:ZMod 11390641)≠1) (hx.symm.trans h)
    · have hq : r ∣ 3 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue3).mp hq
      have hx := powViaMod 7 ((11390641-1)/3) 11390641 9598991 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (9598991:ZMod 11390641)≠1) (hx.symm.trans h)
    · have hq : r ∣ 5 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue5).mp hq
      have hx := powViaMod 7 ((11390641-1)/5) 11390641 8867071 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (8867071:ZMod 11390641)≠1) (hx.symm.trans h)
    · have hq : r ∣ 31 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue31).mp hq
      have hx := powViaMod 7 ((11390641-1)/31) 11390641 7071047 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (7071047:ZMod 11390641)≠1) (hx.symm.trans h)
    · have hq : r ∣ 1531 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue1531).mp hq
      have hx := powViaMod 7 ((11390641-1)/1531) 11390641 6146391 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (6146391:ZMod 11390641)≠1) (hx.symm.trans h)

private theorem primeValue135851 : Nat.Prime 135851 := by
  apply lucas_primality 135851 (2:ZMod 135851)
  · exact powViaMod 2 (135851-1) 135851 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 135851-1=(2 * 5^2 * 11 * 13 * 19:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with ((((h | h) | h) | h) | h)
    · have hq : r ∣ 2 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 2 ((135851-1)/2) 135851 135850 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (135850:ZMod 135851)≠1) (hx.symm.trans h)
    · have hq : r ∣ 5 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue5).mp hq
      have hx := powViaMod 2 ((135851-1)/5) 135851 87703 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (87703:ZMod 135851)≠1) (hx.symm.trans h)
    · have hq : r ∣ 11 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue11).mp hq
      have hx := powViaMod 2 ((135851-1)/11) 135851 57728 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (57728:ZMod 135851)≠1) (hx.symm.trans h)
    · have hq : r ∣ 13 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue13).mp hq
      have hx := powViaMod 2 ((135851-1)/13) 135851 26081 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (26081:ZMod 135851)≠1) (hx.symm.trans h)
    · have hq : r ∣ 19 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue19).mp hq
      have hx := powViaMod 2 ((135851-1)/19) 135851 51119 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (51119:ZMod 135851)≠1) (hx.symm.trans h)

private theorem primeValue271703 : Nat.Prime 271703 := by
  apply lucas_primality 271703 (5:ZMod 271703)
  · exact powViaMod 5 (271703-1) 271703 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 271703-1=(2 * 135851:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with (h | h)
    · have hq : r ∣ 2 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 5 ((271703-1)/2) 271703 271702 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (271702:ZMod 271703)≠1) (hx.symm.trans h)
    · have hq : r ∣ 135851 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue135851).mp hq
      have hx := powViaMod 5 ((271703-1)/135851) 271703 25 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (25:ZMod 271703)≠1) (hx.symm.trans h)

private theorem primeValue14671963 : Nat.Prime 14671963 := by
  apply lucas_primality 14671963 (3:ZMod 14671963)
  · exact powViaMod 3 (14671963-1) 14671963 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 14671963-1=(2 * 3^3 * 271703:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with ((h | h) | h)
    · have hq : r ∣ 2 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 3 ((14671963-1)/2) 14671963 14671962 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (14671962:ZMod 14671963)≠1) (hx.symm.trans h)
    · have hq : r ∣ 3 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue3).mp hq
      have hx := powViaMod 3 ((14671963-1)/3) 14671963 8344637 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (8344637:ZMod 14671963)≠1) (hx.symm.trans h)
    · have hq : r ∣ 271703 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue271703).mp hq
      have hx := powViaMod 3 ((14671963-1)/271703) 14671963 4575336 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (4575336:ZMod 14671963)≠1) (hx.symm.trans h)

private theorem primeValue2371 : Nat.Prime 2371 := by norm_num

private theorem primeValue15364081 : Nat.Prime 15364081 := by
  apply lucas_primality 15364081 (11:ZMod 15364081)
  · exact powViaMod 11 (15364081-1) 15364081 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 15364081-1=(2^4 * 3^4 * 5 * 2371:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with (((h | h) | h) | h)
    · have hq : r ∣ 2 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 11 ((15364081-1)/2) 15364081 15364080 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (15364080:ZMod 15364081)≠1) (hx.symm.trans h)
    · have hq : r ∣ 3 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue3).mp hq
      have hx := powViaMod 11 ((15364081-1)/3) 15364081 2481519 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (2481519:ZMod 15364081)≠1) (hx.symm.trans h)
    · have hq : r ∣ 5 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue5).mp hq
      have hx := powViaMod 11 ((15364081-1)/5) 15364081 4612067 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (4612067:ZMod 15364081)≠1) (hx.symm.trans h)
    · have hq : r ∣ 2371 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2371).mp hq
      have hx := powViaMod 11 ((15364081-1)/2371) 15364081 12565608 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (12565608:ZMod 15364081)≠1) (hx.symm.trans h)

private theorem primeValue4817 : Nat.Prime 4817 := by norm_num

private theorem primeValue15703421 : Nat.Prime 15703421 := by
  apply lucas_primality 15703421 (3:ZMod 15703421)
  · exact powViaMod 3 (15703421-1) 15703421 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 15703421-1=(2^2 * 5 * 163 * 4817:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with (((h | h) | h) | h)
    · have hq : r ∣ 2 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 3 ((15703421-1)/2) 15703421 15703420 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (15703420:ZMod 15703421)≠1) (hx.symm.trans h)
    · have hq : r ∣ 5 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue5).mp hq
      have hx := powViaMod 3 ((15703421-1)/5) 15703421 8877823 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (8877823:ZMod 15703421)≠1) (hx.symm.trans h)
    · have hq : r ∣ 163 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue163).mp hq
      have hx := powViaMod 3 ((15703421-1)/163) 15703421 1302190 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (1302190:ZMod 15703421)≠1) (hx.symm.trans h)
    · have hq : r ∣ 4817 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue4817).mp hq
      have hx := powViaMod 3 ((15703421-1)/4817) 15703421 3261520 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (3261520:ZMod 15703421)≠1) (hx.symm.trans h)

private theorem primeValue52457 : Nat.Prime 52457 := by
  apply lucas_primality 52457 (3:ZMod 52457)
  · exact powViaMod 3 (52457-1) 52457 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 52457-1=(2^3 * 79 * 83:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with ((h | h) | h)
    · have hq : r ∣ 2 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 3 ((52457-1)/2) 52457 52456 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (52456:ZMod 52457)≠1) (hx.symm.trans h)
    · have hq : r ∣ 79 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue79).mp hq
      have hx := powViaMod 3 ((52457-1)/79) 52457 9970 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (9970:ZMod 52457)≠1) (hx.symm.trans h)
    · have hq : r ∣ 83 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue83).mp hq
      have hx := powViaMod 3 ((52457-1)/83) 52457 42390 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (42390:ZMod 52457)≠1) (hx.symm.trans h)

private theorem primeValue15737101 : Nat.Prime 15737101 := by
  apply lucas_primality 15737101 (6:ZMod 15737101)
  · exact powViaMod 6 (15737101-1) 15737101 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 15737101-1=(2^2 * 3 * 5^2 * 52457:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with (((h | h) | h) | h)
    · have hq : r ∣ 2 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 6 ((15737101-1)/2) 15737101 15737100 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (15737100:ZMod 15737101)≠1) (hx.symm.trans h)
    · have hq : r ∣ 3 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue3).mp hq
      have hx := powViaMod 6 ((15737101-1)/3) 15737101 11803817 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (11803817:ZMod 15737101)≠1) (hx.symm.trans h)
    · have hq : r ∣ 5 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue5).mp hq
      have hx := powViaMod 6 ((15737101-1)/5) 15737101 9081116 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (9081116:ZMod 15737101)≠1) (hx.symm.trans h)
    · have hq : r ∣ 52457 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue52457).mp hq
      have hx := powViaMod 6 ((15737101-1)/52457) 15737101 14030657 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (14030657:ZMod 15737101)≠1) (hx.symm.trans h)

private theorem primeValue643 : Nat.Prime 643 := by norm_num

private theorem primeValue245627 : Nat.Prime 245627 := by
  apply lucas_primality 245627 (2:ZMod 245627)
  · exact powViaMod 2 (245627-1) 245627 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 245627-1=(2 * 191 * 643:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with ((h | h) | h)
    · have hq : r ∣ 2 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 2 ((245627-1)/2) 245627 245626 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (245626:ZMod 245627)≠1) (hx.symm.trans h)
    · have hq : r ∣ 191 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue191).mp hq
      have hx := powViaMod 2 ((245627-1)/191) 245627 21340 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (21340:ZMod 245627)≠1) (hx.symm.trans h)
    · have hq : r ∣ 643 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue643).mp hq
      have hx := powViaMod 2 ((245627-1)/643) 245627 78235 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (78235:ZMod 245627)≠1) (hx.symm.trans h)

private theorem primeValue16211383 : Nat.Prime 16211383 := by
  apply lucas_primality 16211383 (5:ZMod 16211383)
  · exact powViaMod 5 (16211383-1) 16211383 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 16211383-1=(2 * 3 * 11 * 245627:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with (((h | h) | h) | h)
    · have hq : r ∣ 2 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 5 ((16211383-1)/2) 16211383 16211382 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (16211382:ZMod 16211383)≠1) (hx.symm.trans h)
    · have hq : r ∣ 3 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue3).mp hq
      have hx := powViaMod 5 ((16211383-1)/3) 16211383 12842874 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (12842874:ZMod 16211383)≠1) (hx.symm.trans h)
    · have hq : r ∣ 11 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue11).mp hq
      have hx := powViaMod 5 ((16211383-1)/11) 16211383 13208889 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (13208889:ZMod 16211383)≠1) (hx.symm.trans h)
    · have hq : r ∣ 245627 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue245627).mp hq
      have hx := powViaMod 5 ((16211383-1)/245627) 16211383 15901659 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (15901659:ZMod 16211383)≠1) (hx.symm.trans h)

private theorem primeValue23929 : Nat.Prime 23929 := by
  apply lucas_primality 23929 (7:ZMod 23929)
  · exact powViaMod 7 (23929-1) 23929 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 23929-1=(2^3 * 3 * 997:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with ((h | h) | h)
    · have hq : r ∣ 2 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 7 ((23929-1)/2) 23929 23928 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (23928:ZMod 23929)≠1) (hx.symm.trans h)
    · have hq : r ∣ 3 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue3).mp hq
      have hx := powViaMod 7 ((23929-1)/3) 23929 2489 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (2489:ZMod 23929)≠1) (hx.symm.trans h)
    · have hq : r ∣ 997 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue997).mp hq
      have hx := powViaMod 7 ((23929-1)/997) 23929 20424 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (20424:ZMod 23929)≠1) (hx.symm.trans h)

private theorem primeValue17755319 : Nat.Prime 17755319 := by
  apply lucas_primality 17755319 (14:ZMod 17755319)
  · exact powViaMod 14 (17755319-1) 17755319 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 17755319-1=(2 * 7 * 53 * 23929:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with (((h | h) | h) | h)
    · have hq : r ∣ 2 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 14 ((17755319-1)/2) 17755319 17755318 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (17755318:ZMod 17755319)≠1) (hx.symm.trans h)
    · have hq : r ∣ 7 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue7).mp hq
      have hx := powViaMod 14 ((17755319-1)/7) 17755319 12432112 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (12432112:ZMod 17755319)≠1) (hx.symm.trans h)
    · have hq : r ∣ 53 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue53).mp hq
      have hx := powViaMod 14 ((17755319-1)/53) 17755319 11502583 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (11502583:ZMod 17755319)≠1) (hx.symm.trans h)
    · have hq : r ∣ 23929 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue23929).mp hq
      have hx := powViaMod 14 ((17755319-1)/23929) 17755319 9462001 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (9462001:ZMod 17755319)≠1) (hx.symm.trans h)

private theorem primeValue839 : Nat.Prime 839 := by norm_num

private theorem primeValue110749 : Nat.Prime 110749 := by
  apply lucas_primality 110749 (2:ZMod 110749)
  · exact powViaMod 2 (110749-1) 110749 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 110749-1=(2^2 * 3 * 11 * 839:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with (((h | h) | h) | h)
    · have hq : r ∣ 2 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 2 ((110749-1)/2) 110749 110748 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (110748:ZMod 110749)≠1) (hx.symm.trans h)
    · have hq : r ∣ 3 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue3).mp hq
      have hx := powViaMod 2 ((110749-1)/3) 110749 32001 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (32001:ZMod 110749)≠1) (hx.symm.trans h)
    · have hq : r ∣ 11 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue11).mp hq
      have hx := powViaMod 2 ((110749-1)/11) 110749 104194 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (104194:ZMod 110749)≠1) (hx.symm.trans h)
    · have hq : r ∣ 839 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue839).mp hq
      have hx := powViaMod 2 ((110749-1)/839) 110749 90117 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (90117:ZMod 110749)≠1) (hx.symm.trans h)

private theorem primeValue19048829 : Nat.Prime 19048829 := by
  apply lucas_primality 19048829 (2:ZMod 19048829)
  · exact powViaMod 2 (19048829-1) 19048829 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 19048829-1=(2^2 * 43 * 110749:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with ((h | h) | h)
    · have hq : r ∣ 2 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 2 ((19048829-1)/2) 19048829 19048828 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (19048828:ZMod 19048829)≠1) (hx.symm.trans h)
    · have hq : r ∣ 43 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue43).mp hq
      have hx := powViaMod 2 ((19048829-1)/43) 19048829 14831953 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (14831953:ZMod 19048829)≠1) (hx.symm.trans h)
    · have hq : r ∣ 110749 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue110749).mp hq
      have hx := powViaMod 2 ((19048829-1)/110749) 19048829 3598615 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (3598615:ZMod 19048829)≠1) (hx.symm.trans h)

private theorem primeValue24137587 : Nat.Prime 24137587 := by
  apply lucas_primality 24137587 (2:ZMod 24137587)
  · exact powViaMod 2 (24137587-1) 24137587 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 24137587-1=(2 * 3^2 * 11 * 17 * 71 * 101:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with (((((h | h) | h) | h) | h) | h)
    · have hq : r ∣ 2 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 2 ((24137587-1)/2) 24137587 24137586 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (24137586:ZMod 24137587)≠1) (hx.symm.trans h)
    · have hq : r ∣ 3 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue3).mp hq
      have hx := powViaMod 2 ((24137587-1)/3) 24137587 11385899 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (11385899:ZMod 24137587)≠1) (hx.symm.trans h)
    · have hq : r ∣ 11 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue11).mp hq
      have hx := powViaMod 2 ((24137587-1)/11) 24137587 4688149 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (4688149:ZMod 24137587)≠1) (hx.symm.trans h)
    · have hq : r ∣ 17 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue17).mp hq
      have hx := powViaMod 2 ((24137587-1)/17) 24137587 10083363 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (10083363:ZMod 24137587)≠1) (hx.symm.trans h)
    · have hq : r ∣ 71 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue71).mp hq
      have hx := powViaMod 2 ((24137587-1)/71) 24137587 9826787 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (9826787:ZMod 24137587)≠1) (hx.symm.trans h)
    · have hq : r ∣ 101 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue101).mp hq
      have hx := powViaMod 2 ((24137587-1)/101) 24137587 22537260 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (22537260:ZMod 24137587)≠1) (hx.symm.trans h)

private theorem primeValue11117 : Nat.Prime 11117 := by
  apply lucas_primality 11117 (3:ZMod 11117)
  · exact powViaMod 3 (11117-1) 11117 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 11117-1=(2^2 * 7 * 397:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with ((h | h) | h)
    · have hq : r ∣ 2 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 3 ((11117-1)/2) 11117 11116 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (11116:ZMod 11117)≠1) (hx.symm.trans h)
    · have hq : r ∣ 7 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue7).mp hq
      have hx := powViaMod 3 ((11117-1)/7) 11117 6165 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (6165:ZMod 11117)≠1) (hx.symm.trans h)
    · have hq : r ∣ 397 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue397).mp hq
      have hx := powViaMod 3 ((11117-1)/397) 11117 10986 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (10986:ZMod 11117)≠1) (hx.symm.trans h)

private theorem primeValue27103247 : Nat.Prime 27103247 := by
  apply lucas_primality 27103247 (5:ZMod 27103247)
  · exact powViaMod 5 (27103247-1) 27103247 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 27103247-1=(2 * 23 * 53 * 11117:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with (((h | h) | h) | h)
    · have hq : r ∣ 2 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 5 ((27103247-1)/2) 27103247 27103246 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (27103246:ZMod 27103247)≠1) (hx.symm.trans h)
    · have hq : r ∣ 23 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue23).mp hq
      have hx := powViaMod 5 ((27103247-1)/23) 27103247 551183 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (551183:ZMod 27103247)≠1) (hx.symm.trans h)
    · have hq : r ∣ 53 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue53).mp hq
      have hx := powViaMod 5 ((27103247-1)/53) 27103247 5379210 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (5379210:ZMod 27103247)≠1) (hx.symm.trans h)
    · have hq : r ∣ 11117 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue11117).mp hq
      have hx := powViaMod 5 ((27103247-1)/11117) 27103247 19636633 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (19636633:ZMod 27103247)≠1) (hx.symm.trans h)

private theorem primeValue28358299 : Nat.Prime 28358299 := by
  apply lucas_primality 28358299 (10:ZMod 28358299)
  · exact powViaMod 10 (28358299-1) 28358299 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 28358299-1=(2 * 3^2 * 19 * 283 * 293:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with ((((h | h) | h) | h) | h)
    · have hq : r ∣ 2 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 10 ((28358299-1)/2) 28358299 28358298 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (28358298:ZMod 28358299)≠1) (hx.symm.trans h)
    · have hq : r ∣ 3 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue3).mp hq
      have hx := powViaMod 10 ((28358299-1)/3) 28358299 19047239 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (19047239:ZMod 28358299)≠1) (hx.symm.trans h)
    · have hq : r ∣ 19 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue19).mp hq
      have hx := powViaMod 10 ((28358299-1)/19) 28358299 24942266 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (24942266:ZMod 28358299)≠1) (hx.symm.trans h)
    · have hq : r ∣ 283 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue283).mp hq
      have hx := powViaMod 10 ((28358299-1)/283) 28358299 2841167 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (2841167:ZMod 28358299)≠1) (hx.symm.trans h)
    · have hq : r ∣ 293 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue293).mp hq
      have hx := powViaMod 10 ((28358299-1)/293) 28358299 11431369 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (11431369:ZMod 28358299)≠1) (hx.symm.trans h)

private theorem primeValue29639011 : Nat.Prime 29639011 := by
  apply lucas_primality 29639011 (3:ZMod 29639011)
  · exact powViaMod 3 (29639011-1) 29639011 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 29639011-1=(2 * 3 * 5 * 193 * 5119:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with ((((h | h) | h) | h) | h)
    · have hq : r ∣ 2 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 3 ((29639011-1)/2) 29639011 29639010 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (29639010:ZMod 29639011)≠1) (hx.symm.trans h)
    · have hq : r ∣ 3 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue3).mp hq
      have hx := powViaMod 3 ((29639011-1)/3) 29639011 12448493 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (12448493:ZMod 29639011)≠1) (hx.symm.trans h)
    · have hq : r ∣ 5 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue5).mp hq
      have hx := powViaMod 3 ((29639011-1)/5) 29639011 2615935 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (2615935:ZMod 29639011)≠1) (hx.symm.trans h)
    · have hq : r ∣ 193 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue193).mp hq
      have hx := powViaMod 3 ((29639011-1)/193) 29639011 10538361 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (10538361:ZMod 29639011)≠1) (hx.symm.trans h)
    · have hq : r ∣ 5119 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue5119).mp hq
      have hx := powViaMod 3 ((29639011-1)/5119) 29639011 19082477 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (19082477:ZMod 29639011)≠1) (hx.symm.trans h)

private theorem primeValue307 : Nat.Prime 307 := by norm_num

private theorem primeValue43793551 : Nat.Prime 43793551 := by
  apply lucas_primality 43793551 (3:ZMod 43793551)
  · exact powViaMod 3 (43793551-1) 43793551 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 43793551-1=(2 * 3^2 * 5^2 * 307 * 317:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with ((((h | h) | h) | h) | h)
    · have hq : r ∣ 2 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 3 ((43793551-1)/2) 43793551 43793550 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (43793550:ZMod 43793551)≠1) (hx.symm.trans h)
    · have hq : r ∣ 3 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue3).mp hq
      have hx := powViaMod 3 ((43793551-1)/3) 43793551 10637238 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (10637238:ZMod 43793551)≠1) (hx.symm.trans h)
    · have hq : r ∣ 5 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue5).mp hq
      have hx := powViaMod 3 ((43793551-1)/5) 43793551 12468747 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (12468747:ZMod 43793551)≠1) (hx.symm.trans h)
    · have hq : r ∣ 307 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue307).mp hq
      have hx := powViaMod 3 ((43793551-1)/307) 43793551 25448204 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (25448204:ZMod 43793551)≠1) (hx.symm.trans h)
    · have hq : r ∣ 317 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue317).mp hq
      have hx := powViaMod 3 ((43793551-1)/317) 43793551 3980235 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (3980235:ZMod 43793551)≠1) (hx.symm.trans h)

private theorem primeValue41729 : Nat.Prime 41729 := by
  apply lucas_primality 41729 (3:ZMod 41729)
  · exact powViaMod 3 (41729-1) 41729 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 41729-1=(2^8 * 163:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with (h | h)
    · have hq : r ∣ 2 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 3 ((41729-1)/2) 41729 41728 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (41728:ZMod 41729)≠1) (hx.symm.trans h)
    · have hq : r ∣ 163 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue163).mp hq
      have hx := powViaMod 3 ((41729-1)/163) 41729 11920 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (11920:ZMod 41729)≠1) (hx.symm.trans h)

private theorem primeValue47320687 : Nat.Prime 47320687 := by
  apply lucas_primality 47320687 (5:ZMod 47320687)
  · exact powViaMod 5 (47320687-1) 47320687 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 47320687-1=(2 * 3^4 * 7 * 41729:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with (((h | h) | h) | h)
    · have hq : r ∣ 2 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 5 ((47320687-1)/2) 47320687 47320686 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (47320686:ZMod 47320687)≠1) (hx.symm.trans h)
    · have hq : r ∣ 3 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue3).mp hq
      have hx := powViaMod 5 ((47320687-1)/3) 47320687 8219165 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (8219165:ZMod 47320687)≠1) (hx.symm.trans h)
    · have hq : r ∣ 7 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue7).mp hq
      have hx := powViaMod 5 ((47320687-1)/7) 47320687 8458872 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (8458872:ZMod 47320687)≠1) (hx.symm.trans h)
    · have hq : r ∣ 41729 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue41729).mp hq
      have hx := powViaMod 5 ((47320687-1)/41729) 47320687 3160212 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (3160212:ZMod 47320687)≠1) (hx.symm.trans h)

private theorem primeValue1873 : Nat.Prime 1873 := by norm_num

private theorem primeValue44953 : Nat.Prime 44953 := by
  apply lucas_primality 44953 (5:ZMod 44953)
  · exact powViaMod 5 (44953-1) 44953 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 44953-1=(2^3 * 3 * 1873:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with ((h | h) | h)
    · have hq : r ∣ 2 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 5 ((44953-1)/2) 44953 44952 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (44952:ZMod 44953)≠1) (hx.symm.trans h)
    · have hq : r ∣ 3 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue3).mp hq
      have hx := powViaMod 5 ((44953-1)/3) 44953 31850 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (31850:ZMod 44953)≠1) (hx.symm.trans h)
    · have hq : r ∣ 1873 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue1873).mp hq
      have hx := powViaMod 5 ((44953-1)/1873) 44953 13723 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (13723:ZMod 44953)≠1) (hx.symm.trans h)

private theorem primeValue179813 : Nat.Prime 179813 := by
  apply lucas_primality 179813 (2:ZMod 179813)
  · exact powViaMod 2 (179813-1) 179813 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 179813-1=(2^2 * 44953:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with (h | h)
    · have hq : r ∣ 2 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 2 ((179813-1)/2) 179813 179812 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (179812:ZMod 179813)≠1) (hx.symm.trans h)
    · have hq : r ∣ 44953 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue44953).mp hq
      have hx := powViaMod 2 ((179813-1)/44953) 179813 16 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (16:ZMod 179813)≠1) (hx.symm.trans h)

private theorem primeValue59338291 : Nat.Prime 59338291 := by
  apply lucas_primality 59338291 (2:ZMod 59338291)
  · exact powViaMod 2 (59338291-1) 59338291 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 59338291-1=(2 * 3 * 5 * 11 * 179813:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with ((((h | h) | h) | h) | h)
    · have hq : r ∣ 2 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 2 ((59338291-1)/2) 59338291 59338290 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (59338290:ZMod 59338291)≠1) (hx.symm.trans h)
    · have hq : r ∣ 3 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue3).mp hq
      have hx := powViaMod 2 ((59338291-1)/3) 59338291 18732518 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (18732518:ZMod 59338291)≠1) (hx.symm.trans h)
    · have hq : r ∣ 5 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue5).mp hq
      have hx := powViaMod 2 ((59338291-1)/5) 59338291 30968644 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (30968644:ZMod 59338291)≠1) (hx.symm.trans h)
    · have hq : r ∣ 11 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue11).mp hq
      have hx := powViaMod 2 ((59338291-1)/11) 59338291 9378685 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (9378685:ZMod 59338291)≠1) (hx.symm.trans h)
    · have hq : r ∣ 179813 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue179813).mp hq
      have hx := powViaMod 2 ((59338291-1)/179813) 59338291 58320358 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (58320358:ZMod 59338291)≠1) (hx.symm.trans h)

private theorem primeValue313 : Nat.Prime 313 := by norm_num

private theorem primeValue919 : Nat.Prime 919 := by norm_num

private theorem primeValue61556459 : Nat.Prime 61556459 := by
  apply lucas_primality 61556459 (2:ZMod 61556459)
  · exact powViaMod 2 (61556459-1) 61556459 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 61556459-1=(2 * 107 * 313 * 919:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with (((h | h) | h) | h)
    · have hq : r ∣ 2 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 2 ((61556459-1)/2) 61556459 61556458 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (61556458:ZMod 61556459)≠1) (hx.symm.trans h)
    · have hq : r ∣ 107 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue107).mp hq
      have hx := powViaMod 2 ((61556459-1)/107) 61556459 48385865 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (48385865:ZMod 61556459)≠1) (hx.symm.trans h)
    · have hq : r ∣ 313 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue313).mp hq
      have hx := powViaMod 2 ((61556459-1)/313) 61556459 24616786 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (24616786:ZMod 61556459)≠1) (hx.symm.trans h)
    · have hq : r ∣ 919 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue919).mp hq
      have hx := powViaMod 2 ((61556459-1)/919) 61556459 1256145 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (1256145:ZMod 61556459)≠1) (hx.symm.trans h)

private theorem primeValue1759 : Nat.Prime 1759 := by norm_num

private theorem primeValue83249953 : Nat.Prime 83249953 := by
  apply lucas_primality 83249953 (5:ZMod 83249953)
  · exact powViaMod 5 (83249953-1) 83249953 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 83249953-1=(2^5 * 3 * 17 * 29 * 1759:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with ((((h | h) | h) | h) | h)
    · have hq : r ∣ 2 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 5 ((83249953-1)/2) 83249953 83249952 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (83249952:ZMod 83249953)≠1) (hx.symm.trans h)
    · have hq : r ∣ 3 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue3).mp hq
      have hx := powViaMod 5 ((83249953-1)/3) 83249953 21742851 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (21742851:ZMod 83249953)≠1) (hx.symm.trans h)
    · have hq : r ∣ 17 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue17).mp hq
      have hx := powViaMod 5 ((83249953-1)/17) 83249953 35000007 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (35000007:ZMod 83249953)≠1) (hx.symm.trans h)
    · have hq : r ∣ 29 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue29).mp hq
      have hx := powViaMod 5 ((83249953-1)/29) 83249953 30690635 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (30690635:ZMod 83249953)≠1) (hx.symm.trans h)
    · have hq : r ∣ 1759 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue1759).mp hq
      have hx := powViaMod 5 ((83249953-1)/1759) 83249953 58318346 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (58318346:ZMod 83249953)≠1) (hx.symm.trans h)

private theorem primeValue881 : Nat.Prime 881 := by norm_num

private theorem primeValue33479 : Nat.Prime 33479 := by
  apply lucas_primality 33479 (17:ZMod 33479)
  · exact powViaMod 17 (33479-1) 33479 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 33479-1=(2 * 19 * 881:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with ((h | h) | h)
    · have hq : r ∣ 2 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 17 ((33479-1)/2) 33479 33478 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (33478:ZMod 33479)≠1) (hx.symm.trans h)
    · have hq : r ∣ 19 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue19).mp hq
      have hx := powViaMod 17 ((33479-1)/19) 33479 26062 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (26062:ZMod 33479)≠1) (hx.symm.trans h)
    · have hq : r ∣ 881 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue881).mp hq
      have hx := powViaMod 17 ((33479-1)/881) 33479 15207 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (15207:ZMod 33479)≠1) (hx.symm.trans h)

private theorem primeValue103450111 : Nat.Prime 103450111 := by
  apply lucas_primality 103450111 (13:ZMod 103450111)
  · exact powViaMod 13 (103450111-1) 103450111 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 103450111-1=(2 * 3 * 5 * 103 * 33479:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with ((((h | h) | h) | h) | h)
    · have hq : r ∣ 2 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 13 ((103450111-1)/2) 103450111 103450110 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (103450110:ZMod 103450111)≠1) (hx.symm.trans h)
    · have hq : r ∣ 3 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue3).mp hq
      have hx := powViaMod 13 ((103450111-1)/3) 103450111 100692032 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (100692032:ZMod 103450111)≠1) (hx.symm.trans h)
    · have hq : r ∣ 5 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue5).mp hq
      have hx := powViaMod 13 ((103450111-1)/5) 103450111 23879406 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (23879406:ZMod 103450111)≠1) (hx.symm.trans h)
    · have hq : r ∣ 103 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue103).mp hq
      have hx := powViaMod 13 ((103450111-1)/103) 103450111 38387688 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (38387688:ZMod 103450111)≠1) (hx.symm.trans h)
    · have hq : r ∣ 33479 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue33479).mp hq
      have hx := powViaMod 13 ((103450111-1)/33479) 103450111 73453752 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (73453752:ZMod 103450111)≠1) (hx.symm.trans h)

private theorem primeValue89 : Nat.Prime 89 := by norm_num

private theorem primeValue305449 : Nat.Prime 305449 := by
  apply lucas_primality 305449 (17:ZMod 305449)
  · exact powViaMod 17 (305449-1) 305449 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 305449-1=(2^3 * 3 * 11 * 13 * 89:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with ((((h | h) | h) | h) | h)
    · have hq : r ∣ 2 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 17 ((305449-1)/2) 305449 305448 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (305448:ZMod 305449)≠1) (hx.symm.trans h)
    · have hq : r ∣ 3 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue3).mp hq
      have hx := powViaMod 17 ((305449-1)/3) 305449 287227 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (287227:ZMod 305449)≠1) (hx.symm.trans h)
    · have hq : r ∣ 11 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue11).mp hq
      have hx := powViaMod 17 ((305449-1)/11) 305449 7228 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (7228:ZMod 305449)≠1) (hx.symm.trans h)
    · have hq : r ∣ 13 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue13).mp hq
      have hx := powViaMod 17 ((305449-1)/13) 305449 160991 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (160991:ZMod 305449)≠1) (hx.symm.trans h)
    · have hq : r ∣ 89 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue89).mp hq
      have hx := powViaMod 17 ((305449-1)/89) 305449 231051 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (231051:ZMod 305449)≠1) (hx.symm.trans h)

private theorem primeValue133786663 : Nat.Prime 133786663 := by
  apply lucas_primality 133786663 (5:ZMod 133786663)
  · exact powViaMod 5 (133786663-1) 133786663 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 133786663-1=(2 * 3 * 73 * 305449:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with (((h | h) | h) | h)
    · have hq : r ∣ 2 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 5 ((133786663-1)/2) 133786663 133786662 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (133786662:ZMod 133786663)≠1) (hx.symm.trans h)
    · have hq : r ∣ 3 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue3).mp hq
      have hx := powViaMod 5 ((133786663-1)/3) 133786663 19964824 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (19964824:ZMod 133786663)≠1) (hx.symm.trans h)
    · have hq : r ∣ 73 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue73).mp hq
      have hx := powViaMod 5 ((133786663-1)/73) 133786663 36732786 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (36732786:ZMod 133786663)≠1) (hx.symm.trans h)
    · have hq : r ∣ 305449 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue305449).mp hq
      have hx := powViaMod 5 ((133786663-1)/305449) 133786663 48230046 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (48230046:ZMod 133786663)≠1) (hx.symm.trans h)

private theorem primeValue7499 : Nat.Prime 7499 := by norm_num

private theorem primeValue104987 : Nat.Prime 104987 := by
  apply lucas_primality 104987 (2:ZMod 104987)
  · exact powViaMod 2 (104987-1) 104987 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 104987-1=(2 * 7 * 7499:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with ((h | h) | h)
    · have hq : r ∣ 2 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 2 ((104987-1)/2) 104987 104986 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (104986:ZMod 104987)≠1) (hx.symm.trans h)
    · have hq : r ∣ 7 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue7).mp hq
      have hx := powViaMod 2 ((104987-1)/7) 104987 30626 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (30626:ZMod 104987)≠1) (hx.symm.trans h)
    · have hq : r ∣ 7499 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue7499).mp hq
      have hx := powViaMod 2 ((104987-1)/7499) 104987 16384 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (16384:ZMod 104987)≠1) (hx.symm.trans h)

private theorem primeValue160630111 : Nat.Prime 160630111 := by
  apply lucas_primality 160630111 (3:ZMod 160630111)
  · exact powViaMod 3 (160630111-1) 160630111 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 160630111-1=(2 * 3^2 * 5 * 17 * 104987:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with ((((h | h) | h) | h) | h)
    · have hq : r ∣ 2 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 3 ((160630111-1)/2) 160630111 160630110 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (160630110:ZMod 160630111)≠1) (hx.symm.trans h)
    · have hq : r ∣ 3 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue3).mp hq
      have hx := powViaMod 3 ((160630111-1)/3) 160630111 103891215 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (103891215:ZMod 160630111)≠1) (hx.symm.trans h)
    · have hq : r ∣ 5 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue5).mp hq
      have hx := powViaMod 3 ((160630111-1)/5) 160630111 149158680 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (149158680:ZMod 160630111)≠1) (hx.symm.trans h)
    · have hq : r ∣ 17 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue17).mp hq
      have hx := powViaMod 3 ((160630111-1)/17) 160630111 11224066 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (11224066:ZMod 160630111)≠1) (hx.symm.trans h)
    · have hq : r ∣ 104987 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue104987).mp hq
      have hx := powViaMod 3 ((160630111-1)/104987) 160630111 50758748 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (50758748:ZMod 160630111)≠1) (hx.symm.trans h)

private theorem primeValue523 : Nat.Prime 523 := by norm_num

private theorem primeValue195047621 : Nat.Prime 195047621 := by
  apply lucas_primality 195047621 (2:ZMod 195047621)
  · exact powViaMod 2 (195047621-1) 195047621 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 195047621-1=(2^2 * 5 * 29 * 523 * 643:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with ((((h | h) | h) | h) | h)
    · have hq : r ∣ 2 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 2 ((195047621-1)/2) 195047621 195047620 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (195047620:ZMod 195047621)≠1) (hx.symm.trans h)
    · have hq : r ∣ 5 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue5).mp hq
      have hx := powViaMod 2 ((195047621-1)/5) 195047621 82745056 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (82745056:ZMod 195047621)≠1) (hx.symm.trans h)
    · have hq : r ∣ 29 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue29).mp hq
      have hx := powViaMod 2 ((195047621-1)/29) 195047621 4508852 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (4508852:ZMod 195047621)≠1) (hx.symm.trans h)
    · have hq : r ∣ 523 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue523).mp hq
      have hx := powViaMod 2 ((195047621-1)/523) 195047621 193064967 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (193064967:ZMod 195047621)≠1) (hx.symm.trans h)
    · have hq : r ∣ 643 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue643).mp hq
      have hx := powViaMod 2 ((195047621-1)/643) 195047621 82513427 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (82513427:ZMod 195047621)≠1) (hx.symm.trans h)

private theorem primeValue3391 : Nat.Prime 3391 := by norm_num

private theorem primeValue20347 : Nat.Prime 20347 := by
  apply lucas_primality 20347 (3:ZMod 20347)
  · exact powViaMod 3 (20347-1) 20347 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 20347-1=(2 * 3 * 3391:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with ((h | h) | h)
    · have hq : r ∣ 2 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 3 ((20347-1)/2) 20347 20346 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (20346:ZMod 20347)≠1) (hx.symm.trans h)
    · have hq : r ∣ 3 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue3).mp hq
      have hx := powViaMod 3 ((20347-1)/3) 20347 19348 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (19348:ZMod 20347)≠1) (hx.symm.trans h)
    · have hq : r ∣ 3391 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue3391).mp hq
      have hx := powViaMod 3 ((20347-1)/3391) 20347 729 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (729:ZMod 20347)≠1) (hx.symm.trans h)

private theorem primeValue233990501 : Nat.Prime 233990501 := by
  apply lucas_primality 233990501 (3:ZMod 233990501)
  · exact powViaMod 3 (233990501-1) 233990501 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 233990501-1=(2^2 * 5^3 * 23 * 20347:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with (((h | h) | h) | h)
    · have hq : r ∣ 2 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 3 ((233990501-1)/2) 233990501 233990500 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (233990500:ZMod 233990501)≠1) (hx.symm.trans h)
    · have hq : r ∣ 5 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue5).mp hq
      have hx := powViaMod 3 ((233990501-1)/5) 233990501 21106859 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (21106859:ZMod 233990501)≠1) (hx.symm.trans h)
    · have hq : r ∣ 23 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue23).mp hq
      have hx := powViaMod 3 ((233990501-1)/23) 233990501 108630061 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (108630061:ZMod 233990501)≠1) (hx.symm.trans h)
    · have hq : r ∣ 20347 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue20347).mp hq
      have hx := powViaMod 3 ((233990501-1)/20347) 233990501 175572958 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (175572958:ZMod 233990501)≠1) (hx.symm.trans h)

private theorem primeValue151 : Nat.Prime 151 := by norm_num

private theorem primeValue49529 : Nat.Prime 49529 := by
  apply lucas_primality 49529 (3:ZMod 49529)
  · exact powViaMod 3 (49529-1) 49529 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 49529-1=(2^3 * 41 * 151:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with ((h | h) | h)
    · have hq : r ∣ 2 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 3 ((49529-1)/2) 49529 49528 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (49528:ZMod 49529)≠1) (hx.symm.trans h)
    · have hq : r ∣ 41 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue41).mp hq
      have hx := powViaMod 3 ((49529-1)/41) 49529 6047 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (6047:ZMod 49529)≠1) (hx.symm.trans h)
    · have hq : r ∣ 151 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue151).mp hq
      have hx := powViaMod 3 ((49529-1)/151) 49529 45490 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (45490:ZMod 49529)≠1) (hx.symm.trans h)

private theorem primeValue8618047 : Nat.Prime 8618047 := by
  apply lucas_primality 8618047 (3:ZMod 8618047)
  · exact powViaMod 3 (8618047-1) 8618047 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 8618047-1=(2 * 3 * 29 * 49529:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with (((h | h) | h) | h)
    · have hq : r ∣ 2 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 3 ((8618047-1)/2) 8618047 8618046 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (8618046:ZMod 8618047)≠1) (hx.symm.trans h)
    · have hq : r ∣ 3 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue3).mp hq
      have hx := powViaMod 3 ((8618047-1)/3) 8618047 6821939 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (6821939:ZMod 8618047)≠1) (hx.symm.trans h)
    · have hq : r ∣ 29 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue29).mp hq
      have hx := powViaMod 3 ((8618047-1)/29) 8618047 7874526 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (7874526:ZMod 8618047)≠1) (hx.symm.trans h)
    · have hq : r ∣ 49529 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue49529).mp hq
      have hx := powViaMod 3 ((8618047-1)/49529) 8618047 897155 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (897155:ZMod 8618047)≠1) (hx.symm.trans h)

private theorem primeValue258541411 : Nat.Prime 258541411 := by
  apply lucas_primality 258541411 (2:ZMod 258541411)
  · exact powViaMod 2 (258541411-1) 258541411 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 258541411-1=(2 * 3 * 5 * 8618047:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with (((h | h) | h) | h)
    · have hq : r ∣ 2 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 2 ((258541411-1)/2) 258541411 258541410 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (258541410:ZMod 258541411)≠1) (hx.symm.trans h)
    · have hq : r ∣ 3 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue3).mp hq
      have hx := powViaMod 2 ((258541411-1)/3) 258541411 53624237 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (53624237:ZMod 258541411)≠1) (hx.symm.trans h)
    · have hq : r ∣ 5 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue5).mp hq
      have hx := powViaMod 2 ((258541411-1)/5) 258541411 177821015 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (177821015:ZMod 258541411)≠1) (hx.symm.trans h)
    · have hq : r ∣ 8618047 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue8618047).mp hq
      have hx := powViaMod 2 ((258541411-1)/8618047) 258541411 39576180 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (39576180:ZMod 258541411)≠1) (hx.symm.trans h)

private theorem primeValue4093 : Nat.Prime 4093 := by norm_num

private theorem primeValue2504917 : Nat.Prime 2504917 := by
  apply lucas_primality 2504917 (2:ZMod 2504917)
  · exact powViaMod 2 (2504917-1) 2504917 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 2504917-1=(2^2 * 3^2 * 17 * 4093:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with (((h | h) | h) | h)
    · have hq : r ∣ 2 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 2 ((2504917-1)/2) 2504917 2504916 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (2504916:ZMod 2504917)≠1) (hx.symm.trans h)
    · have hq : r ∣ 3 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue3).mp hq
      have hx := powViaMod 2 ((2504917-1)/3) 2504917 2306928 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (2306928:ZMod 2504917)≠1) (hx.symm.trans h)
    · have hq : r ∣ 17 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue17).mp hq
      have hx := powViaMod 2 ((2504917-1)/17) 2504917 1438275 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (1438275:ZMod 2504917)≠1) (hx.symm.trans h)
    · have hq : r ∣ 4093 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue4093).mp hq
      have hx := powViaMod 2 ((2504917-1)/4093) 2504917 1434141 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (1434141:ZMod 2504917)≠1) (hx.symm.trans h)

private theorem primeValue265521203 : Nat.Prime 265521203 := by
  apply lucas_primality 265521203 (2:ZMod 265521203)
  · exact powViaMod 2 (265521203-1) 265521203 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 265521203-1=(2 * 53 * 2504917:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with ((h | h) | h)
    · have hq : r ∣ 2 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 2 ((265521203-1)/2) 265521203 265521202 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (265521202:ZMod 265521203)≠1) (hx.symm.trans h)
    · have hq : r ∣ 53 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue53).mp hq
      have hx := powViaMod 2 ((265521203-1)/53) 265521203 22878361 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (22878361:ZMod 265521203)≠1) (hx.symm.trans h)
    · have hq : r ∣ 2504917 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2504917).mp hq
      have hx := powViaMod 2 ((265521203-1)/2504917) 265521203 57593148 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (57593148:ZMod 265521203)≠1) (hx.symm.trans h)

private theorem primeValue929 : Nat.Prime 929 := by norm_num

private theorem primeValue3163 : Nat.Prime 3163 := by norm_num

private theorem primeValue18979 : Nat.Prime 18979 := by
  apply lucas_primality 18979 (2:ZMod 18979)
  · exact powViaMod 2 (18979-1) 18979 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 18979-1=(2 * 3 * 3163:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with ((h | h) | h)
    · have hq : r ∣ 2 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 2 ((18979-1)/2) 18979 18978 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (18978:ZMod 18979)≠1) (hx.symm.trans h)
    · have hq : r ∣ 3 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue3).mp hq
      have hx := powViaMod 2 ((18979-1)/3) 18979 600 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (600:ZMod 18979)≠1) (hx.symm.trans h)
    · have hq : r ∣ 3163 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue3163).mp hq
      have hx := powViaMod 2 ((18979-1)/3163) 18979 64 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (64:ZMod 18979)≠1) (hx.symm.trans h)

private theorem primeValue141051929 : Nat.Prime 141051929 := by
  apply lucas_primality 141051929 (3:ZMod 141051929)
  · exact powViaMod 3 (141051929-1) 141051929 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 141051929-1=(2^3 * 929 * 18979:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with ((h | h) | h)
    · have hq : r ∣ 2 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 3 ((141051929-1)/2) 141051929 141051928 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (141051928:ZMod 141051929)≠1) (hx.symm.trans h)
    · have hq : r ∣ 929 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue929).mp hq
      have hx := powViaMod 3 ((141051929-1)/929) 141051929 35322457 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (35322457:ZMod 141051929)≠1) (hx.symm.trans h)
    · have hq : r ∣ 18979 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue18979).mp hq
      have hx := powViaMod 3 ((141051929-1)/18979) 141051929 81563915 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (81563915:ZMod 141051929)≠1) (hx.symm.trans h)

private theorem primeValue282103859 : Nat.Prime 282103859 := by
  apply lucas_primality 282103859 (2:ZMod 282103859)
  · exact powViaMod 2 (282103859-1) 282103859 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 282103859-1=(2 * 141051929:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with (h | h)
    · have hq : r ∣ 2 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 2 ((282103859-1)/2) 282103859 282103858 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (282103858:ZMod 282103859)≠1) (hx.symm.trans h)
    · have hq : r ∣ 141051929 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue141051929).mp hq
      have hx := powViaMod 2 ((282103859-1)/141051929) 282103859 4 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (4:ZMod 282103859)≠1) (hx.symm.trans h)

private theorem primeValue677 : Nat.Prime 677 := by norm_num

private theorem primeValue18229 : Nat.Prime 18229 := by
  apply lucas_primality 18229 (2:ZMod 18229)
  · exact powViaMod 2 (18229-1) 18229 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 18229-1=(2^2 * 3 * 7^2 * 31:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with (((h | h) | h) | h)
    · have hq : r ∣ 2 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 2 ((18229-1)/2) 18229 18228 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (18228:ZMod 18229)≠1) (hx.symm.trans h)
    · have hq : r ∣ 3 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue3).mp hq
      have hx := powViaMod 2 ((18229-1)/3) 18229 3763 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (3763:ZMod 18229)≠1) (hx.symm.trans h)
    · have hq : r ∣ 7 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue7).mp hq
      have hx := powViaMod 2 ((18229-1)/7) 18229 7798 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (7798:ZMod 18229)≠1) (hx.symm.trans h)
    · have hq : r ∣ 31 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue31).mp hq
      have hx := powViaMod 2 ((18229-1)/31) 18229 6055 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (6055:ZMod 18229)≠1) (hx.symm.trans h)

private theorem primeValue296184793 : Nat.Prime 296184793 := by
  apply lucas_primality 296184793 (10:ZMod 296184793)
  · exact powViaMod 10 (296184793-1) 296184793 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 296184793-1=(2^3 * 3 * 677 * 18229:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with (((h | h) | h) | h)
    · have hq : r ∣ 2 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 10 ((296184793-1)/2) 296184793 296184792 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (296184792:ZMod 296184793)≠1) (hx.symm.trans h)
    · have hq : r ∣ 3 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue3).mp hq
      have hx := powViaMod 10 ((296184793-1)/3) 296184793 138115693 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (138115693:ZMod 296184793)≠1) (hx.symm.trans h)
    · have hq : r ∣ 677 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue677).mp hq
      have hx := powViaMod 10 ((296184793-1)/677) 296184793 243166138 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (243166138:ZMod 296184793)≠1) (hx.symm.trans h)
    · have hq : r ∣ 18229 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue18229).mp hq
      have hx := powViaMod 10 ((296184793-1)/18229) 296184793 185867039 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (185867039:ZMod 296184793)≠1) (hx.symm.trans h)

private theorem primeValue9661 : Nat.Prime 9661 := by norm_num

private theorem primeValue335719751 : Nat.Prime 335719751 := by
  apply lucas_primality 335719751 (11:ZMod 335719751)
  · exact powViaMod 11 (335719751-1) 335719751 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 335719751-1=(2 * 5^3 * 139 * 9661:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with (((h | h) | h) | h)
    · have hq : r ∣ 2 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 11 ((335719751-1)/2) 335719751 335719750 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (335719750:ZMod 335719751)≠1) (hx.symm.trans h)
    · have hq : r ∣ 5 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue5).mp hq
      have hx := powViaMod 11 ((335719751-1)/5) 335719751 254230916 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (254230916:ZMod 335719751)≠1) (hx.symm.trans h)
    · have hq : r ∣ 139 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue139).mp hq
      have hx := powViaMod 11 ((335719751-1)/139) 335719751 240679384 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (240679384:ZMod 335719751)≠1) (hx.symm.trans h)
    · have hq : r ∣ 9661 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue9661).mp hq
      have hx := powViaMod 11 ((335719751-1)/9661) 335719751 61442275 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (61442275:ZMod 335719751)≠1) (hx.symm.trans h)

private theorem primeValue827 : Nat.Prime 827 := by norm_num

private theorem primeValue371129483 : Nat.Prime 371129483 := by
  apply lucas_primality 371129483 (2:ZMod 371129483)
  · exact powViaMod 2 (371129483-1) 371129483 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 371129483-1=(2 * 17 * 67 * 197 * 827:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with ((((h | h) | h) | h) | h)
    · have hq : r ∣ 2 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 2 ((371129483-1)/2) 371129483 371129482 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (371129482:ZMod 371129483)≠1) (hx.symm.trans h)
    · have hq : r ∣ 17 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue17).mp hq
      have hx := powViaMod 2 ((371129483-1)/17) 371129483 233185632 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (233185632:ZMod 371129483)≠1) (hx.symm.trans h)
    · have hq : r ∣ 67 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue67).mp hq
      have hx := powViaMod 2 ((371129483-1)/67) 371129483 302731380 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (302731380:ZMod 371129483)≠1) (hx.symm.trans h)
    · have hq : r ∣ 197 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue197).mp hq
      have hx := powViaMod 2 ((371129483-1)/197) 371129483 125264085 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (125264085:ZMod 371129483)≠1) (hx.symm.trans h)
    · have hq : r ∣ 827 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue827).mp hq
      have hx := powViaMod 2 ((371129483-1)/827) 371129483 332600194 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (332600194:ZMod 371129483)≠1) (hx.symm.trans h)

private theorem primeValue32027 : Nat.Prime 32027 := by
  apply lucas_primality 32027 (2:ZMod 32027)
  · exact powViaMod 2 (32027-1) 32027 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 32027-1=(2 * 67 * 239:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with ((h | h) | h)
    · have hq : r ∣ 2 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 2 ((32027-1)/2) 32027 32026 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (32026:ZMod 32027)≠1) (hx.symm.trans h)
    · have hq : r ∣ 67 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue67).mp hq
      have hx := powViaMod 2 ((32027-1)/67) 32027 7157 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (7157:ZMod 32027)≠1) (hx.symm.trans h)
    · have hq : r ∣ 239 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue239).mp hq
      have hx := powViaMod 2 ((32027-1)/239) 32027 16937 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (16937:ZMod 32027)≠1) (hx.symm.trans h)

private theorem primeValue832703 : Nat.Prime 832703 := by
  apply lucas_primality 832703 (5:ZMod 832703)
  · exact powViaMod 5 (832703-1) 832703 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 832703-1=(2 * 13 * 32027:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with ((h | h) | h)
    · have hq : r ∣ 2 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 5 ((832703-1)/2) 832703 832702 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (832702:ZMod 832703)≠1) (hx.symm.trans h)
    · have hq : r ∣ 13 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue13).mp hq
      have hx := powViaMod 5 ((832703-1)/13) 832703 546451 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (546451:ZMod 832703)≠1) (hx.symm.trans h)
    · have hq : r ∣ 32027 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue32027).mp hq
      have hx := powViaMod 5 ((832703-1)/32027) 832703 130416 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (130416:ZMod 832703)≠1) (hx.symm.trans h)

private theorem primeValue411355283 : Nat.Prime 411355283 := by
  apply lucas_primality 411355283 (2:ZMod 411355283)
  · exact powViaMod 2 (411355283-1) 411355283 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 411355283-1=(2 * 13 * 19 * 832703:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with (((h | h) | h) | h)
    · have hq : r ∣ 2 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 2 ((411355283-1)/2) 411355283 411355282 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (411355282:ZMod 411355283)≠1) (hx.symm.trans h)
    · have hq : r ∣ 13 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue13).mp hq
      have hx := powViaMod 2 ((411355283-1)/13) 411355283 127043985 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (127043985:ZMod 411355283)≠1) (hx.symm.trans h)
    · have hq : r ∣ 19 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue19).mp hq
      have hx := powViaMod 2 ((411355283-1)/19) 411355283 150973880 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (150973880:ZMod 411355283)≠1) (hx.symm.trans h)
    · have hq : r ∣ 832703 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue832703).mp hq
      have hx := powViaMod 2 ((411355283-1)/832703) 411355283 34454237 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (34454237:ZMod 411355283)≠1) (hx.symm.trans h)

private theorem primeValue1429 : Nat.Prime 1429 := by norm_num

private theorem primeValue431889529 : Nat.Prime 431889529 := by
  apply lucas_primality 431889529 (17:ZMod 431889529)
  · exact powViaMod 17 (431889529-1) 431889529 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 431889529-1=(2^3 * 3 * 7^2 * 257 * 1429:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with ((((h | h) | h) | h) | h)
    · have hq : r ∣ 2 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 17 ((431889529-1)/2) 431889529 431889528 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (431889528:ZMod 431889529)≠1) (hx.symm.trans h)
    · have hq : r ∣ 3 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue3).mp hq
      have hx := powViaMod 17 ((431889529-1)/3) 431889529 375657226 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (375657226:ZMod 431889529)≠1) (hx.symm.trans h)
    · have hq : r ∣ 7 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue7).mp hq
      have hx := powViaMod 17 ((431889529-1)/7) 431889529 378214974 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (378214974:ZMod 431889529)≠1) (hx.symm.trans h)
    · have hq : r ∣ 257 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue257).mp hq
      have hx := powViaMod 17 ((431889529-1)/257) 431889529 200714984 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (200714984:ZMod 431889529)≠1) (hx.symm.trans h)
    · have hq : r ∣ 1429 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue1429).mp hq
      have hx := powViaMod 17 ((431889529-1)/1429) 431889529 351968413 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (351968413:ZMod 431889529)≠1) (hx.symm.trans h)

private theorem primeValue401 : Nat.Prime 401 := by norm_num

private theorem primeValue594823351 : Nat.Prime 594823351 := by
  apply lucas_primality 594823351 (3:ZMod 594823351)
  · exact powViaMod 3 (594823351-1) 594823351 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 594823351-1=(2 * 3 * 5^2 * 11 * 29 * 31 * 401:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with ((((((h | h) | h) | h) | h) | h) | h)
    · have hq : r ∣ 2 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 3 ((594823351-1)/2) 594823351 594823350 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (594823350:ZMod 594823351)≠1) (hx.symm.trans h)
    · have hq : r ∣ 3 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue3).mp hq
      have hx := powViaMod 3 ((594823351-1)/3) 594823351 97854533 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (97854533:ZMod 594823351)≠1) (hx.symm.trans h)
    · have hq : r ∣ 5 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue5).mp hq
      have hx := powViaMod 3 ((594823351-1)/5) 594823351 453428659 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (453428659:ZMod 594823351)≠1) (hx.symm.trans h)
    · have hq : r ∣ 11 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue11).mp hq
      have hx := powViaMod 3 ((594823351-1)/11) 594823351 316057562 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (316057562:ZMod 594823351)≠1) (hx.symm.trans h)
    · have hq : r ∣ 29 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue29).mp hq
      have hx := powViaMod 3 ((594823351-1)/29) 594823351 185790729 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (185790729:ZMod 594823351)≠1) (hx.symm.trans h)
    · have hq : r ∣ 31 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue31).mp hq
      have hx := powViaMod 3 ((594823351-1)/31) 594823351 264146018 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (264146018:ZMod 594823351)≠1) (hx.symm.trans h)
    · have hq : r ∣ 401 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue401).mp hq
      have hx := powViaMod 3 ((594823351-1)/401) 594823351 562737329 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (562737329:ZMod 594823351)≠1) (hx.symm.trans h)

private theorem primeValue509 : Nat.Prime 509 := by norm_num

private theorem primeValue71261 : Nat.Prime 71261 := by
  apply lucas_primality 71261 (3:ZMod 71261)
  · exact powViaMod 3 (71261-1) 71261 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 71261-1=(2^2 * 5 * 7 * 509:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with (((h | h) | h) | h)
    · have hq : r ∣ 2 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 3 ((71261-1)/2) 71261 71260 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (71260:ZMod 71261)≠1) (hx.symm.trans h)
    · have hq : r ∣ 5 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue5).mp hq
      have hx := powViaMod 3 ((71261-1)/5) 71261 44261 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (44261:ZMod 71261)≠1) (hx.symm.trans h)
    · have hq : r ∣ 7 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue7).mp hq
      have hx := powViaMod 3 ((71261-1)/7) 71261 50953 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (50953:ZMod 71261)≠1) (hx.symm.trans h)
    · have hq : r ∣ 509 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue509).mp hq
      have hx := powViaMod 3 ((71261-1)/509) 71261 24924 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (24924:ZMod 71261)≠1) (hx.symm.trans h)

private theorem primeValue729000031 : Nat.Prime 729000031 := by
  apply lucas_primality 729000031 (3:ZMod 729000031)
  · exact powViaMod 3 (729000031-1) 729000031 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 729000031-1=(2 * 3 * 5 * 11 * 31 * 71261:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with (((((h | h) | h) | h) | h) | h)
    · have hq : r ∣ 2 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 3 ((729000031-1)/2) 729000031 729000030 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (729000030:ZMod 729000031)≠1) (hx.symm.trans h)
    · have hq : r ∣ 3 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue3).mp hq
      have hx := powViaMod 3 ((729000031-1)/3) 729000031 344477603 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (344477603:ZMod 729000031)≠1) (hx.symm.trans h)
    · have hq : r ∣ 5 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue5).mp hq
      have hx := powViaMod 3 ((729000031-1)/5) 729000031 238146895 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (238146895:ZMod 729000031)≠1) (hx.symm.trans h)
    · have hq : r ∣ 11 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue11).mp hq
      have hx := powViaMod 3 ((729000031-1)/11) 729000031 720679258 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (720679258:ZMod 729000031)≠1) (hx.symm.trans h)
    · have hq : r ∣ 31 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue31).mp hq
      have hx := powViaMod 3 ((729000031-1)/31) 729000031 356011452 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (356011452:ZMod 729000031)≠1) (hx.symm.trans h)
    · have hq : r ∣ 71261 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue71261).mp hq
      have hx := powViaMod 3 ((729000031-1)/71261) 729000031 719018448 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (719018448:ZMod 729000031)≠1) (hx.symm.trans h)

private theorem primeValue4051 : Nat.Prime 4051 := by norm_num

private theorem primeValue1073741857 : Nat.Prime 1073741857 := by
  apply lucas_primality 1073741857 (5:ZMod 1073741857)
  · exact powViaMod 5 (1073741857-1) 1073741857 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 1073741857-1=(2^5 * 3 * 11 * 251 * 4051:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with ((((h | h) | h) | h) | h)
    · have hq : r ∣ 2 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 5 ((1073741857-1)/2) 1073741857 1073741856 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (1073741856:ZMod 1073741857)≠1) (hx.symm.trans h)
    · have hq : r ∣ 3 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue3).mp hq
      have hx := powViaMod 5 ((1073741857-1)/3) 1073741857 778233562 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (778233562:ZMod 1073741857)≠1) (hx.symm.trans h)
    · have hq : r ∣ 11 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue11).mp hq
      have hx := powViaMod 5 ((1073741857-1)/11) 1073741857 14691874 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (14691874:ZMod 1073741857)≠1) (hx.symm.trans h)
    · have hq : r ∣ 251 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue251).mp hq
      have hx := powViaMod 5 ((1073741857-1)/251) 1073741857 646010031 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (646010031:ZMod 1073741857)≠1) (hx.symm.trans h)
    · have hq : r ∣ 4051 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue4051).mp hq
      have hx := powViaMod 5 ((1073741857-1)/4051) 1073741857 1020242570 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (1020242570:ZMod 1073741857)≠1) (hx.symm.trans h)

private theorem primeValue619 : Nat.Prime 619 := by norm_num

private theorem primeValue1209667133 : Nat.Prime 1209667133 := by
  apply lucas_primality 1209667133 (2:ZMod 1209667133)
  · exact powViaMod 2 (1209667133-1) 1209667133 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 1209667133-1=(2^2 * 257 * 619 * 1901:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with (((h | h) | h) | h)
    · have hq : r ∣ 2 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 2 ((1209667133-1)/2) 1209667133 1209667132 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (1209667132:ZMod 1209667133)≠1) (hx.symm.trans h)
    · have hq : r ∣ 257 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue257).mp hq
      have hx := powViaMod 2 ((1209667133-1)/257) 1209667133 1196402027 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (1196402027:ZMod 1209667133)≠1) (hx.symm.trans h)
    · have hq : r ∣ 619 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue619).mp hq
      have hx := powViaMod 2 ((1209667133-1)/619) 1209667133 481304510 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (481304510:ZMod 1209667133)≠1) (hx.symm.trans h)
    · have hq : r ∣ 1901 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue1901).mp hq
      have hx := powViaMod 2 ((1209667133-1)/1901) 1209667133 790810069 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (790810069:ZMod 1209667133)≠1) (hx.symm.trans h)

private theorem primeValue62927 : Nat.Prime 62927 := by
  apply lucas_primality 62927 (5:ZMod 62927)
  · exact powViaMod 5 (62927-1) 62927 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 62927-1=(2 * 73 * 431:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with ((h | h) | h)
    · have hq : r ∣ 2 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 5 ((62927-1)/2) 62927 62926 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (62926:ZMod 62927)≠1) (hx.symm.trans h)
    · have hq : r ∣ 73 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue73).mp hq
      have hx := powViaMod 5 ((62927-1)/73) 62927 38773 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (38773:ZMod 62927)≠1) (hx.symm.trans h)
    · have hq : r ∣ 431 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue431).mp hq
      have hx := powViaMod 5 ((62927-1)/431) 62927 26377 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (26377:ZMod 62927)≠1) (hx.symm.trans h)

private theorem primeValue1887811 : Nat.Prime 1887811 := by
  apply lucas_primality 1887811 (7:ZMod 1887811)
  · exact powViaMod 7 (1887811-1) 1887811 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 1887811-1=(2 * 3 * 5 * 62927:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with (((h | h) | h) | h)
    · have hq : r ∣ 2 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 7 ((1887811-1)/2) 1887811 1887810 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (1887810:ZMod 1887811)≠1) (hx.symm.trans h)
    · have hq : r ∣ 3 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue3).mp hq
      have hx := powViaMod 7 ((1887811-1)/3) 1887811 1072702 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (1072702:ZMod 1887811)≠1) (hx.symm.trans h)
    · have hq : r ∣ 5 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue5).mp hq
      have hx := powViaMod 7 ((1887811-1)/5) 1887811 1165310 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (1165310:ZMod 1887811)≠1) (hx.symm.trans h)
    · have hq : r ∣ 62927 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue62927).mp hq
      have hx := powViaMod 7 ((1887811-1)/62927) 1887811 1595054 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (1595054:ZMod 1887811)≠1) (hx.symm.trans h)

private theorem primeValue1219525907 : Nat.Prime 1219525907 := by
  apply lucas_primality 1219525907 (5:ZMod 1219525907)
  · exact powViaMod 5 (1219525907-1) 1219525907 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 1219525907-1=(2 * 17 * 19 * 1887811:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with (((h | h) | h) | h)
    · have hq : r ∣ 2 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 5 ((1219525907-1)/2) 1219525907 1219525906 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (1219525906:ZMod 1219525907)≠1) (hx.symm.trans h)
    · have hq : r ∣ 17 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue17).mp hq
      have hx := powViaMod 5 ((1219525907-1)/17) 1219525907 785014653 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (785014653:ZMod 1219525907)≠1) (hx.symm.trans h)
    · have hq : r ∣ 19 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue19).mp hq
      have hx := powViaMod 5 ((1219525907-1)/19) 1219525907 432035429 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (432035429:ZMod 1219525907)≠1) (hx.symm.trans h)
    · have hq : r ∣ 1887811 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue1887811).mp hq
      have hx := powViaMod 5 ((1219525907-1)/1887811) 1219525907 163601918 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (163601918:ZMod 1219525907)≠1) (hx.symm.trans h)

private theorem primeValue306253 : Nat.Prime 306253 := by
  apply lucas_primality 306253 (2:ZMod 306253)
  · exact powViaMod 2 (306253-1) 306253 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 306253-1=(2^2 * 3^2 * 47 * 181:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with (((h | h) | h) | h)
    · have hq : r ∣ 2 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 2 ((306253-1)/2) 306253 306252 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (306252:ZMod 306253)≠1) (hx.symm.trans h)
    · have hq : r ∣ 3 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue3).mp hq
      have hx := powViaMod 2 ((306253-1)/3) 306253 43613 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (43613:ZMod 306253)≠1) (hx.symm.trans h)
    · have hq : r ∣ 47 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue47).mp hq
      have hx := powViaMod 2 ((306253-1)/47) 306253 185285 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (185285:ZMod 306253)≠1) (hx.symm.trans h)
    · have hq : r ∣ 181 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue181).mp hq
      have hx := powViaMod 2 ((306253-1)/181) 306253 101756 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (101756:ZMod 306253)≠1) (hx.symm.trans h)

private theorem primeValue1403863753 : Nat.Prime 1403863753 := by
  apply lucas_primality 1403863753 (19:ZMod 1403863753)
  · exact powViaMod 19 (1403863753-1) 1403863753 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 1403863753-1=(2^3 * 3 * 191 * 306253:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with (((h | h) | h) | h)
    · have hq : r ∣ 2 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 19 ((1403863753-1)/2) 1403863753 1403863752 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (1403863752:ZMod 1403863753)≠1) (hx.symm.trans h)
    · have hq : r ∣ 3 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue3).mp hq
      have hx := powViaMod 19 ((1403863753-1)/3) 1403863753 819022609 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (819022609:ZMod 1403863753)≠1) (hx.symm.trans h)
    · have hq : r ∣ 191 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue191).mp hq
      have hx := powViaMod 19 ((1403863753-1)/191) 1403863753 957286378 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (957286378:ZMod 1403863753)≠1) (hx.symm.trans h)
    · have hq : r ∣ 306253 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue306253).mp hq
      have hx := powViaMod 19 ((1403863753-1)/306253) 1403863753 669413281 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (669413281:ZMod 1403863753)≠1) (hx.symm.trans h)

private theorem primeValue3462751 : Nat.Prime 3462751 := by
  apply lucas_primality 3462751 (3:ZMod 3462751)
  · exact powViaMod 3 (3462751-1) 3462751 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 3462751-1=(2 * 3^6 * 5^3 * 19:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with (((h | h) | h) | h)
    · have hq : r ∣ 2 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 3 ((3462751-1)/2) 3462751 3462750 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (3462750:ZMod 3462751)≠1) (hx.symm.trans h)
    · have hq : r ∣ 3 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue3).mp hq
      have hx := powViaMod 3 ((3462751-1)/3) 3462751 3337133 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (3337133:ZMod 3462751)≠1) (hx.symm.trans h)
    · have hq : r ∣ 5 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue5).mp hq
      have hx := powViaMod 3 ((3462751-1)/5) 3462751 2141961 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (2141961:ZMod 3462751)≠1) (hx.symm.trans h)
    · have hq : r ∣ 19 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue19).mp hq
      have hx := powViaMod 3 ((3462751-1)/19) 3462751 1342308 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (1342308:ZMod 3462751)≠1) (hx.symm.trans h)

private theorem primeValue1869885541 : Nat.Prime 1869885541 := by
  apply lucas_primality 1869885541 (2:ZMod 1869885541)
  · exact powViaMod 2 (1869885541-1) 1869885541 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 1869885541-1=(2^2 * 3^3 * 5 * 3462751:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with (((h | h) | h) | h)
    · have hq : r ∣ 2 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 2 ((1869885541-1)/2) 1869885541 1869885540 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (1869885540:ZMod 1869885541)≠1) (hx.symm.trans h)
    · have hq : r ∣ 3 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue3).mp hq
      have hx := powViaMod 2 ((1869885541-1)/3) 1869885541 735493058 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (735493058:ZMod 1869885541)≠1) (hx.symm.trans h)
    · have hq : r ∣ 5 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue5).mp hq
      have hx := powViaMod 2 ((1869885541-1)/5) 1869885541 631796994 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (631796994:ZMod 1869885541)≠1) (hx.symm.trans h)
    · have hq : r ∣ 3462751 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue3462751).mp hq
      have hx := powViaMod 2 ((1869885541-1)/3462751) 1869885541 74598512 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (74598512:ZMod 1869885541)≠1) (hx.symm.trans h)

private theorem primeValue22367 : Nat.Prime 22367 := by
  apply lucas_primality 22367 (5:ZMod 22367)
  · exact powViaMod 5 (22367-1) 22367 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 22367-1=(2 * 53 * 211:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with ((h | h) | h)
    · have hq : r ∣ 2 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 5 ((22367-1)/2) 22367 22366 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (22366:ZMod 22367)≠1) (hx.symm.trans h)
    · have hq : r ∣ 53 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue53).mp hq
      have hx := powViaMod 5 ((22367-1)/53) 22367 19208 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (19208:ZMod 22367)≠1) (hx.symm.trans h)
    · have hq : r ∣ 211 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue211).mp hq
      have hx := powViaMod 5 ((22367-1)/211) 22367 11968 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (11968:ZMod 22367)≠1) (hx.symm.trans h)

private theorem primeValue28316623 : Nat.Prime 28316623 := by
  apply lucas_primality 28316623 (3:ZMod 28316623)
  · exact powViaMod 3 (28316623-1) 28316623 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 28316623-1=(2 * 3 * 211 * 22367:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with (((h | h) | h) | h)
    · have hq : r ∣ 2 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 3 ((28316623-1)/2) 28316623 28316622 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (28316622:ZMod 28316623)≠1) (hx.symm.trans h)
    · have hq : r ∣ 3 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue3).mp hq
      have hx := powViaMod 3 ((28316623-1)/3) 28316623 1893072 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (1893072:ZMod 28316623)≠1) (hx.symm.trans h)
    · have hq : r ∣ 211 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue211).mp hq
      have hx := powViaMod 3 ((28316623-1)/211) 28316623 2739593 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (2739593:ZMod 28316623)≠1) (hx.symm.trans h)
    · have hq : r ∣ 22367 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue22367).mp hq
      have hx := powViaMod 3 ((28316623-1)/22367) 28316623 18934818 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (18934818:ZMod 28316623)≠1) (hx.symm.trans h)

private theorem primeValue2321963087 : Nat.Prime 2321963087 := by
  apply lucas_primality 2321963087 (5:ZMod 2321963087)
  · exact powViaMod 5 (2321963087-1) 2321963087 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 2321963087-1=(2 * 41 * 28316623:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with ((h | h) | h)
    · have hq : r ∣ 2 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 5 ((2321963087-1)/2) 2321963087 2321963086 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (2321963086:ZMod 2321963087)≠1) (hx.symm.trans h)
    · have hq : r ∣ 41 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue41).mp hq
      have hx := powViaMod 5 ((2321963087-1)/41) 2321963087 513545663 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (513545663:ZMod 2321963087)≠1) (hx.symm.trans h)
    · have hq : r ∣ 28316623 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue28316623).mp hq
      have hx := powViaMod 5 ((2321963087-1)/28316623) 2321963087 680727387 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (680727387:ZMod 2321963087)≠1) (hx.symm.trans h)

private theorem primeValue7817 : Nat.Prime 7817 := by norm_num

private theorem primeValue34337 : Nat.Prime 34337 := by
  apply lucas_primality 34337 (3:ZMod 34337)
  · exact powViaMod 3 (34337-1) 34337 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 34337-1=(2^5 * 29 * 37:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with ((h | h) | h)
    · have hq : r ∣ 2 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 3 ((34337-1)/2) 34337 34336 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (34336:ZMod 34337)≠1) (hx.symm.trans h)
    · have hq : r ∣ 29 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue29).mp hq
      have hx := powViaMod 3 ((34337-1)/29) 34337 7586 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (7586:ZMod 34337)≠1) (hx.symm.trans h)
    · have hq : r ∣ 37 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue37).mp hq
      have hx := powViaMod 3 ((34337-1)/37) 34337 7511 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (7511:ZMod 34337)≠1) (hx.symm.trans h)

private theorem primeValue3220947949 : Nat.Prime 3220947949 := by
  apply lucas_primality 3220947949 (2:ZMod 3220947949)
  · exact powViaMod 2 (3220947949-1) 3220947949 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 3220947949-1=(2^2 * 3 * 7817 * 34337:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with (((h | h) | h) | h)
    · have hq : r ∣ 2 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 2 ((3220947949-1)/2) 3220947949 3220947948 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (3220947948:ZMod 3220947949)≠1) (hx.symm.trans h)
    · have hq : r ∣ 3 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue3).mp hq
      have hx := powViaMod 2 ((3220947949-1)/3) 3220947949 689980836 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (689980836:ZMod 3220947949)≠1) (hx.symm.trans h)
    · have hq : r ∣ 7817 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue7817).mp hq
      have hx := powViaMod 2 ((3220947949-1)/7817) 3220947949 415713331 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (415713331:ZMod 3220947949)≠1) (hx.symm.trans h)
    · have hq : r ∣ 34337 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue34337).mp hq
      have hx := powViaMod 2 ((3220947949-1)/34337) 3220947949 2889077143 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (2889077143:ZMod 3220947949)≠1) (hx.symm.trans h)

private theorem primeValue1619 : Nat.Prime 1619 := by norm_num

private theorem primeValue5452793 : Nat.Prime 5452793 := by
  apply lucas_primality 5452793 (3:ZMod 5452793)
  · exact powViaMod 3 (5452793-1) 5452793 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 5452793-1=(2^3 * 421 * 1619:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with ((h | h) | h)
    · have hq : r ∣ 2 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 3 ((5452793-1)/2) 5452793 5452792 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (5452792:ZMod 5452793)≠1) (hx.symm.trans h)
    · have hq : r ∣ 421 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue421).mp hq
      have hx := powViaMod 3 ((5452793-1)/421) 5452793 3987340 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (3987340:ZMod 5452793)≠1) (hx.symm.trans h)
    · have hq : r ∣ 1619 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue1619).mp hq
      have hx := powViaMod 3 ((5452793-1)/1619) 5452793 4171287 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (4171287:ZMod 5452793)≠1) (hx.symm.trans h)

private theorem primeValue3238959043 : Nat.Prime 3238959043 := by
  apply lucas_primality 3238959043 (2:ZMod 3238959043)
  · exact powViaMod 2 (3238959043-1) 3238959043 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 3238959043-1=(2 * 3^3 * 11 * 5452793:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with (((h | h) | h) | h)
    · have hq : r ∣ 2 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 2 ((3238959043-1)/2) 3238959043 3238959042 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (3238959042:ZMod 3238959043)≠1) (hx.symm.trans h)
    · have hq : r ∣ 3 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue3).mp hq
      have hx := powViaMod 2 ((3238959043-1)/3) 3238959043 2007085043 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (2007085043:ZMod 3238959043)≠1) (hx.symm.trans h)
    · have hq : r ∣ 11 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue11).mp hq
      have hx := powViaMod 2 ((3238959043-1)/11) 3238959043 1690041222 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (1690041222:ZMod 3238959043)≠1) (hx.symm.trans h)
    · have hq : r ∣ 5452793 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue5452793).mp hq
      have hx := powViaMod 2 ((3238959043-1)/5452793) 3238959043 2616409962 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (2616409962:ZMod 3238959043)≠1) (hx.symm.trans h)

private theorem primeValue4637 : Nat.Prime 4637 := by norm_num

private theorem primeValue462529 : Nat.Prime 462529 := by
  apply lucas_primality 462529 (17:ZMod 462529)
  · exact powViaMod 17 (462529-1) 462529 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 462529-1=(2^6 * 3^2 * 11 * 73:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with (((h | h) | h) | h)
    · have hq : r ∣ 2 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 17 ((462529-1)/2) 462529 462528 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (462528:ZMod 462529)≠1) (hx.symm.trans h)
    · have hq : r ∣ 3 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue3).mp hq
      have hx := powViaMod 17 ((462529-1)/3) 462529 350515 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (350515:ZMod 462529)≠1) (hx.symm.trans h)
    · have hq : r ∣ 11 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue11).mp hq
      have hx := powViaMod 17 ((462529-1)/11) 462529 17595 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (17595:ZMod 462529)≠1) (hx.symm.trans h)
    · have hq : r ∣ 73 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue73).mp hq
      have hx := powViaMod 17 ((462529-1)/73) 462529 182322 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (182322:ZMod 462529)≠1) (hx.symm.trans h)

private theorem primeValue4289493947 : Nat.Prime 4289493947 := by
  apply lucas_primality 4289493947 (2:ZMod 4289493947)
  · exact powViaMod 2 (4289493947-1) 4289493947 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 4289493947-1=(2 * 4637 * 462529:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with ((h | h) | h)
    · have hq : r ∣ 2 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 2 ((4289493947-1)/2) 4289493947 4289493946 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (4289493946:ZMod 4289493947)≠1) (hx.symm.trans h)
    · have hq : r ∣ 4637 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue4637).mp hq
      have hx := powViaMod 2 ((4289493947-1)/4637) 4289493947 1202982669 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (1202982669:ZMod 4289493947)≠1) (hx.symm.trans h)
    · have hq : r ∣ 462529 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue462529).mp hq
      have hx := powViaMod 2 ((4289493947-1)/462529) 4289493947 3993847293 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (3993847293:ZMod 4289493947)≠1) (hx.symm.trans h)

private theorem primeValue887 : Nat.Prime 887 := by norm_num

private theorem primeValue5118092893 : Nat.Prime 5118092893 := by
  apply lucas_primality 5118092893 (2:ZMod 5118092893)
  · exact powViaMod 2 (5118092893-1) 5118092893 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 5118092893-1=(2^2 * 3^4 * 11 * 887 * 1619:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with ((((h | h) | h) | h) | h)
    · have hq : r ∣ 2 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 2 ((5118092893-1)/2) 5118092893 5118092892 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (5118092892:ZMod 5118092893)≠1) (hx.symm.trans h)
    · have hq : r ∣ 3 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue3).mp hq
      have hx := powViaMod 2 ((5118092893-1)/3) 5118092893 4619380001 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (4619380001:ZMod 5118092893)≠1) (hx.symm.trans h)
    · have hq : r ∣ 11 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue11).mp hq
      have hx := powViaMod 2 ((5118092893-1)/11) 5118092893 4251887541 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (4251887541:ZMod 5118092893)≠1) (hx.symm.trans h)
    · have hq : r ∣ 887 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue887).mp hq
      have hx := powViaMod 2 ((5118092893-1)/887) 5118092893 2295748362 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (2295748362:ZMod 5118092893)≠1) (hx.symm.trans h)
    · have hq : r ∣ 1619 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue1619).mp hq
      have hx := powViaMod 2 ((5118092893-1)/1619) 5118092893 3959624871 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (3959624871:ZMod 5118092893)≠1) (hx.symm.trans h)

private theorem primeValue131 : Nat.Prime 131 := by norm_num

private theorem primeValue613 : Nat.Prime 613 := by norm_num

private theorem primeValue2409091 : Nat.Prime 2409091 := by
  apply lucas_primality 2409091 (2:ZMod 2409091)
  · exact powViaMod 2 (2409091-1) 2409091 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 2409091-1=(2 * 3 * 5 * 131 * 613:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with ((((h | h) | h) | h) | h)
    · have hq : r ∣ 2 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 2 ((2409091-1)/2) 2409091 2409090 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (2409090:ZMod 2409091)≠1) (hx.symm.trans h)
    · have hq : r ∣ 3 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue3).mp hq
      have hx := powViaMod 2 ((2409091-1)/3) 2409091 843666 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (843666:ZMod 2409091)≠1) (hx.symm.trans h)
    · have hq : r ∣ 5 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue5).mp hq
      have hx := powViaMod 2 ((2409091-1)/5) 2409091 1951603 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (1951603:ZMod 2409091)≠1) (hx.symm.trans h)
    · have hq : r ∣ 131 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue131).mp hq
      have hx := powViaMod 2 ((2409091-1)/131) 2409091 241291 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (241291:ZMod 2409091)≠1) (hx.symm.trans h)
    · have hq : r ∣ 613 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue613).mp hq
      have hx := powViaMod 2 ((2409091-1)/613) 2409091 2081730 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (2081730:ZMod 2409091)≠1) (hx.symm.trans h)

private theorem primeValue5319272929 : Nat.Prime 5319272929 := by
  apply lucas_primality 5319272929 (7:ZMod 5319272929)
  · exact powViaMod 7 (5319272929-1) 5319272929 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 5319272929-1=(2^5 * 3 * 23 * 2409091:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with (((h | h) | h) | h)
    · have hq : r ∣ 2 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 7 ((5319272929-1)/2) 5319272929 5319272928 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (5319272928:ZMod 5319272929)≠1) (hx.symm.trans h)
    · have hq : r ∣ 3 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue3).mp hq
      have hx := powViaMod 7 ((5319272929-1)/3) 5319272929 2796742944 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (2796742944:ZMod 5319272929)≠1) (hx.symm.trans h)
    · have hq : r ∣ 23 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue23).mp hq
      have hx := powViaMod 7 ((5319272929-1)/23) 5319272929 4884452655 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (4884452655:ZMod 5319272929)≠1) (hx.symm.trans h)
    · have hq : r ∣ 2409091 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2409091).mp hq
      have hx := powViaMod 7 ((5319272929-1)/2409091) 5319272929 4732912548 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (4732912548:ZMod 5319272929)≠1) (hx.symm.trans h)

private theorem primeValue2211373 : Nat.Prime 2211373 := by
  apply lucas_primality 2211373 (5:ZMod 2211373)
  · exact powViaMod 5 (2211373-1) 2211373 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 2211373-1=(2^2 * 3^2 * 19 * 53 * 61:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with ((((h | h) | h) | h) | h)
    · have hq : r ∣ 2 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 5 ((2211373-1)/2) 2211373 2211372 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (2211372:ZMod 2211373)≠1) (hx.symm.trans h)
    · have hq : r ∣ 3 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue3).mp hq
      have hx := powViaMod 5 ((2211373-1)/3) 2211373 2148264 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (2148264:ZMod 2211373)≠1) (hx.symm.trans h)
    · have hq : r ∣ 19 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue19).mp hq
      have hx := powViaMod 5 ((2211373-1)/19) 2211373 393825 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (393825:ZMod 2211373)≠1) (hx.symm.trans h)
    · have hq : r ∣ 53 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue53).mp hq
      have hx := powViaMod 5 ((2211373-1)/53) 2211373 1182841 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (1182841:ZMod 2211373)≠1) (hx.symm.trans h)
    · have hq : r ∣ 61 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue61).mp hq
      have hx := powViaMod 5 ((2211373-1)/61) 2211373 1201565 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (1201565:ZMod 2211373)≠1) (hx.symm.trans h)

private theorem primeValue6855256301 : Nat.Prime 6855256301 := by
  apply lucas_primality 6855256301 (3:ZMod 6855256301)
  · exact powViaMod 3 (6855256301-1) 6855256301 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 6855256301-1=(2^2 * 5^2 * 31 * 2211373:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with (((h | h) | h) | h)
    · have hq : r ∣ 2 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 3 ((6855256301-1)/2) 6855256301 6855256300 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (6855256300:ZMod 6855256301)≠1) (hx.symm.trans h)
    · have hq : r ∣ 5 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue5).mp hq
      have hx := powViaMod 3 ((6855256301-1)/5) 6855256301 4659832269 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (4659832269:ZMod 6855256301)≠1) (hx.symm.trans h)
    · have hq : r ∣ 31 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue31).mp hq
      have hx := powViaMod 3 ((6855256301-1)/31) 6855256301 957607084 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (957607084:ZMod 6855256301)≠1) (hx.symm.trans h)
    · have hq : r ∣ 2211373 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2211373).mp hq
      have hx := powViaMod 3 ((6855256301-1)/2211373) 6855256301 1205063721 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (1205063721:ZMod 6855256301)≠1) (hx.symm.trans h)

private theorem primeValue97841 : Nat.Prime 97841 := by
  apply lucas_primality 97841 (6:ZMod 97841)
  · exact powViaMod 6 (97841-1) 97841 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 97841-1=(2^4 * 5 * 1223:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with ((h | h) | h)
    · have hq : r ∣ 2 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 6 ((97841-1)/2) 97841 97840 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (97840:ZMod 97841)≠1) (hx.symm.trans h)
    · have hq : r ∣ 5 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue5).mp hq
      have hx := powViaMod 6 ((97841-1)/5) 97841 2025 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (2025:ZMod 97841)≠1) (hx.symm.trans h)
    · have hq : r ∣ 1223 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue1223).mp hq
      have hx := powViaMod 6 ((97841-1)/1223) 97841 30049 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (30049:ZMod 97841)≠1) (hx.symm.trans h)

private theorem primeValue8303765671 : Nat.Prime 8303765671 := by
  apply lucas_primality 8303765671 (3:ZMod 8303765671)
  · exact powViaMod 3 (8303765671-1) 8303765671 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 8303765671-1=(2 * 3^2 * 5 * 23 * 41 * 97841:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with (((((h | h) | h) | h) | h) | h)
    · have hq : r ∣ 2 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 3 ((8303765671-1)/2) 8303765671 8303765670 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (8303765670:ZMod 8303765671)≠1) (hx.symm.trans h)
    · have hq : r ∣ 3 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue3).mp hq
      have hx := powViaMod 3 ((8303765671-1)/3) 8303765671 6623674523 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (6623674523:ZMod 8303765671)≠1) (hx.symm.trans h)
    · have hq : r ∣ 5 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue5).mp hq
      have hx := powViaMod 3 ((8303765671-1)/5) 8303765671 3572027401 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (3572027401:ZMod 8303765671)≠1) (hx.symm.trans h)
    · have hq : r ∣ 23 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue23).mp hq
      have hx := powViaMod 3 ((8303765671-1)/23) 8303765671 2457575297 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (2457575297:ZMod 8303765671)≠1) (hx.symm.trans h)
    · have hq : r ∣ 41 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue41).mp hq
      have hx := powViaMod 3 ((8303765671-1)/41) 8303765671 7834235596 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (7834235596:ZMod 8303765671)≠1) (hx.symm.trans h)
    · have hq : r ∣ 97841 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue97841).mp hq
      have hx := powViaMod 3 ((8303765671-1)/97841) 8303765671 5871392766 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (5871392766:ZMod 8303765671)≠1) (hx.symm.trans h)

private theorem primeValue2971 : Nat.Prime 2971 := by norm_num

private theorem primeValue512604457 : Nat.Prime 512604457 := by
  apply lucas_primality 512604457 (20:ZMod 512604457)
  · exact powViaMod 20 (512604457-1) 512604457 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 512604457-1=(2^3 * 3 * 7 * 13 * 79 * 2971:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with (((((h | h) | h) | h) | h) | h)
    · have hq : r ∣ 2 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 20 ((512604457-1)/2) 512604457 512604456 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (512604456:ZMod 512604457)≠1) (hx.symm.trans h)
    · have hq : r ∣ 3 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue3).mp hq
      have hx := powViaMod 20 ((512604457-1)/3) 512604457 372217492 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (372217492:ZMod 512604457)≠1) (hx.symm.trans h)
    · have hq : r ∣ 7 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue7).mp hq
      have hx := powViaMod 20 ((512604457-1)/7) 512604457 220874872 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (220874872:ZMod 512604457)≠1) (hx.symm.trans h)
    · have hq : r ∣ 13 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue13).mp hq
      have hx := powViaMod 20 ((512604457-1)/13) 512604457 136759235 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (136759235:ZMod 512604457)≠1) (hx.symm.trans h)
    · have hq : r ∣ 79 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue79).mp hq
      have hx := powViaMod 20 ((512604457-1)/79) 512604457 278150028 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (278150028:ZMod 512604457)≠1) (hx.symm.trans h)
    · have hq : r ∣ 2971 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2971).mp hq
      have hx := powViaMod 20 ((512604457-1)/2971) 512604457 473763324 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (473763324:ZMod 512604457)≠1) (hx.symm.trans h)

private theorem primeValue9226880227 : Nat.Prime 9226880227 := by
  apply lucas_primality 9226880227 (2:ZMod 9226880227)
  · exact powViaMod 2 (9226880227-1) 9226880227 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 9226880227-1=(2 * 3^2 * 512604457:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with ((h | h) | h)
    · have hq : r ∣ 2 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 2 ((9226880227-1)/2) 9226880227 9226880226 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (9226880226:ZMod 9226880227)≠1) (hx.symm.trans h)
    · have hq : r ∣ 3 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue3).mp hq
      have hx := powViaMod 2 ((9226880227-1)/3) 9226880227 6894546625 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (6894546625:ZMod 9226880227)≠1) (hx.symm.trans h)
    · have hq : r ∣ 512604457 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue512604457).mp hq
      have hx := powViaMod 2 ((9226880227-1)/512604457) 9226880227 262144 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (262144:ZMod 9226880227)≠1) (hx.symm.trans h)

private theorem primeValue5200081 : Nat.Prime 5200081 := by
  apply lucas_primality 5200081 (11:ZMod 5200081)
  · exact powViaMod 11 (5200081-1) 5200081 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 5200081-1=(2^4 * 3 * 5 * 47 * 461:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with ((((h | h) | h) | h) | h)
    · have hq : r ∣ 2 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 11 ((5200081-1)/2) 5200081 5200080 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (5200080:ZMod 5200081)≠1) (hx.symm.trans h)
    · have hq : r ∣ 3 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue3).mp hq
      have hx := powViaMod 11 ((5200081-1)/3) 5200081 2613864 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (2613864:ZMod 5200081)≠1) (hx.symm.trans h)
    · have hq : r ∣ 5 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue5).mp hq
      have hx := powViaMod 11 ((5200081-1)/5) 5200081 108335 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (108335:ZMod 5200081)≠1) (hx.symm.trans h)
    · have hq : r ∣ 47 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue47).mp hq
      have hx := powViaMod 11 ((5200081-1)/47) 5200081 1109767 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (1109767:ZMod 5200081)≠1) (hx.symm.trans h)
    · have hq : r ∣ 461 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue461).mp hq
      have hx := powViaMod 11 ((5200081-1)/461) 5200081 3968368 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (3968368:ZMod 5200081)≠1) (hx.symm.trans h)

private theorem primeValue12230590513 : Nat.Prime 12230590513 := by
  apply lucas_primality 12230590513 (10:ZMod 12230590513)
  · exact powViaMod 10 (12230590513-1) 12230590513 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 12230590513-1=(2^4 * 3 * 7^2 * 5200081:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with (((h | h) | h) | h)
    · have hq : r ∣ 2 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 10 ((12230590513-1)/2) 12230590513 12230590512 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (12230590512:ZMod 12230590513)≠1) (hx.symm.trans h)
    · have hq : r ∣ 3 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue3).mp hq
      have hx := powViaMod 10 ((12230590513-1)/3) 12230590513 2303552114 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (2303552114:ZMod 12230590513)≠1) (hx.symm.trans h)
    · have hq : r ∣ 7 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue7).mp hq
      have hx := powViaMod 10 ((12230590513-1)/7) 12230590513 9536487275 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (9536487275:ZMod 12230590513)≠1) (hx.symm.trans h)
    · have hq : r ∣ 5200081 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue5200081).mp hq
      have hx := powViaMod 10 ((12230590513-1)/5200081) 12230590513 6763877960 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (6763877960:ZMod 12230590513)≠1) (hx.symm.trans h)

private theorem primeValue73899361 : Nat.Prime 73899361 := by
  apply lucas_primality 73899361 (22:ZMod 73899361)
  · exact powViaMod 22 (73899361-1) 73899361 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 73899361-1=(2^5 * 3^2 * 5 * 19 * 37 * 73:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with (((((h | h) | h) | h) | h) | h)
    · have hq : r ∣ 2 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 22 ((73899361-1)/2) 73899361 73899360 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (73899360:ZMod 73899361)≠1) (hx.symm.trans h)
    · have hq : r ∣ 3 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue3).mp hq
      have hx := powViaMod 22 ((73899361-1)/3) 73899361 70827026 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (70827026:ZMod 73899361)≠1) (hx.symm.trans h)
    · have hq : r ∣ 5 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue5).mp hq
      have hx := powViaMod 22 ((73899361-1)/5) 73899361 24302043 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (24302043:ZMod 73899361)≠1) (hx.symm.trans h)
    · have hq : r ∣ 19 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue19).mp hq
      have hx := powViaMod 22 ((73899361-1)/19) 73899361 54522826 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (54522826:ZMod 73899361)≠1) (hx.symm.trans h)
    · have hq : r ∣ 37 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue37).mp hq
      have hx := powViaMod 22 ((73899361-1)/37) 73899361 52123123 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (52123123:ZMod 73899361)≠1) (hx.symm.trans h)
    · have hq : r ∣ 73 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue73).mp hq
      have hx := powViaMod 22 ((73899361-1)/73) 73899361 10767072 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (10767072:ZMod 73899361)≠1) (hx.symm.trans h)

private theorem primeValue14188677313 : Nat.Prime 14188677313 := by
  apply lucas_primality 14188677313 (10:ZMod 14188677313)
  · exact powViaMod 10 (14188677313-1) 14188677313 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 14188677313-1=(2^6 * 3 * 73899361:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with ((h | h) | h)
    · have hq : r ∣ 2 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 10 ((14188677313-1)/2) 14188677313 14188677312 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (14188677312:ZMod 14188677313)≠1) (hx.symm.trans h)
    · have hq : r ∣ 3 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue3).mp hq
      have hx := powViaMod 10 ((14188677313-1)/3) 14188677313 6185560865 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (6185560865:ZMod 14188677313)≠1) (hx.symm.trans h)
    · have hq : r ∣ 73899361 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue73899361).mp hq
      have hx := powViaMod 10 ((14188677313-1)/73899361) 14188677313 6812696365 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (6812696365:ZMod 14188677313)≠1) (hx.symm.trans h)

private theorem primeValue16746222401 : Nat.Prime 16746222401 := by
  apply lucas_primality 16746222401 (3:ZMod 16746222401)
  · exact powViaMod 3 (16746222401-1) 16746222401 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 16746222401-1=(2^6 * 5^2 * 137 * 241 * 317:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with ((((h | h) | h) | h) | h)
    · have hq : r ∣ 2 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 3 ((16746222401-1)/2) 16746222401 16746222400 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (16746222400:ZMod 16746222401)≠1) (hx.symm.trans h)
    · have hq : r ∣ 5 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue5).mp hq
      have hx := powViaMod 3 ((16746222401-1)/5) 16746222401 2236012282 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (2236012282:ZMod 16746222401)≠1) (hx.symm.trans h)
    · have hq : r ∣ 137 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue137).mp hq
      have hx := powViaMod 3 ((16746222401-1)/137) 16746222401 4724904369 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (4724904369:ZMod 16746222401)≠1) (hx.symm.trans h)
    · have hq : r ∣ 241 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue241).mp hq
      have hx := powViaMod 3 ((16746222401-1)/241) 16746222401 11604830944 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (11604830944:ZMod 16746222401)≠1) (hx.symm.trans h)
    · have hq : r ∣ 317 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue317).mp hq
      have hx := powViaMod 3 ((16746222401-1)/317) 16746222401 6723923721 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (6723923721:ZMod 16746222401)≠1) (hx.symm.trans h)

private theorem primeValue4903 : Nat.Prime 4903 := by norm_num

private theorem primeValue7577 : Nat.Prime 7577 := by norm_num

private theorem primeValue1783201489 : Nat.Prime 1783201489 := by
  apply lucas_primality 1783201489 (14:ZMod 1783201489)
  · exact powViaMod 14 (1783201489-1) 1783201489 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 1783201489-1=(2^4 * 3 * 4903 * 7577:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with (((h | h) | h) | h)
    · have hq : r ∣ 2 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 14 ((1783201489-1)/2) 1783201489 1783201488 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (1783201488:ZMod 1783201489)≠1) (hx.symm.trans h)
    · have hq : r ∣ 3 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue3).mp hq
      have hx := powViaMod 14 ((1783201489-1)/3) 1783201489 1776120398 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (1776120398:ZMod 1783201489)≠1) (hx.symm.trans h)
    · have hq : r ∣ 4903 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue4903).mp hq
      have hx := powViaMod 14 ((1783201489-1)/4903) 1783201489 1235689005 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (1235689005:ZMod 1783201489)≠1) (hx.symm.trans h)
    · have hq : r ∣ 7577 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue7577).mp hq
      have hx := powViaMod 14 ((1783201489-1)/7577) 1783201489 1363240006 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (1363240006:ZMod 1783201489)≠1) (hx.symm.trans h)

private theorem primeValue21398417869 : Nat.Prime 21398417869 := by
  apply lucas_primality 21398417869 (6:ZMod 21398417869)
  · exact powViaMod 6 (21398417869-1) 21398417869 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 21398417869-1=(2^2 * 3 * 1783201489:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with ((h | h) | h)
    · have hq : r ∣ 2 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 6 ((21398417869-1)/2) 21398417869 21398417868 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (21398417868:ZMod 21398417869)≠1) (hx.symm.trans h)
    · have hq : r ∣ 3 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue3).mp hq
      have hx := powViaMod 6 ((21398417869-1)/3) 21398417869 15691918986 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (15691918986:ZMod 21398417869)≠1) (hx.symm.trans h)
    · have hq : r ∣ 1783201489 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue1783201489).mp hq
      have hx := powViaMod 6 ((21398417869-1)/1783201489) 21398417869 2176782336 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (2176782336:ZMod 21398417869)≠1) (hx.symm.trans h)

private theorem primeValue1579 : Nat.Prime 1579 := by norm_num

private theorem primeValue2383 : Nat.Prime 2383 := by norm_num

private theorem primeValue25963023301 : Nat.Prime 25963023301 := by
  apply lucas_primality 25963023301 (2:ZMod 25963023301)
  · exact powViaMod 2 (25963023301-1) 25963023301 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 25963023301-1=(2^2 * 3 * 5^2 * 23 * 1579 * 2383:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with (((((h | h) | h) | h) | h) | h)
    · have hq : r ∣ 2 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 2 ((25963023301-1)/2) 25963023301 25963023300 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (25963023300:ZMod 25963023301)≠1) (hx.symm.trans h)
    · have hq : r ∣ 3 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue3).mp hq
      have hx := powViaMod 2 ((25963023301-1)/3) 25963023301 8567994301 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (8567994301:ZMod 25963023301)≠1) (hx.symm.trans h)
    · have hq : r ∣ 5 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue5).mp hq
      have hx := powViaMod 2 ((25963023301-1)/5) 25963023301 22471412825 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (22471412825:ZMod 25963023301)≠1) (hx.symm.trans h)
    · have hq : r ∣ 23 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue23).mp hq
      have hx := powViaMod 2 ((25963023301-1)/23) 25963023301 4741310739 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (4741310739:ZMod 25963023301)≠1) (hx.symm.trans h)
    · have hq : r ∣ 1579 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue1579).mp hq
      have hx := powViaMod 2 ((25963023301-1)/1579) 25963023301 13427482491 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (13427482491:ZMod 25963023301)≠1) (hx.symm.trans h)
    · have hq : r ∣ 2383 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2383).mp hq
      have hx := powViaMod 2 ((25963023301-1)/2383) 25963023301 4338114575 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (4338114575:ZMod 25963023301)≠1) (hx.symm.trans h)

private theorem primeValue6827 : Nat.Prime 6827 := by norm_num

private theorem primeValue1474633 : Nat.Prime 1474633 := by
  apply lucas_primality 1474633 (7:ZMod 1474633)
  · exact powViaMod 7 (1474633-1) 1474633 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 1474633-1=(2^3 * 3^3 * 6827:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with ((h | h) | h)
    · have hq : r ∣ 2 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 7 ((1474633-1)/2) 1474633 1474632 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (1474632:ZMod 1474633)≠1) (hx.symm.trans h)
    · have hq : r ∣ 3 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue3).mp hq
      have hx := powViaMod 7 ((1474633-1)/3) 1474633 1375390 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (1375390:ZMod 1474633)≠1) (hx.symm.trans h)
    · have hq : r ∣ 6827 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue6827).mp hq
      have hx := powViaMod 7 ((1474633-1)/6827) 1474633 1058030 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (1058030:ZMod 1474633)≠1) (hx.symm.trans h)

private theorem primeValue32884315901 : Nat.Prime 32884315901 := by
  apply lucas_primality 32884315901 (2:ZMod 32884315901)
  · exact powViaMod 2 (32884315901-1) 32884315901 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 32884315901-1=(2^2 * 5^2 * 223 * 1474633:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with (((h | h) | h) | h)
    · have hq : r ∣ 2 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 2 ((32884315901-1)/2) 32884315901 32884315900 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (32884315900:ZMod 32884315901)≠1) (hx.symm.trans h)
    · have hq : r ∣ 5 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue5).mp hq
      have hx := powViaMod 2 ((32884315901-1)/5) 32884315901 630069133 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (630069133:ZMod 32884315901)≠1) (hx.symm.trans h)
    · have hq : r ∣ 223 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue223).mp hq
      have hx := powViaMod 2 ((32884315901-1)/223) 32884315901 10627736880 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (10627736880:ZMod 32884315901)≠1) (hx.symm.trans h)
    · have hq : r ∣ 1474633 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue1474633).mp hq
      have hx := powViaMod 2 ((32884315901-1)/1474633) 32884315901 18175992876 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (18175992876:ZMod 32884315901)≠1) (hx.symm.trans h)

private theorem primeValue1559 : Nat.Prime 1559 := by norm_num

private theorem primeValue1244083 : Nat.Prime 1244083 := by
  apply lucas_primality 1244083 (2:ZMod 1244083)
  · exact powViaMod 2 (1244083-1) 1244083 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 1244083-1=(2 * 3 * 7 * 19 * 1559:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with ((((h | h) | h) | h) | h)
    · have hq : r ∣ 2 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 2 ((1244083-1)/2) 1244083 1244082 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (1244082:ZMod 1244083)≠1) (hx.symm.trans h)
    · have hq : r ∣ 3 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue3).mp hq
      have hx := powViaMod 2 ((1244083-1)/3) 1244083 204930 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (204930:ZMod 1244083)≠1) (hx.symm.trans h)
    · have hq : r ∣ 7 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue7).mp hq
      have hx := powViaMod 2 ((1244083-1)/7) 1244083 711564 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (711564:ZMod 1244083)≠1) (hx.symm.trans h)
    · have hq : r ∣ 19 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue19).mp hq
      have hx := powViaMod 2 ((1244083-1)/19) 1244083 946595 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (946595:ZMod 1244083)≠1) (hx.symm.trans h)
    · have hq : r ∣ 1559 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue1559).mp hq
      have hx := powViaMod 2 ((1244083-1)/1559) 1244083 900691 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (900691:ZMod 1244083)≠1) (hx.symm.trans h)

private theorem primeValue2371222199 : Nat.Prime 2371222199 := by
  apply lucas_primality 2371222199 (11:ZMod 2371222199)
  · exact powViaMod 11 (2371222199-1) 2371222199 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 2371222199-1=(2 * 953 * 1244083:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with ((h | h) | h)
    · have hq : r ∣ 2 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 11 ((2371222199-1)/2) 2371222199 2371222198 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (2371222198:ZMod 2371222199)≠1) (hx.symm.trans h)
    · have hq : r ∣ 953 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue953).mp hq
      have hx := powViaMod 11 ((2371222199-1)/953) 2371222199 646374390 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (646374390:ZMod 2371222199)≠1) (hx.symm.trans h)
    · have hq : r ∣ 1244083 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue1244083).mp hq
      have hx := powViaMod 11 ((2371222199-1)/1244083) 2371222199 1767644345 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (1767644345:ZMod 2371222199)≠1) (hx.symm.trans h)

private theorem primeValue33197110787 : Nat.Prime 33197110787 := by
  apply lucas_primality 33197110787 (2:ZMod 33197110787)
  · exact powViaMod 2 (33197110787-1) 33197110787 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 33197110787-1=(2 * 7 * 2371222199:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with ((h | h) | h)
    · have hq : r ∣ 2 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 2 ((33197110787-1)/2) 33197110787 33197110786 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (33197110786:ZMod 33197110787)≠1) (hx.symm.trans h)
    · have hq : r ∣ 7 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue7).mp hq
      have hx := powViaMod 2 ((33197110787-1)/7) 33197110787 20685502666 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (20685502666:ZMod 33197110787)≠1) (hx.symm.trans h)
    · have hq : r ∣ 2371222199 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2371222199).mp hq
      have hx := powViaMod 2 ((33197110787-1)/2371222199) 33197110787 16384 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (16384:ZMod 33197110787)≠1) (hx.symm.trans h)

private theorem primeValue199049 : Nat.Prime 199049 := by
  apply lucas_primality 199049 (3:ZMod 199049)
  · exact powViaMod 3 (199049-1) 199049 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 199049-1=(2^3 * 139 * 179:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with ((h | h) | h)
    · have hq : r ∣ 2 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 3 ((199049-1)/2) 199049 199048 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (199048:ZMod 199049)≠1) (hx.symm.trans h)
    · have hq : r ∣ 139 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue139).mp hq
      have hx := powViaMod 3 ((199049-1)/139) 199049 150326 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (150326:ZMod 199049)≠1) (hx.symm.trans h)
    · have hq : r ∣ 179 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue179).mp hq
      have hx := powViaMod 3 ((199049-1)/179) 199049 194838 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (194838:ZMod 199049)≠1) (hx.symm.trans h)

private theorem primeValue39421654451 : Nat.Prime 39421654451 := by
  apply lucas_primality 39421654451 (2:ZMod 39421654451)
  · exact powViaMod 2 (39421654451-1) 39421654451 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 39421654451-1=(2 * 5^2 * 17 * 233 * 199049:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with ((((h | h) | h) | h) | h)
    · have hq : r ∣ 2 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 2 ((39421654451-1)/2) 39421654451 39421654450 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (39421654450:ZMod 39421654451)≠1) (hx.symm.trans h)
    · have hq : r ∣ 5 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue5).mp hq
      have hx := powViaMod 2 ((39421654451-1)/5) 39421654451 5508770662 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (5508770662:ZMod 39421654451)≠1) (hx.symm.trans h)
    · have hq : r ∣ 17 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue17).mp hq
      have hx := powViaMod 2 ((39421654451-1)/17) 39421654451 16640790763 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (16640790763:ZMod 39421654451)≠1) (hx.symm.trans h)
    · have hq : r ∣ 233 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue233).mp hq
      have hx := powViaMod 2 ((39421654451-1)/233) 39421654451 840836260 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (840836260:ZMod 39421654451)≠1) (hx.symm.trans h)
    · have hq : r ∣ 199049 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue199049).mp hq
      have hx := powViaMod 2 ((39421654451-1)/199049) 39421654451 36176432825 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (36176432825:ZMod 39421654451)≠1) (hx.symm.trans h)

private theorem primeValue2837 : Nat.Prime 2837 := by norm_num

private theorem primeValue2383081 : Nat.Prime 2383081 := by
  apply lucas_primality 2383081 (11:ZMod 2383081)
  · exact powViaMod 11 (2383081-1) 2383081 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 2383081-1=(2^3 * 3 * 5 * 7 * 2837:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with ((((h | h) | h) | h) | h)
    · have hq : r ∣ 2 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 11 ((2383081-1)/2) 2383081 2383080 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (2383080:ZMod 2383081)≠1) (hx.symm.trans h)
    · have hq : r ∣ 3 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue3).mp hq
      have hx := powViaMod 11 ((2383081-1)/3) 2383081 2246629 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (2246629:ZMod 2383081)≠1) (hx.symm.trans h)
    · have hq : r ∣ 5 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue5).mp hq
      have hx := powViaMod 11 ((2383081-1)/5) 2383081 3481 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (3481:ZMod 2383081)≠1) (hx.symm.trans h)
    · have hq : r ∣ 7 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue7).mp hq
      have hx := powViaMod 11 ((2383081-1)/7) 2383081 280318 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (280318:ZMod 2383081)≠1) (hx.symm.trans h)
    · have hq : r ∣ 2837 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2837).mp hq
      have hx := powViaMod 11 ((2383081-1)/2837) 2383081 1265618 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (1265618:ZMod 2383081)≠1) (hx.symm.trans h)

private theorem primeValue42180533701 : Nat.Prime 42180533701 := by
  apply lucas_primality 42180533701 (2:ZMod 42180533701)
  · exact powViaMod 2 (42180533701-1) 42180533701 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 42180533701-1=(2^2 * 3 * 5^2 * 59 * 2383081:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with ((((h | h) | h) | h) | h)
    · have hq : r ∣ 2 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 2 ((42180533701-1)/2) 42180533701 42180533700 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (42180533700:ZMod 42180533701)≠1) (hx.symm.trans h)
    · have hq : r ∣ 3 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue3).mp hq
      have hx := powViaMod 2 ((42180533701-1)/3) 42180533701 7479469866 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (7479469866:ZMod 42180533701)≠1) (hx.symm.trans h)
    · have hq : r ∣ 5 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue5).mp hq
      have hx := powViaMod 2 ((42180533701-1)/5) 42180533701 4044443864 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (4044443864:ZMod 42180533701)≠1) (hx.symm.trans h)
    · have hq : r ∣ 59 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue59).mp hq
      have hx := powViaMod 2 ((42180533701-1)/59) 42180533701 18660523015 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (18660523015:ZMod 42180533701)≠1) (hx.symm.trans h)
    · have hq : r ∣ 2383081 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2383081).mp hq
      have hx := powViaMod 2 ((42180533701-1)/2383081) 42180533701 33925746000 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (33925746000:ZMod 42180533701)≠1) (hx.symm.trans h)

private theorem primeValue2207 : Nat.Prime 2207 := by norm_num

private theorem primeValue419 : Nat.Prime 419 := by norm_num

private theorem primeValue457 : Nat.Prime 457 := by norm_num

private theorem primeValue2680763 : Nat.Prime 2680763 := by
  apply lucas_primality 2680763 (2:ZMod 2680763)
  · exact powViaMod 2 (2680763-1) 2680763 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 2680763-1=(2 * 7 * 419 * 457:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with (((h | h) | h) | h)
    · have hq : r ∣ 2 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 2 ((2680763-1)/2) 2680763 2680762 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (2680762:ZMod 2680763)≠1) (hx.symm.trans h)
    · have hq : r ∣ 7 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue7).mp hq
      have hx := powViaMod 2 ((2680763-1)/7) 2680763 881140 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (881140:ZMod 2680763)≠1) (hx.symm.trans h)
    · have hq : r ∣ 419 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue419).mp hq
      have hx := powViaMod 2 ((2680763-1)/419) 2680763 2157797 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (2157797:ZMod 2680763)≠1) (hx.symm.trans h)
    · have hq : r ∣ 457 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue457).mp hq
      have hx := powViaMod 2 ((2680763-1)/457) 2680763 2303926 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (2303926:ZMod 2680763)≠1) (hx.symm.trans h)

private theorem primeValue70997327293 : Nat.Prime 70997327293 := by
  apply lucas_primality 70997327293 (5:ZMod 70997327293)
  · exact powViaMod 5 (70997327293-1) 70997327293 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 70997327293-1=(2^2 * 3 * 2207 * 2680763:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with (((h | h) | h) | h)
    · have hq : r ∣ 2 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 5 ((70997327293-1)/2) 70997327293 70997327292 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (70997327292:ZMod 70997327293)≠1) (hx.symm.trans h)
    · have hq : r ∣ 3 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue3).mp hq
      have hx := powViaMod 5 ((70997327293-1)/3) 70997327293 29005944203 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (29005944203:ZMod 70997327293)≠1) (hx.symm.trans h)
    · have hq : r ∣ 2207 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2207).mp hq
      have hx := powViaMod 5 ((70997327293-1)/2207) 70997327293 69953555424 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (69953555424:ZMod 70997327293)≠1) (hx.symm.trans h)
    · have hq : r ∣ 2680763 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2680763).mp hq
      have hx := powViaMod 5 ((70997327293-1)/2680763) 70997327293 47214610210 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (47214610210:ZMod 70997327293)≠1) (hx.symm.trans h)

private theorem primeValue430811 : Nat.Prime 430811 := by
  apply lucas_primality 430811 (2:ZMod 430811)
  · exact powViaMod 2 (430811-1) 430811 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 430811-1=(2 * 5 * 67 * 643:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with (((h | h) | h) | h)
    · have hq : r ∣ 2 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 2 ((430811-1)/2) 430811 430810 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (430810:ZMod 430811)≠1) (hx.symm.trans h)
    · have hq : r ∣ 5 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue5).mp hq
      have hx := powViaMod 2 ((430811-1)/5) 430811 149494 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (149494:ZMod 430811)≠1) (hx.symm.trans h)
    · have hq : r ∣ 67 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue67).mp hq
      have hx := powViaMod 2 ((430811-1)/67) 430811 337471 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (337471:ZMod 430811)≠1) (hx.symm.trans h)
    · have hq : r ∣ 643 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue643).mp hq
      have hx := powViaMod 2 ((430811-1)/643) 430811 427819 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (427819:ZMod 430811)≠1) (hx.symm.trans h)

private theorem primeValue72260790653 : Nat.Prime 72260790653 := by
  apply lucas_primality 72260790653 (2:ZMod 72260790653)
  · exact powViaMod 2 (72260790653-1) 72260790653 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 72260790653-1=(2^2 * 19 * 2207 * 430811:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with (((h | h) | h) | h)
    · have hq : r ∣ 2 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 2 ((72260790653-1)/2) 72260790653 72260790652 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (72260790652:ZMod 72260790653)≠1) (hx.symm.trans h)
    · have hq : r ∣ 19 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue19).mp hq
      have hx := powViaMod 2 ((72260790653-1)/19) 72260790653 14926260510 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (14926260510:ZMod 72260790653)≠1) (hx.symm.trans h)
    · have hq : r ∣ 2207 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2207).mp hq
      have hx := powViaMod 2 ((72260790653-1)/2207) 72260790653 38423792460 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (38423792460:ZMod 72260790653)≠1) (hx.symm.trans h)
    · have hq : r ∣ 430811 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue430811).mp hq
      have hx := powViaMod 2 ((72260790653-1)/430811) 72260790653 49609989282 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (49609989282:ZMod 72260790653)≠1) (hx.symm.trans h)

private theorem primeValue11251 : Nat.Prime 11251 := by
  apply lucas_primality 11251 (13:ZMod 11251)
  · exact powViaMod 13 (11251-1) 11251 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 11251-1=(2 * 3^2 * 5^4:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with ((h | h) | h)
    · have hq : r ∣ 2 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 13 ((11251-1)/2) 11251 11250 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (11250:ZMod 11251)≠1) (hx.symm.trans h)
    · have hq : r ∣ 3 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue3).mp hq
      have hx := powViaMod 13 ((11251-1)/3) 11251 1076 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (1076:ZMod 11251)≠1) (hx.symm.trans h)
    · have hq : r ∣ 5 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue5).mp hq
      have hx := powViaMod 13 ((11251-1)/5) 11251 1350 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (1350:ZMod 11251)≠1) (hx.symm.trans h)

private theorem primeValue24007 : Nat.Prime 24007 := by
  apply lucas_primality 24007 (17:ZMod 24007)
  · exact powViaMod 17 (24007-1) 24007 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 24007-1=(2 * 3 * 4001:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with ((h | h) | h)
    · have hq : r ∣ 2 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 17 ((24007-1)/2) 24007 24006 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (24006:ZMod 24007)≠1) (hx.symm.trans h)
    · have hq : r ∣ 3 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue3).mp hq
      have hx := powViaMod 17 ((24007-1)/3) 24007 11240 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (11240:ZMod 24007)≠1) (hx.symm.trans h)
    · have hq : r ∣ 4001 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue4001).mp hq
      have hx := powViaMod 17 ((24007-1)/4001) 24007 10534 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (10534:ZMod 24007)≠1) (hx.symm.trans h)

private theorem primeValue111822541399 : Nat.Prime 111822541399 := by
  apply lucas_primality 111822541399 (7:ZMod 111822541399)
  · exact powViaMod 7 (111822541399-1) 111822541399 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 111822541399-1=(2 * 3^2 * 23 * 11251 * 24007:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with ((((h | h) | h) | h) | h)
    · have hq : r ∣ 2 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 7 ((111822541399-1)/2) 111822541399 111822541398 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (111822541398:ZMod 111822541399)≠1) (hx.symm.trans h)
    · have hq : r ∣ 3 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue3).mp hq
      have hx := powViaMod 7 ((111822541399-1)/3) 111822541399 81877498924 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (81877498924:ZMod 111822541399)≠1) (hx.symm.trans h)
    · have hq : r ∣ 23 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue23).mp hq
      have hx := powViaMod 7 ((111822541399-1)/23) 111822541399 76669101482 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (76669101482:ZMod 111822541399)≠1) (hx.symm.trans h)
    · have hq : r ∣ 11251 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue11251).mp hq
      have hx := powViaMod 7 ((111822541399-1)/11251) 111822541399 65774277157 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (65774277157:ZMod 111822541399)≠1) (hx.symm.trans h)
    · have hq : r ∣ 24007 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue24007).mp hq
      have hx := powViaMod 7 ((111822541399-1)/24007) 111822541399 39911675112 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (39911675112:ZMod 111822541399)≠1) (hx.symm.trans h)

private theorem primeValue58771 : Nat.Prime 58771 := by
  apply lucas_primality 58771 (11:ZMod 58771)
  · exact powViaMod 11 (58771-1) 58771 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 58771-1=(2 * 3^2 * 5 * 653:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with (((h | h) | h) | h)
    · have hq : r ∣ 2 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 11 ((58771-1)/2) 58771 58770 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (58770:ZMod 58771)≠1) (hx.symm.trans h)
    · have hq : r ∣ 3 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue3).mp hq
      have hx := powViaMod 11 ((58771-1)/3) 58771 4135 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (4135:ZMod 58771)≠1) (hx.symm.trans h)
    · have hq : r ∣ 5 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue5).mp hq
      have hx := powViaMod 11 ((58771-1)/5) 58771 5184 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (5184:ZMod 58771)≠1) (hx.symm.trans h)
    · have hq : r ∣ 653 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue653).mp hq
      have hx := powViaMod 11 ((58771-1)/653) 58771 28316 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (28316:ZMod 58771)≠1) (hx.symm.trans h)

private theorem primeValue139314069577 : Nat.Prime 139314069577 := by
  apply lucas_primality 139314069577 (5:ZMod 139314069577)
  · exact powViaMod 5 (139314069577-1) 139314069577 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 139314069577-1=(2^3 * 3^2 * 11 * 41 * 73 * 58771:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with (((((h | h) | h) | h) | h) | h)
    · have hq : r ∣ 2 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 5 ((139314069577-1)/2) 139314069577 139314069576 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (139314069576:ZMod 139314069577)≠1) (hx.symm.trans h)
    · have hq : r ∣ 3 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue3).mp hq
      have hx := powViaMod 5 ((139314069577-1)/3) 139314069577 44036876014 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (44036876014:ZMod 139314069577)≠1) (hx.symm.trans h)
    · have hq : r ∣ 11 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue11).mp hq
      have hx := powViaMod 5 ((139314069577-1)/11) 139314069577 21577339378 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (21577339378:ZMod 139314069577)≠1) (hx.symm.trans h)
    · have hq : r ∣ 41 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue41).mp hq
      have hx := powViaMod 5 ((139314069577-1)/41) 139314069577 9740782040 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (9740782040:ZMod 139314069577)≠1) (hx.symm.trans h)
    · have hq : r ∣ 73 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue73).mp hq
      have hx := powViaMod 5 ((139314069577-1)/73) 139314069577 8825985720 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (8825985720:ZMod 139314069577)≠1) (hx.symm.trans h)
    · have hq : r ∣ 58771 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue58771).mp hq
      have hx := powViaMod 5 ((139314069577-1)/58771) 139314069577 14303853780 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (14303853780:ZMod 139314069577)≠1) (hx.symm.trans h)

private theorem primeValue537941 : Nat.Prime 537941 := by
  apply lucas_primality 537941 (3:ZMod 537941)
  · exact powViaMod 3 (537941-1) 537941 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 537941-1=(2^2 * 5 * 13 * 2069:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with (((h | h) | h) | h)
    · have hq : r ∣ 2 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 3 ((537941-1)/2) 537941 537940 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (537940:ZMod 537941)≠1) (hx.symm.trans h)
    · have hq : r ∣ 5 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue5).mp hq
      have hx := powViaMod 3 ((537941-1)/5) 537941 132717 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (132717:ZMod 537941)≠1) (hx.symm.trans h)
    · have hq : r ∣ 13 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue13).mp hq
      have hx := powViaMod 3 ((537941-1)/13) 537941 426072 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (426072:ZMod 537941)≠1) (hx.symm.trans h)
    · have hq : r ∣ 2069 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2069).mp hq
      have hx := powViaMod 3 ((537941-1)/2069) 537941 454277 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (454277:ZMod 537941)≠1) (hx.symm.trans h)

private theorem primeValue164206490251 : Nat.Prime 164206490251 := by
  apply lucas_primality 164206490251 (11:ZMod 164206490251)
  · exact powViaMod 11 (164206490251-1) 164206490251 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 164206490251-1=(2 * 3 * 5^3 * 11 * 37 * 537941:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with (((((h | h) | h) | h) | h) | h)
    · have hq : r ∣ 2 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 11 ((164206490251-1)/2) 164206490251 164206490250 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (164206490250:ZMod 164206490251)≠1) (hx.symm.trans h)
    · have hq : r ∣ 3 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue3).mp hq
      have hx := powViaMod 11 ((164206490251-1)/3) 164206490251 16420689547 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (16420689547:ZMod 164206490251)≠1) (hx.symm.trans h)
    · have hq : r ∣ 5 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue5).mp hq
      have hx := powViaMod 11 ((164206490251-1)/5) 164206490251 145005951003 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (145005951003:ZMod 164206490251)≠1) (hx.symm.trans h)
    · have hq : r ∣ 11 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue11).mp hq
      have hx := powViaMod 11 ((164206490251-1)/11) 164206490251 5772551047 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (5772551047:ZMod 164206490251)≠1) (hx.symm.trans h)
    · have hq : r ∣ 37 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue37).mp hq
      have hx := powViaMod 11 ((164206490251-1)/37) 164206490251 126409177165 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (126409177165:ZMod 164206490251)≠1) (hx.symm.trans h)
    · have hq : r ∣ 537941 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue537941).mp hq
      have hx := powViaMod 11 ((164206490251-1)/537941) 164206490251 31340097562 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (31340097562:ZMod 164206490251)≠1) (hx.symm.trans h)

private theorem primeValue719 : Nat.Prime 719 := by norm_num

private theorem primeValue1153 : Nat.Prime 1153 := by norm_num

private theorem primeValue2237 : Nat.Prime 2237 := by norm_num

private theorem primeValue229956593717 : Nat.Prime 229956593717 := by
  apply lucas_primality 229956593717 (2:ZMod 229956593717)
  · exact powViaMod 2 (229956593717-1) 229956593717 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 229956593717-1=(2^2 * 31 * 719 * 1153 * 2237:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with ((((h | h) | h) | h) | h)
    · have hq : r ∣ 2 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 2 ((229956593717-1)/2) 229956593717 229956593716 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (229956593716:ZMod 229956593717)≠1) (hx.symm.trans h)
    · have hq : r ∣ 31 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue31).mp hq
      have hx := powViaMod 2 ((229956593717-1)/31) 229956593717 58887094514 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (58887094514:ZMod 229956593717)≠1) (hx.symm.trans h)
    · have hq : r ∣ 719 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue719).mp hq
      have hx := powViaMod 2 ((229956593717-1)/719) 229956593717 213353676192 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (213353676192:ZMod 229956593717)≠1) (hx.symm.trans h)
    · have hq : r ∣ 1153 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue1153).mp hq
      have hx := powViaMod 2 ((229956593717-1)/1153) 229956593717 83663311835 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (83663311835:ZMod 229956593717)≠1) (hx.symm.trans h)
    · have hq : r ∣ 2237 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2237).mp hq
      have hx := powViaMod 2 ((229956593717-1)/2237) 229956593717 66617836135 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (66617836135:ZMod 229956593717)≠1) (hx.symm.trans h)

private theorem primeValue1831 : Nat.Prime 1831 := by norm_num

private theorem primeValue7851329 : Nat.Prime 7851329 := by
  apply lucas_primality 7851329 (3:ZMod 7851329)
  · exact powViaMod 3 (7851329-1) 7851329 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 7851329-1=(2^6 * 67 * 1831:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with ((h | h) | h)
    · have hq : r ∣ 2 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 3 ((7851329-1)/2) 7851329 7851328 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (7851328:ZMod 7851329)≠1) (hx.symm.trans h)
    · have hq : r ∣ 67 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue67).mp hq
      have hx := powViaMod 3 ((7851329-1)/67) 7851329 3947490 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (3947490:ZMod 7851329)≠1) (hx.symm.trans h)
    · have hq : r ∣ 1831 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue1831).mp hq
      have hx := powViaMod 3 ((7851329-1)/1831) 7851329 3351907 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (3351907:ZMod 7851329)≠1) (hx.symm.trans h)

private theorem primeValue11211697813 : Nat.Prime 11211697813 := by
  apply lucas_primality 11211697813 (2:ZMod 11211697813)
  · exact powViaMod 2 (11211697813-1) 11211697813 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 11211697813-1=(2^2 * 3 * 7 * 17 * 7851329:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with ((((h | h) | h) | h) | h)
    · have hq : r ∣ 2 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 2 ((11211697813-1)/2) 11211697813 11211697812 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (11211697812:ZMod 11211697813)≠1) (hx.symm.trans h)
    · have hq : r ∣ 3 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue3).mp hq
      have hx := powViaMod 2 ((11211697813-1)/3) 11211697813 8867958216 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (8867958216:ZMod 11211697813)≠1) (hx.symm.trans h)
    · have hq : r ∣ 7 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue7).mp hq
      have hx := powViaMod 2 ((11211697813-1)/7) 11211697813 6977837564 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (6977837564:ZMod 11211697813)≠1) (hx.symm.trans h)
    · have hq : r ∣ 17 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue17).mp hq
      have hx := powViaMod 2 ((11211697813-1)/17) 11211697813 2236704017 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (2236704017:ZMod 11211697813)≠1) (hx.symm.trans h)
    · have hq : r ∣ 7851329 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue7851329).mp hq
      have hx := powViaMod 2 ((11211697813-1)/7851329) 11211697813 1584499271 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (1584499271:ZMod 11211697813)≠1) (hx.symm.trans h)

private theorem primeValue246657351887 : Nat.Prime 246657351887 := by
  apply lucas_primality 246657351887 (5:ZMod 246657351887)
  · exact powViaMod 5 (246657351887-1) 246657351887 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 246657351887-1=(2 * 11 * 11211697813:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with ((h | h) | h)
    · have hq : r ∣ 2 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 5 ((246657351887-1)/2) 246657351887 246657351886 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (246657351886:ZMod 246657351887)≠1) (hx.symm.trans h)
    · have hq : r ∣ 11 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue11).mp hq
      have hx := powViaMod 5 ((246657351887-1)/11) 246657351887 205878434846 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (205878434846:ZMod 246657351887)≠1) (hx.symm.trans h)
    · have hq : r ∣ 11211697813 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue11211697813).mp hq
      have hx := powViaMod 5 ((246657351887-1)/11211697813) 246657351887 242485027770 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (242485027770:ZMod 246657351887)≠1) (hx.symm.trans h)

private theorem primeValue173 : Nat.Prime 173 := by norm_num

private theorem primeValue40454321 : Nat.Prime 40454321 := by
  apply lucas_primality 40454321 (3:ZMod 40454321)
  · exact powViaMod 3 (40454321-1) 40454321 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 40454321-1=(2^4 * 5 * 37 * 79 * 173:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with ((((h | h) | h) | h) | h)
    · have hq : r ∣ 2 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 3 ((40454321-1)/2) 40454321 40454320 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (40454320:ZMod 40454321)≠1) (hx.symm.trans h)
    · have hq : r ∣ 5 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue5).mp hq
      have hx := powViaMod 3 ((40454321-1)/5) 40454321 6400 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (6400:ZMod 40454321)≠1) (hx.symm.trans h)
    · have hq : r ∣ 37 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue37).mp hq
      have hx := powViaMod 3 ((40454321-1)/37) 40454321 974651 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (974651:ZMod 40454321)≠1) (hx.symm.trans h)
    · have hq : r ∣ 79 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue79).mp hq
      have hx := powViaMod 3 ((40454321-1)/79) 40454321 36325722 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (36325722:ZMod 40454321)≠1) (hx.symm.trans h)
    · have hq : r ∣ 173 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue173).mp hq
      have hx := powViaMod 3 ((40454321-1)/173) 40454321 8102336 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (8102336:ZMod 40454321)≠1) (hx.symm.trans h)

private theorem primeValue262144000081 : Nat.Prime 262144000081 := by
  apply lucas_primality 262144000081 (7:ZMod 262144000081)
  · exact powViaMod 7 (262144000081-1) 262144000081 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 262144000081-1=(2^4 * 3^4 * 5 * 40454321:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with (((h | h) | h) | h)
    · have hq : r ∣ 2 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 7 ((262144000081-1)/2) 262144000081 262144000080 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (262144000080:ZMod 262144000081)≠1) (hx.symm.trans h)
    · have hq : r ∣ 3 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue3).mp hq
      have hx := powViaMod 7 ((262144000081-1)/3) 262144000081 147797643940 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (147797643940:ZMod 262144000081)≠1) (hx.symm.trans h)
    · have hq : r ∣ 5 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue5).mp hq
      have hx := powViaMod 7 ((262144000081-1)/5) 262144000081 209967897907 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (209967897907:ZMod 262144000081)≠1) (hx.symm.trans h)
    · have hq : r ∣ 40454321 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue40454321).mp hq
      have hx := powViaMod 7 ((262144000081-1)/40454321) 262144000081 57491863783 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (57491863783:ZMod 262144000081)≠1) (hx.symm.trans h)

private theorem primeValue2381 : Nat.Prime 2381 := by norm_num

private theorem primeValue42859 : Nat.Prime 42859 := by
  apply lucas_primality 42859 (10:ZMod 42859)
  · exact powViaMod 10 (42859-1) 42859 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 42859-1=(2 * 3^2 * 2381:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with ((h | h) | h)
    · have hq : r ∣ 2 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 10 ((42859-1)/2) 42859 42858 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (42858:ZMod 42859)≠1) (hx.symm.trans h)
    · have hq : r ∣ 3 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue3).mp hq
      have hx := powViaMod 10 ((42859-1)/3) 42859 35283 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (35283:ZMod 42859)≠1) (hx.symm.trans h)
    · have hq : r ∣ 2381 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2381).mp hq
      have hx := powViaMod 10 ((42859-1)/2381) 42859 5935 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (5935:ZMod 42859)≠1) (hx.symm.trans h)

private theorem primeValue10286161 : Nat.Prime 10286161 := by
  apply lucas_primality 10286161 (11:ZMod 10286161)
  · exact powViaMod 11 (10286161-1) 10286161 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 10286161-1=(2^4 * 3 * 5 * 42859:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with (((h | h) | h) | h)
    · have hq : r ∣ 2 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 11 ((10286161-1)/2) 10286161 10286160 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (10286160:ZMod 10286161)≠1) (hx.symm.trans h)
    · have hq : r ∣ 3 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue3).mp hq
      have hx := powViaMod 11 ((10286161-1)/3) 10286161 8893735 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (8893735:ZMod 10286161)≠1) (hx.symm.trans h)
    · have hq : r ∣ 5 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue5).mp hq
      have hx := powViaMod 11 ((10286161-1)/5) 10286161 293443 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (293443:ZMod 10286161)≠1) (hx.symm.trans h)
    · have hq : r ∣ 42859 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue42859).mp hq
      have hx := powViaMod 11 ((10286161-1)/42859) 10286161 8876300 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (8876300:ZMod 10286161)≠1) (hx.symm.trans h)

private theorem primeValue333333333367 : Nat.Prime 333333333367 := by
  apply lucas_primality 333333333367 (3:ZMod 333333333367)
  · exact powViaMod 3 (333333333367-1) 333333333367 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 333333333367-1=(2 * 3 * 11 * 491 * 10286161:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with ((((h | h) | h) | h) | h)
    · have hq : r ∣ 2 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 3 ((333333333367-1)/2) 333333333367 333333333366 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (333333333366:ZMod 333333333367)≠1) (hx.symm.trans h)
    · have hq : r ∣ 3 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue3).mp hq
      have hx := powViaMod 3 ((333333333367-1)/3) 333333333367 202145332482 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (202145332482:ZMod 333333333367)≠1) (hx.symm.trans h)
    · have hq : r ∣ 11 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue11).mp hq
      have hx := powViaMod 3 ((333333333367-1)/11) 333333333367 308270528307 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (308270528307:ZMod 333333333367)≠1) (hx.symm.trans h)
    · have hq : r ∣ 491 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue491).mp hq
      have hx := powViaMod 3 ((333333333367-1)/491) 333333333367 6187103182 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (6187103182:ZMod 333333333367)≠1) (hx.symm.trans h)
    · have hq : r ∣ 10286161 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue10286161).mp hq
      have hx := powViaMod 3 ((333333333367-1)/10286161) 333333333367 54731084791 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (54731084791:ZMod 333333333367)≠1) (hx.symm.trans h)

private theorem primeValue12503 : Nat.Prime 12503 := by
  apply lucas_primality 12503 (5:ZMod 12503)
  · exact powViaMod 5 (12503-1) 12503 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 12503-1=(2 * 7 * 19 * 47:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with (((h | h) | h) | h)
    · have hq : r ∣ 2 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 5 ((12503-1)/2) 12503 12502 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (12502:ZMod 12503)≠1) (hx.symm.trans h)
    · have hq : r ∣ 7 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue7).mp hq
      have hx := powViaMod 5 ((12503-1)/7) 12503 4693 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (4693:ZMod 12503)≠1) (hx.symm.trans h)
    · have hq : r ∣ 19 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue19).mp hq
      have hx := powViaMod 5 ((12503-1)/19) 12503 8978 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (8978:ZMod 12503)≠1) (hx.symm.trans h)
    · have hq : r ∣ 47 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue47).mp hq
      have hx := powViaMod 5 ((12503-1)/47) 12503 3219 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (3219:ZMod 12503)≠1) (hx.symm.trans h)

private theorem primeValue375091 : Nat.Prime 375091 := by
  apply lucas_primality 375091 (2:ZMod 375091)
  · exact powViaMod 2 (375091-1) 375091 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 375091-1=(2 * 3 * 5 * 12503:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with (((h | h) | h) | h)
    · have hq : r ∣ 2 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 2 ((375091-1)/2) 375091 375090 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (375090:ZMod 375091)≠1) (hx.symm.trans h)
    · have hq : r ∣ 3 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue3).mp hq
      have hx := powViaMod 2 ((375091-1)/3) 375091 240170 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (240170:ZMod 375091)≠1) (hx.symm.trans h)
    · have hq : r ∣ 5 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue5).mp hq
      have hx := powViaMod 2 ((375091-1)/5) 375091 91679 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (91679:ZMod 375091)≠1) (hx.symm.trans h)
    · have hq : r ∣ 12503 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue12503).mp hq
      have hx := powViaMod 2 ((375091-1)/12503) 375091 231382 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (231382:ZMod 375091)≠1) (hx.symm.trans h)

private theorem primeValue433626201097 : Nat.Prime 433626201097 := by
  apply lucas_primality 433626201097 (7:ZMod 433626201097)
  · exact powViaMod 7 (433626201097-1) 433626201097 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 433626201097-1=(2^3 * 3 * 11 * 29 * 151 * 375091:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with (((((h | h) | h) | h) | h) | h)
    · have hq : r ∣ 2 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 7 ((433626201097-1)/2) 433626201097 433626201096 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (433626201096:ZMod 433626201097)≠1) (hx.symm.trans h)
    · have hq : r ∣ 3 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue3).mp hq
      have hx := powViaMod 7 ((433626201097-1)/3) 433626201097 197512082317 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (197512082317:ZMod 433626201097)≠1) (hx.symm.trans h)
    · have hq : r ∣ 11 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue11).mp hq
      have hx := powViaMod 7 ((433626201097-1)/11) 433626201097 118052670083 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (118052670083:ZMod 433626201097)≠1) (hx.symm.trans h)
    · have hq : r ∣ 29 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue29).mp hq
      have hx := powViaMod 7 ((433626201097-1)/29) 433626201097 322462827213 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (322462827213:ZMod 433626201097)≠1) (hx.symm.trans h)
    · have hq : r ∣ 151 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue151).mp hq
      have hx := powViaMod 7 ((433626201097-1)/151) 433626201097 364798673810 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (364798673810:ZMod 433626201097)≠1) (hx.symm.trans h)
    · have hq : r ∣ 375091 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue375091).mp hq
      have hx := powViaMod 7 ((433626201097-1)/375091) 433626201097 118686278318 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (118686278318:ZMod 433626201097)≠1) (hx.symm.trans h)

private theorem primeValue701 : Nat.Prime 701 := by norm_num

private theorem primeValue841801 : Nat.Prime 841801 := by
  apply lucas_primality 841801 (34:ZMod 841801)
  · exact powViaMod 34 (841801-1) 841801 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 841801-1=(2^3 * 3 * 5^2 * 23 * 61:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with ((((h | h) | h) | h) | h)
    · have hq : r ∣ 2 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 34 ((841801-1)/2) 841801 841800 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (841800:ZMod 841801)≠1) (hx.symm.trans h)
    · have hq : r ∣ 3 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue3).mp hq
      have hx := powViaMod 34 ((841801-1)/3) 841801 4204 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (4204:ZMod 841801)≠1) (hx.symm.trans h)
    · have hq : r ∣ 5 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue5).mp hq
      have hx := powViaMod 34 ((841801-1)/5) 841801 789286 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (789286:ZMod 841801)≠1) (hx.symm.trans h)
    · have hq : r ∣ 23 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue23).mp hq
      have hx := powViaMod 34 ((841801-1)/23) 841801 364051 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (364051:ZMod 841801)≠1) (hx.symm.trans h)
    · have hq : r ∣ 61 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue61).mp hq
      have hx := powViaMod 34 ((841801-1)/61) 841801 101688 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (101688:ZMod 841801)≠1) (hx.symm.trans h)

private theorem primeValue442576875751 : Nat.Prime 442576875751 := by
  apply lucas_primality 442576875751 (6:ZMod 442576875751)
  · exact powViaMod 6 (442576875751-1) 442576875751 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 442576875751-1=(2 * 3 * 5^3 * 701 * 841801:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with ((((h | h) | h) | h) | h)
    · have hq : r ∣ 2 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 6 ((442576875751-1)/2) 442576875751 442576875750 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (442576875750:ZMod 442576875751)≠1) (hx.symm.trans h)
    · have hq : r ∣ 3 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue3).mp hq
      have hx := powViaMod 6 ((442576875751-1)/3) 442576875751 123795410290 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (123795410290:ZMod 442576875751)≠1) (hx.symm.trans h)
    · have hq : r ∣ 5 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue5).mp hq
      have hx := powViaMod 6 ((442576875751-1)/5) 442576875751 393893273651 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (393893273651:ZMod 442576875751)≠1) (hx.symm.trans h)
    · have hq : r ∣ 701 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue701).mp hq
      have hx := powViaMod 6 ((442576875751-1)/701) 442576875751 257889579170 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (257889579170:ZMod 442576875751)≠1) (hx.symm.trans h)
    · have hq : r ∣ 841801 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue841801).mp hq
      have hx := powViaMod 6 ((442576875751-1)/841801) 442576875751 347237778531 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (347237778531:ZMod 442576875751)≠1) (hx.symm.trans h)

private theorem primeValue4357 : Nat.Prime 4357 := by norm_num

private theorem primeValue78427 : Nat.Prime 78427 := by
  apply lucas_primality 78427 (3:ZMod 78427)
  · exact powViaMod 3 (78427-1) 78427 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 78427-1=(2 * 3^2 * 4357:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with ((h | h) | h)
    · have hq : r ∣ 2 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 3 ((78427-1)/2) 78427 78426 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (78426:ZMod 78427)≠1) (hx.symm.trans h)
    · have hq : r ∣ 3 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue3).mp hq
      have hx := powViaMod 3 ((78427-1)/3) 78427 65402 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (65402:ZMod 78427)≠1) (hx.symm.trans h)
    · have hq : r ∣ 4357 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue4357).mp hq
      have hx := powViaMod 3 ((78427-1)/4357) 78427 69536 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (69536:ZMod 78427)≠1) (hx.symm.trans h)

private theorem primeValue1215461647 : Nat.Prime 1215461647 := by
  apply lucas_primality 1215461647 (3:ZMod 1215461647)
  · exact powViaMod 3 (1215461647-1) 1215461647 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 1215461647-1=(2 * 3^3 * 7 * 41 * 78427:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with ((((h | h) | h) | h) | h)
    · have hq : r ∣ 2 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 3 ((1215461647-1)/2) 1215461647 1215461646 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (1215461646:ZMod 1215461647)≠1) (hx.symm.trans h)
    · have hq : r ∣ 3 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue3).mp hq
      have hx := powViaMod 3 ((1215461647-1)/3) 1215461647 444604188 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (444604188:ZMod 1215461647)≠1) (hx.symm.trans h)
    · have hq : r ∣ 7 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue7).mp hq
      have hx := powViaMod 3 ((1215461647-1)/7) 1215461647 770415715 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (770415715:ZMod 1215461647)≠1) (hx.symm.trans h)
    · have hq : r ∣ 41 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue41).mp hq
      have hx := powViaMod 3 ((1215461647-1)/41) 1215461647 314159992 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (314159992:ZMod 1215461647)≠1) (hx.symm.trans h)
    · have hq : r ∣ 78427 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue78427).mp hq
      have hx := powViaMod 3 ((1215461647-1)/78427) 1215461647 842233314 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (842233314:ZMod 1215461647)≠1) (hx.symm.trans h)

private theorem primeValue2404183137767 : Nat.Prime 2404183137767 := by
  apply lucas_primality 2404183137767 (5:ZMod 2404183137767)
  · exact powViaMod 5 (2404183137767-1) 2404183137767 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 2404183137767-1=(2 * 23 * 43 * 1215461647:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with (((h | h) | h) | h)
    · have hq : r ∣ 2 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 5 ((2404183137767-1)/2) 2404183137767 2404183137766 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (2404183137766:ZMod 2404183137767)≠1) (hx.symm.trans h)
    · have hq : r ∣ 23 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue23).mp hq
      have hx := powViaMod 5 ((2404183137767-1)/23) 2404183137767 2305544125624 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (2305544125624:ZMod 2404183137767)≠1) (hx.symm.trans h)
    · have hq : r ∣ 43 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue43).mp hq
      have hx := powViaMod 5 ((2404183137767-1)/43) 2404183137767 131447440825 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (131447440825:ZMod 2404183137767)≠1) (hx.symm.trans h)
    · have hq : r ∣ 1215461647 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue1215461647).mp hq
      have hx := powViaMod 5 ((2404183137767-1)/1215461647) 2404183137767 963060977715 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (963060977715:ZMod 2404183137767)≠1) (hx.symm.trans h)

private theorem primeValue1231 : Nat.Prime 1231 := by norm_num

private theorem primeValue86171 : Nat.Prime 86171 := by
  apply lucas_primality 86171 (7:ZMod 86171)
  · exact powViaMod 7 (86171-1) 86171 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 86171-1=(2 * 5 * 7 * 1231:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with (((h | h) | h) | h)
    · have hq : r ∣ 2 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 7 ((86171-1)/2) 86171 86170 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (86170:ZMod 86171)≠1) (hx.symm.trans h)
    · have hq : r ∣ 5 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue5).mp hq
      have hx := powViaMod 7 ((86171-1)/5) 86171 57123 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (57123:ZMod 86171)≠1) (hx.symm.trans h)
    · have hq : r ∣ 7 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue7).mp hq
      have hx := powViaMod 7 ((86171-1)/7) 86171 52258 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (52258:ZMod 86171)≠1) (hx.symm.trans h)
    · have hq : r ∣ 1231 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue1231).mp hq
      have hx := powViaMod 7 ((86171-1)/1231) 86171 43719 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (43719:ZMod 86171)≠1) (hx.symm.trans h)

private theorem primeValue4398046511233 : Nat.Prime 4398046511233 := by
  apply lucas_primality 4398046511233 (5:ZMod 4398046511233)
  · exact powViaMod 5 (4398046511233-1) 4398046511233 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 4398046511233-1=(2^7 * 3 * 11 * 43 * 281 * 86171:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with (((((h | h) | h) | h) | h) | h)
    · have hq : r ∣ 2 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 5 ((4398046511233-1)/2) 4398046511233 4398046511232 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (4398046511232:ZMod 4398046511233)≠1) (hx.symm.trans h)
    · have hq : r ∣ 3 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue3).mp hq
      have hx := powViaMod 5 ((4398046511233-1)/3) 4398046511233 848043740348 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (848043740348:ZMod 4398046511233)≠1) (hx.symm.trans h)
    · have hq : r ∣ 11 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue11).mp hq
      have hx := powViaMod 5 ((4398046511233-1)/11) 4398046511233 163854317246 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (163854317246:ZMod 4398046511233)≠1) (hx.symm.trans h)
    · have hq : r ∣ 43 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue43).mp hq
      have hx := powViaMod 5 ((4398046511233-1)/43) 4398046511233 2407905484953 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (2407905484953:ZMod 4398046511233)≠1) (hx.symm.trans h)
    · have hq : r ∣ 281 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue281).mp hq
      have hx := powViaMod 5 ((4398046511233-1)/281) 4398046511233 105183184390 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (105183184390:ZMod 4398046511233)≠1) (hx.symm.trans h)
    · have hq : r ∣ 86171 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue86171).mp hq
      have hx := powViaMod 5 ((4398046511233-1)/86171) 4398046511233 74363807741 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (74363807741:ZMod 4398046511233)≠1) (hx.symm.trans h)

private theorem primeValue35747 : Nat.Prime 35747 := by
  apply lucas_primality 35747 (2:ZMod 35747)
  · exact powViaMod 2 (35747-1) 35747 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 35747-1=(2 * 61 * 293:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with ((h | h) | h)
    · have hq : r ∣ 2 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 2 ((35747-1)/2) 35747 35746 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (35746:ZMod 35747)≠1) (hx.symm.trans h)
    · have hq : r ∣ 61 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue61).mp hq
      have hx := powViaMod 2 ((35747-1)/61) 35747 4789 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (4789:ZMod 35747)≠1) (hx.symm.trans h)
    · have hq : r ∣ 293 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue293).mp hq
      have hx := powViaMod 2 ((35747-1)/293) 35747 20170 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (20170:ZMod 35747)≠1) (hx.symm.trans h)

private theorem primeValue34817579 : Nat.Prime 34817579 := by
  apply lucas_primality 34817579 (2:ZMod 34817579)
  · exact powViaMod 2 (34817579-1) 34817579 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 34817579-1=(2 * 487 * 35747:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with ((h | h) | h)
    · have hq : r ∣ 2 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 2 ((34817579-1)/2) 34817579 34817578 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (34817578:ZMod 34817579)≠1) (hx.symm.trans h)
    · have hq : r ∣ 487 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue487).mp hq
      have hx := powViaMod 2 ((34817579-1)/487) 34817579 31184000 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (31184000:ZMod 34817579)≠1) (hx.symm.trans h)
    · have hq : r ∣ 35747 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue35747).mp hq
      have hx := powViaMod 2 ((34817579-1)/35747) 34817579 19288441 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (19288441:ZMod 34817579)≠1) (hx.symm.trans h)

private theorem primeValue4446344108617 : Nat.Prime 4446344108617 := by
  apply lucas_primality 4446344108617 (5:ZMod 4446344108617)
  · exact powViaMod 5 (4446344108617-1) 4446344108617 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 4446344108617-1=(2^3 * 3 * 17 * 313 * 34817579:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with ((((h | h) | h) | h) | h)
    · have hq : r ∣ 2 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 5 ((4446344108617-1)/2) 4446344108617 4446344108616 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (4446344108616:ZMod 4446344108617)≠1) (hx.symm.trans h)
    · have hq : r ∣ 3 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue3).mp hq
      have hx := powViaMod 5 ((4446344108617-1)/3) 4446344108617 2506619228283 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (2506619228283:ZMod 4446344108617)≠1) (hx.symm.trans h)
    · have hq : r ∣ 17 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue17).mp hq
      have hx := powViaMod 5 ((4446344108617-1)/17) 4446344108617 1579792323896 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (1579792323896:ZMod 4446344108617)≠1) (hx.symm.trans h)
    · have hq : r ∣ 313 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue313).mp hq
      have hx := powViaMod 5 ((4446344108617-1)/313) 4446344108617 985534029434 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (985534029434:ZMod 4446344108617)≠1) (hx.symm.trans h)
    · have hq : r ∣ 34817579 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue34817579).mp hq
      have hx := powViaMod 5 ((4446344108617-1)/34817579) 4446344108617 3272308298378 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (3272308298378:ZMod 4446344108617)≠1) (hx.symm.trans h)

private theorem primeValue20533 : Nat.Prime 20533 := by
  apply lucas_primality 20533 (2:ZMod 20533)
  · exact powViaMod 2 (20533-1) 20533 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 20533-1=(2^2 * 3 * 29 * 59:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with (((h | h) | h) | h)
    · have hq : r ∣ 2 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 2 ((20533-1)/2) 20533 20532 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (20532:ZMod 20533)≠1) (hx.symm.trans h)
    · have hq : r ∣ 3 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue3).mp hq
      have hx := powViaMod 2 ((20533-1)/3) 20533 1627 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (1627:ZMod 20533)≠1) (hx.symm.trans h)
    · have hq : r ∣ 29 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue29).mp hq
      have hx := powViaMod 2 ((20533-1)/29) 20533 13071 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (13071:ZMod 20533)≠1) (hx.symm.trans h)
    · have hq : r ∣ 59 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue59).mp hq
      have hx := powViaMod 2 ((20533-1)/59) 20533 17850 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (17850:ZMod 20533)≠1) (hx.symm.trans h)

private theorem primeValue443 : Nat.Prime 443 := by norm_num

private theorem primeValue4675423 : Nat.Prime 4675423 := by
  apply lucas_primality 4675423 (5:ZMod 4675423)
  · exact powViaMod 5 (4675423-1) 4675423 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 4675423-1=(2 * 3 * 443 * 1759:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with (((h | h) | h) | h)
    · have hq : r ∣ 2 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 5 ((4675423-1)/2) 4675423 4675422 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (4675422:ZMod 4675423)≠1) (hx.symm.trans h)
    · have hq : r ∣ 3 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue3).mp hq
      have hx := powViaMod 5 ((4675423-1)/3) 4675423 4298498 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (4298498:ZMod 4675423)≠1) (hx.symm.trans h)
    · have hq : r ∣ 443 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue443).mp hq
      have hx := powViaMod 5 ((4675423-1)/443) 4675423 2971486 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (2971486:ZMod 4675423)≠1) (hx.symm.trans h)
    · have hq : r ∣ 1759 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue1759).mp hq
      have hx := powViaMod 5 ((4675423-1)/1759) 4675423 2978767 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (2978767:ZMod 4675423)≠1) (hx.symm.trans h)

private theorem primeValue4992023943869 : Nat.Prime 4992023943869 := by
  apply lucas_primality 4992023943869 (2:ZMod 4992023943869)
  · exact powViaMod 2 (4992023943869-1) 4992023943869 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 4992023943869-1=(2^2 * 13 * 20533 * 4675423:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with (((h | h) | h) | h)
    · have hq : r ∣ 2 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 2 ((4992023943869-1)/2) 4992023943869 4992023943868 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (4992023943868:ZMod 4992023943869)≠1) (hx.symm.trans h)
    · have hq : r ∣ 13 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue13).mp hq
      have hx := powViaMod 2 ((4992023943869-1)/13) 4992023943869 3826541744147 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (3826541744147:ZMod 4992023943869)≠1) (hx.symm.trans h)
    · have hq : r ∣ 20533 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue20533).mp hq
      have hx := powViaMod 2 ((4992023943869-1)/20533) 4992023943869 4332621684387 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (4332621684387:ZMod 4992023943869)≠1) (hx.symm.trans h)
    · have hq : r ∣ 4675423 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue4675423).mp hq
      have hx := powViaMod 2 ((4992023943869-1)/4675423) 4992023943869 2097073507654 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (2097073507654:ZMod 4992023943869)≠1) (hx.symm.trans h)

private theorem primeValue9941 : Nat.Prime 9941 := by norm_num

private theorem primeValue392470681 : Nat.Prime 392470681 := by
  apply lucas_primality 392470681 (19:ZMod 392470681)
  · exact powViaMod 19 (392470681-1) 392470681 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 392470681-1=(2^3 * 3 * 5 * 7 * 47 * 9941:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with (((((h | h) | h) | h) | h) | h)
    · have hq : r ∣ 2 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 19 ((392470681-1)/2) 392470681 392470680 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (392470680:ZMod 392470681)≠1) (hx.symm.trans h)
    · have hq : r ∣ 3 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue3).mp hq
      have hx := powViaMod 19 ((392470681-1)/3) 392470681 354965067 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (354965067:ZMod 392470681)≠1) (hx.symm.trans h)
    · have hq : r ∣ 5 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue5).mp hq
      have hx := powViaMod 19 ((392470681-1)/5) 392470681 2783480 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (2783480:ZMod 392470681)≠1) (hx.symm.trans h)
    · have hq : r ∣ 7 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue7).mp hq
      have hx := powViaMod 19 ((392470681-1)/7) 392470681 10553594 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (10553594:ZMod 392470681)≠1) (hx.symm.trans h)
    · have hq : r ∣ 47 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue47).mp hq
      have hx := powViaMod 19 ((392470681-1)/47) 392470681 120204684 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (120204684:ZMod 392470681)≠1) (hx.symm.trans h)
    · have hq : r ∣ 9941 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue9941).mp hq
      have hx := powViaMod 19 ((392470681-1)/9941) 392470681 358525309 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (358525309:ZMod 392470681)≠1) (hx.symm.trans h)

private theorem primeValue7858047974983 : Nat.Prime 7858047974983 := by
  apply lucas_primality 7858047974983 (3:ZMod 7858047974983)
  · exact powViaMod 3 (7858047974983-1) 7858047974983 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 7858047974983-1=(2 * 3 * 47 * 71 * 392470681:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with ((((h | h) | h) | h) | h)
    · have hq : r ∣ 2 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 3 ((7858047974983-1)/2) 7858047974983 7858047974982 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (7858047974982:ZMod 7858047974983)≠1) (hx.symm.trans h)
    · have hq : r ∣ 3 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue3).mp hq
      have hx := powViaMod 3 ((7858047974983-1)/3) 7858047974983 4559997236261 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (4559997236261:ZMod 7858047974983)≠1) (hx.symm.trans h)
    · have hq : r ∣ 47 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue47).mp hq
      have hx := powViaMod 3 ((7858047974983-1)/47) 7858047974983 7267063338687 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (7267063338687:ZMod 7858047974983)≠1) (hx.symm.trans h)
    · have hq : r ∣ 71 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue71).mp hq
      have hx := powViaMod 3 ((7858047974983-1)/71) 7858047974983 5655050381501 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (5655050381501:ZMod 7858047974983)≠1) (hx.symm.trans h)
    · have hq : r ∣ 392470681 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue392470681).mp hq
      have hx := powViaMod 3 ((7858047974983-1)/392470681) 7858047974983 2552948040482 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (2552948040482:ZMod 7858047974983)≠1) (hx.symm.trans h)

private theorem primeValue4273 : Nat.Prime 4273 := by norm_num

private theorem primeValue17562031 : Nat.Prime 17562031 := by
  apply lucas_primality 17562031 (3:ZMod 17562031)
  · exact powViaMod 3 (17562031-1) 17562031 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 17562031-1=(2 * 3 * 5 * 137 * 4273:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with ((((h | h) | h) | h) | h)
    · have hq : r ∣ 2 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 3 ((17562031-1)/2) 17562031 17562030 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (17562030:ZMod 17562031)≠1) (hx.symm.trans h)
    · have hq : r ∣ 3 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue3).mp hq
      have hx := powViaMod 3 ((17562031-1)/3) 17562031 12016508 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (12016508:ZMod 17562031)≠1) (hx.symm.trans h)
    · have hq : r ∣ 5 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue5).mp hq
      have hx := powViaMod 3 ((17562031-1)/5) 17562031 13980454 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (13980454:ZMod 17562031)≠1) (hx.symm.trans h)
    · have hq : r ∣ 137 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue137).mp hq
      have hx := powViaMod 3 ((17562031-1)/137) 17562031 151242 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (151242:ZMod 17562031)≠1) (hx.symm.trans h)
    · have hq : r ∣ 4273 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue4273).mp hq
      have hx := powViaMod 3 ((17562031-1)/4273) 17562031 15102994 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (15102994:ZMod 17562031)≠1) (hx.symm.trans h)

private theorem primeValue12827693807083 : Nat.Prime 12827693807083 := by
  apply lucas_primality 12827693807083 (2:ZMod 12827693807083)
  · exact powViaMod 2 (12827693807083-1) 12827693807083 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 12827693807083-1=(2 * 3^2 * 7 * 11 * 17 * 31 * 17562031:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with ((((((h | h) | h) | h) | h) | h) | h)
    · have hq : r ∣ 2 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 2 ((12827693807083-1)/2) 12827693807083 12827693807082 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (12827693807082:ZMod 12827693807083)≠1) (hx.symm.trans h)
    · have hq : r ∣ 3 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue3).mp hq
      have hx := powViaMod 2 ((12827693807083-1)/3) 12827693807083 4273551323603 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (4273551323603:ZMod 12827693807083)≠1) (hx.symm.trans h)
    · have hq : r ∣ 7 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue7).mp hq
      have hx := powViaMod 2 ((12827693807083-1)/7) 12827693807083 10009197678735 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (10009197678735:ZMod 12827693807083)≠1) (hx.symm.trans h)
    · have hq : r ∣ 11 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue11).mp hq
      have hx := powViaMod 2 ((12827693807083-1)/11) 12827693807083 6497238923364 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (6497238923364:ZMod 12827693807083)≠1) (hx.symm.trans h)
    · have hq : r ∣ 17 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue17).mp hq
      have hx := powViaMod 2 ((12827693807083-1)/17) 12827693807083 6831675207059 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (6831675207059:ZMod 12827693807083)≠1) (hx.symm.trans h)
    · have hq : r ∣ 31 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue31).mp hq
      have hx := powViaMod 2 ((12827693807083-1)/31) 12827693807083 2391920992366 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (2391920992366:ZMod 12827693807083)≠1) (hx.symm.trans h)
    · have hq : r ∣ 17562031 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue17562031).mp hq
      have hx := powViaMod 2 ((12827693807083-1)/17562031) 12827693807083 8695356272823 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (8695356272823:ZMod 12827693807083)≠1) (hx.symm.trans h)

private theorem primeValue8081 : Nat.Prime 8081 := by norm_num

private theorem primeValue3919 : Nat.Prime 3919 := by norm_num

private theorem primeValue13120813 : Nat.Prime 13120813 := by
  apply lucas_primality 13120813 (6:ZMod 13120813)
  · exact powViaMod 6 (13120813-1) 13120813 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 13120813-1=(2^2 * 3^3 * 31 * 3919:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with (((h | h) | h) | h)
    · have hq : r ∣ 2 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 6 ((13120813-1)/2) 13120813 13120812 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (13120812:ZMod 13120813)≠1) (hx.symm.trans h)
    · have hq : r ∣ 3 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue3).mp hq
      have hx := powViaMod 6 ((13120813-1)/3) 13120813 6583529 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (6583529:ZMod 13120813)≠1) (hx.symm.trans h)
    · have hq : r ∣ 31 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue31).mp hq
      have hx := powViaMod 6 ((13120813-1)/31) 13120813 6681026 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (6681026:ZMod 13120813)≠1) (hx.symm.trans h)
    · have hq : r ∣ 3919 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue3919).mp hq
      have hx := powViaMod 6 ((13120813-1)/3919) 13120813 5621264 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (5621264:ZMod 13120813)≠1) (hx.symm.trans h)

private theorem primeValue12935573362067 : Nat.Prime 12935573362067 := by
  apply lucas_primality 12935573362067 (2:ZMod 12935573362067)
  · exact powViaMod 2 (12935573362067-1) 12935573362067 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 12935573362067-1=(2 * 61 * 8081 * 13120813:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with (((h | h) | h) | h)
    · have hq : r ∣ 2 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 2 ((12935573362067-1)/2) 12935573362067 12935573362066 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (12935573362066:ZMod 12935573362067)≠1) (hx.symm.trans h)
    · have hq : r ∣ 61 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue61).mp hq
      have hx := powViaMod 2 ((12935573362067-1)/61) 12935573362067 6568167354063 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (6568167354063:ZMod 12935573362067)≠1) (hx.symm.trans h)
    · have hq : r ∣ 8081 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue8081).mp hq
      have hx := powViaMod 2 ((12935573362067-1)/8081) 12935573362067 11323358169129 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (11323358169129:ZMod 12935573362067)≠1) (hx.symm.trans h)
    · have hq : r ∣ 13120813 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue13120813).mp hq
      have hx := powViaMod 2 ((12935573362067-1)/13120813) 12935573362067 11635027055338 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (11635027055338:ZMod 12935573362067)≠1) (hx.symm.trans h)

private theorem primeValue573500621 : Nat.Prime 573500621 := by
  apply lucas_primality 573500621 (3:ZMod 573500621)
  · exact powViaMod 3 (573500621-1) 573500621 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 573500621-1=(2^2 * 5 * 7 * 11 * 31 * 41 * 293:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with ((((((h | h) | h) | h) | h) | h) | h)
    · have hq : r ∣ 2 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 3 ((573500621-1)/2) 573500621 573500620 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (573500620:ZMod 573500621)≠1) (hx.symm.trans h)
    · have hq : r ∣ 5 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue5).mp hq
      have hx := powViaMod 3 ((573500621-1)/5) 573500621 24025 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (24025:ZMod 573500621)≠1) (hx.symm.trans h)
    · have hq : r ∣ 7 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue7).mp hq
      have hx := powViaMod 3 ((573500621-1)/7) 573500621 354951566 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (354951566:ZMod 573500621)≠1) (hx.symm.trans h)
    · have hq : r ∣ 11 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue11).mp hq
      have hx := powViaMod 3 ((573500621-1)/11) 573500621 249044404 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (249044404:ZMod 573500621)≠1) (hx.symm.trans h)
    · have hq : r ∣ 31 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue31).mp hq
      have hx := powViaMod 3 ((573500621-1)/31) 573500621 168593080 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (168593080:ZMod 573500621)≠1) (hx.symm.trans h)
    · have hq : r ∣ 41 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue41).mp hq
      have hx := powViaMod 3 ((573500621-1)/41) 573500621 36422046 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (36422046:ZMod 573500621)≠1) (hx.symm.trans h)
    · have hq : r ∣ 293 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue293).mp hq
      have hx := powViaMod 3 ((573500621-1)/293) 573500621 511730642 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (511730642:ZMod 573500621)≠1) (hx.symm.trans h)

private theorem primeValue13867245015781 : Nat.Prime 13867245015781 := by
  apply lucas_primality 13867245015781 (7:ZMod 13867245015781)
  · exact powViaMod 7 (13867245015781-1) 13867245015781 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 13867245015781-1=(2^2 * 3 * 5 * 13 * 31 * 573500621:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with (((((h | h) | h) | h) | h) | h)
    · have hq : r ∣ 2 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 7 ((13867245015781-1)/2) 13867245015781 13867245015780 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (13867245015780:ZMod 13867245015781)≠1) (hx.symm.trans h)
    · have hq : r ∣ 3 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue3).mp hq
      have hx := powViaMod 7 ((13867245015781-1)/3) 13867245015781 1550609134900 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (1550609134900:ZMod 13867245015781)≠1) (hx.symm.trans h)
    · have hq : r ∣ 5 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue5).mp hq
      have hx := powViaMod 7 ((13867245015781-1)/5) 13867245015781 11729060882290 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (11729060882290:ZMod 13867245015781)≠1) (hx.symm.trans h)
    · have hq : r ∣ 13 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue13).mp hq
      have hx := powViaMod 7 ((13867245015781-1)/13) 13867245015781 1188889569166 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (1188889569166:ZMod 13867245015781)≠1) (hx.symm.trans h)
    · have hq : r ∣ 31 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue31).mp hq
      have hx := powViaMod 7 ((13867245015781-1)/31) 13867245015781 6977877009608 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (6977877009608:ZMod 13867245015781)≠1) (hx.symm.trans h)
    · have hq : r ∣ 573500621 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue573500621).mp hq
      have hx := powViaMod 7 ((13867245015781-1)/573500621) 13867245015781 11631514098685 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (11631514098685:ZMod 13867245015781)≠1) (hx.symm.trans h)

private theorem primeValue3571 : Nat.Prime 3571 := by norm_num

private theorem primeValue14412774445213 : Nat.Prime 14412774445213 := by
  apply lucas_primality 14412774445213 (2:ZMod 14412774445213)
  · exact powViaMod 2 (14412774445213-1) 14412774445213 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 14412774445213-1=(2^2 * 3 * 11 * 13 * 71 * 157 * 211 * 3571:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with (((((((h | h) | h) | h) | h) | h) | h) | h)
    · have hq : r ∣ 2 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 2 ((14412774445213-1)/2) 14412774445213 14412774445212 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (14412774445212:ZMod 14412774445213)≠1) (hx.symm.trans h)
    · have hq : r ∣ 3 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue3).mp hq
      have hx := powViaMod 2 ((14412774445213-1)/3) 14412774445213 11476190222086 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (11476190222086:ZMod 14412774445213)≠1) (hx.symm.trans h)
    · have hq : r ∣ 11 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue11).mp hq
      have hx := powViaMod 2 ((14412774445213-1)/11) 14412774445213 13131021317907 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (13131021317907:ZMod 14412774445213)≠1) (hx.symm.trans h)
    · have hq : r ∣ 13 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue13).mp hq
      have hx := powViaMod 2 ((14412774445213-1)/13) 14412774445213 11429920670176 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (11429920670176:ZMod 14412774445213)≠1) (hx.symm.trans h)
    · have hq : r ∣ 71 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue71).mp hq
      have hx := powViaMod 2 ((14412774445213-1)/71) 14412774445213 2799824803222 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (2799824803222:ZMod 14412774445213)≠1) (hx.symm.trans h)
    · have hq : r ∣ 157 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue157).mp hq
      have hx := powViaMod 2 ((14412774445213-1)/157) 14412774445213 3631437221624 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (3631437221624:ZMod 14412774445213)≠1) (hx.symm.trans h)
    · have hq : r ∣ 211 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue211).mp hq
      have hx := powViaMod 2 ((14412774445213-1)/211) 14412774445213 3112987711454 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (3112987711454:ZMod 14412774445213)≠1) (hx.symm.trans h)
    · have hq : r ∣ 3571 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue3571).mp hq
      have hx := powViaMod 2 ((14412774445213-1)/3571) 14412774445213 5972548374308 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (5972548374308:ZMod 14412774445213)≠1) (hx.symm.trans h)

private theorem primeValue4993 : Nat.Prime 4993 := by norm_num

private theorem primeValue619281791 : Nat.Prime 619281791 := by
  apply lucas_primality 619281791 (7:ZMod 619281791)
  · exact powViaMod 7 (619281791-1) 619281791 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 619281791-1=(2 * 5 * 79 * 157 * 4993:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with ((((h | h) | h) | h) | h)
    · have hq : r ∣ 2 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 7 ((619281791-1)/2) 619281791 619281790 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (619281790:ZMod 619281791)≠1) (hx.symm.trans h)
    · have hq : r ∣ 5 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue5).mp hq
      have hx := powViaMod 7 ((619281791-1)/5) 619281791 619281633 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (619281633:ZMod 619281791)≠1) (hx.symm.trans h)
    · have hq : r ∣ 79 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue79).mp hq
      have hx := powViaMod 7 ((619281791-1)/79) 619281791 596879655 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (596879655:ZMod 619281791)≠1) (hx.symm.trans h)
    · have hq : r ∣ 157 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue157).mp hq
      have hx := powViaMod 7 ((619281791-1)/157) 619281791 83017448 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (83017448:ZMod 619281791)≠1) (hx.symm.trans h)
    · have hq : r ∣ 4993 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue4993).mp hq
      have hx := powViaMod 7 ((619281791-1)/4993) 619281791 389683183 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (389683183:ZMod 619281791)≠1) (hx.symm.trans h)

private theorem primeValue15557597153503 : Nat.Prime 15557597153503 := by
  apply lucas_primality 15557597153503 (3:ZMod 15557597153503)
  · exact powViaMod 3 (15557597153503-1) 15557597153503 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 15557597153503-1=(2 * 3 * 53 * 79 * 619281791:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with ((((h | h) | h) | h) | h)
    · have hq : r ∣ 2 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 3 ((15557597153503-1)/2) 15557597153503 15557597153502 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (15557597153502:ZMod 15557597153503)≠1) (hx.symm.trans h)
    · have hq : r ∣ 3 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue3).mp hq
      have hx := powViaMod 3 ((15557597153503-1)/3) 15557597153503 13967176264994 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (13967176264994:ZMod 15557597153503)≠1) (hx.symm.trans h)
    · have hq : r ∣ 53 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue53).mp hq
      have hx := powViaMod 3 ((15557597153503-1)/53) 15557597153503 2348582508686 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (2348582508686:ZMod 15557597153503)≠1) (hx.symm.trans h)
    · have hq : r ∣ 79 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue79).mp hq
      have hx := powViaMod 3 ((15557597153503-1)/79) 15557597153503 210735193097 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (210735193097:ZMod 15557597153503)≠1) (hx.symm.trans h)
    · have hq : r ∣ 619281791 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue619281791).mp hq
      have hx := powViaMod 3 ((15557597153503-1)/619281791) 15557597153503 14168227838952 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (14168227838952:ZMod 15557597153503)≠1) (hx.symm.trans h)

private theorem primeValue109 : Nat.Prime 109 := by norm_num

private theorem primeValue155317 : Nat.Prime 155317 := by
  apply lucas_primality 155317 (5:ZMod 155317)
  · exact powViaMod 5 (155317-1) 155317 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 155317-1=(2^2 * 3 * 7 * 43^2:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with (((h | h) | h) | h)
    · have hq : r ∣ 2 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 5 ((155317-1)/2) 155317 155316 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (155316:ZMod 155317)≠1) (hx.symm.trans h)
    · have hq : r ∣ 3 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue3).mp hq
      have hx := powViaMod 5 ((155317-1)/3) 155317 102291 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (102291:ZMod 155317)≠1) (hx.symm.trans h)
    · have hq : r ∣ 7 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue7).mp hq
      have hx := powViaMod 5 ((155317-1)/7) 155317 85008 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (85008:ZMod 155317)≠1) (hx.symm.trans h)
    · have hq : r ∣ 43 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue43).mp hq
      have hx := powViaMod 5 ((155317-1)/43) 155317 55655 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (55655:ZMod 155317)≠1) (hx.symm.trans h)

private theorem primeValue49390807 : Nat.Prime 49390807 := by
  apply lucas_primality 49390807 (3:ZMod 49390807)
  · exact powViaMod 3 (49390807-1) 49390807 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 49390807-1=(2 * 3 * 53 * 155317:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with (((h | h) | h) | h)
    · have hq : r ∣ 2 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 3 ((49390807-1)/2) 49390807 49390806 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (49390806:ZMod 49390807)≠1) (hx.symm.trans h)
    · have hq : r ∣ 3 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue3).mp hq
      have hx := powViaMod 3 ((49390807-1)/3) 49390807 1412809 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (1412809:ZMod 49390807)≠1) (hx.symm.trans h)
    · have hq : r ∣ 53 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue53).mp hq
      have hx := powViaMod 3 ((49390807-1)/53) 49390807 18750480 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (18750480:ZMod 49390807)≠1) (hx.symm.trans h)
    · have hq : r ∣ 155317 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue155317).mp hq
      have hx := powViaMod 3 ((49390807-1)/155317) 49390807 21705721 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (21705721:ZMod 49390807)≠1) (hx.symm.trans h)

private theorem primeValue493908071 : Nat.Prime 493908071 := by
  apply lucas_primality 493908071 (13:ZMod 493908071)
  · exact powViaMod 13 (493908071-1) 493908071 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 493908071-1=(2 * 5 * 49390807:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with ((h | h) | h)
    · have hq : r ∣ 2 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 13 ((493908071-1)/2) 493908071 493908070 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (493908070:ZMod 493908071)≠1) (hx.symm.trans h)
    · have hq : r ∣ 5 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue5).mp hq
      have hx := powViaMod 13 ((493908071-1)/5) 493908071 348765971 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (348765971:ZMod 493908071)≠1) (hx.symm.trans h)
    · have hq : r ∣ 49390807 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue49390807).mp hq
      have hx := powViaMod 13 ((493908071-1)/49390807) 493908071 58140040 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (58140040:ZMod 493908071)≠1) (hx.symm.trans h)

private theorem primeValue17227513516481 : Nat.Prime 17227513516481 := by
  apply lucas_primality 17227513516481 (3:ZMod 17227513516481)
  · exact powViaMod 3 (17227513516481-1) 17227513516481 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 17227513516481-1=(2^6 * 5 * 109 * 493908071:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with (((h | h) | h) | h)
    · have hq : r ∣ 2 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 3 ((17227513516481-1)/2) 17227513516481 17227513516480 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (17227513516480:ZMod 17227513516481)≠1) (hx.symm.trans h)
    · have hq : r ∣ 5 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue5).mp hq
      have hx := powViaMod 3 ((17227513516481-1)/5) 17227513516481 9971758126150 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (9971758126150:ZMod 17227513516481)≠1) (hx.symm.trans h)
    · have hq : r ∣ 109 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue109).mp hq
      have hx := powViaMod 3 ((17227513516481-1)/109) 17227513516481 11800683744319 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (11800683744319:ZMod 17227513516481)≠1) (hx.symm.trans h)
    · have hq : r ∣ 493908071 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue493908071).mp hq
      have hx := powViaMod 3 ((17227513516481-1)/493908071) 17227513516481 12253341284444 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (12253341284444:ZMod 17227513516481)≠1) (hx.symm.trans h)

private theorem primeValue30977 : Nat.Prime 30977 := by
  apply lucas_primality 30977 (3:ZMod 30977)
  · exact powViaMod 3 (30977-1) 30977 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 30977-1=(2^8 * 11^2:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with (h | h)
    · have hq : r ∣ 2 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 3 ((30977-1)/2) 30977 30976 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (30976:ZMod 30977)≠1) (hx.symm.trans h)
    · have hq : r ∣ 11 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue11).mp hq
      have hx := powViaMod 3 ((30977-1)/11) 30977 14920 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (14920:ZMod 30977)≠1) (hx.symm.trans h)

private theorem primeValue954091601 : Nat.Prime 954091601 := by
  apply lucas_primality 954091601 (17:ZMod 954091601)
  · exact powViaMod 17 (954091601-1) 954091601 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 954091601-1=(2^4 * 5^2 * 7 * 11 * 30977:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with ((((h | h) | h) | h) | h)
    · have hq : r ∣ 2 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 17 ((954091601-1)/2) 954091601 954091600 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (954091600:ZMod 954091601)≠1) (hx.symm.trans h)
    · have hq : r ∣ 5 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue5).mp hq
      have hx := powViaMod 17 ((954091601-1)/5) 954091601 30976 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (30976:ZMod 954091601)≠1) (hx.symm.trans h)
    · have hq : r ∣ 7 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue7).mp hq
      have hx := powViaMod 17 ((954091601-1)/7) 954091601 661306670 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (661306670:ZMod 954091601)≠1) (hx.symm.trans h)
    · have hq : r ∣ 11 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue11).mp hq
      have hx := powViaMod 17 ((954091601-1)/11) 954091601 264657676 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (264657676:ZMod 954091601)≠1) (hx.symm.trans h)
    · have hq : r ∣ 30977 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue30977).mp hq
      have hx := powViaMod 17 ((954091601-1)/30977) 954091601 481255088 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (481255088:ZMod 954091601)≠1) (hx.symm.trans h)

private theorem primeValue29721861554353 : Nat.Prime 29721861554353 := by
  apply lucas_primality 29721861554353 (5:ZMod 29721861554353)
  · exact powViaMod 5 (29721861554353-1) 29721861554353 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 29721861554353-1=(2^4 * 3 * 11 * 59 * 954091601:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with ((((h | h) | h) | h) | h)
    · have hq : r ∣ 2 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 5 ((29721861554353-1)/2) 29721861554353 29721861554352 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (29721861554352:ZMod 29721861554353)≠1) (hx.symm.trans h)
    · have hq : r ∣ 3 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue3).mp hq
      have hx := powViaMod 5 ((29721861554353-1)/3) 29721861554353 17493932660763 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (17493932660763:ZMod 29721861554353)≠1) (hx.symm.trans h)
    · have hq : r ∣ 11 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue11).mp hq
      have hx := powViaMod 5 ((29721861554353-1)/11) 29721861554353 12896905768456 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (12896905768456:ZMod 29721861554353)≠1) (hx.symm.trans h)
    · have hq : r ∣ 59 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue59).mp hq
      have hx := powViaMod 5 ((29721861554353-1)/59) 29721861554353 13074211163685 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (13074211163685:ZMod 29721861554353)≠1) (hx.symm.trans h)
    · have hq : r ∣ 954091601 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue954091601).mp hq
      have hx := powViaMod 5 ((29721861554353-1)/954091601) 29721861554353 20553259830008 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (20553259830008:ZMod 29721861554353)≠1) (hx.symm.trans h)

private theorem primeValue751 : Nat.Prime 751 := by norm_num

private theorem primeValue4261 : Nat.Prime 4261 := by norm_num

private theorem primeValue36343632130807 : Nat.Prime 36343632130807 := by
  apply lucas_primality 36343632130807 (3:ZMod 36343632130807)
  · exact powViaMod 3 (36343632130807-1) 36343632130807 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 36343632130807-1=(2 * 3 * 7 * 11 * 13 * 31 * 61 * 751 * 4261:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with ((((((((h | h) | h) | h) | h) | h) | h) | h) | h)
    · have hq : r ∣ 2 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 3 ((36343632130807-1)/2) 36343632130807 36343632130806 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (36343632130806:ZMod 36343632130807)≠1) (hx.symm.trans h)
    · have hq : r ∣ 3 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue3).mp hq
      have hx := powViaMod 3 ((36343632130807-1)/3) 36343632130807 21649198059329 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (21649198059329:ZMod 36343632130807)≠1) (hx.symm.trans h)
    · have hq : r ∣ 7 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue7).mp hq
      have hx := powViaMod 3 ((36343632130807-1)/7) 36343632130807 1620884159632 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (1620884159632:ZMod 36343632130807)≠1) (hx.symm.trans h)
    · have hq : r ∣ 11 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue11).mp hq
      have hx := powViaMod 3 ((36343632130807-1)/11) 36343632130807 16302585564870 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (16302585564870:ZMod 36343632130807)≠1) (hx.symm.trans h)
    · have hq : r ∣ 13 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue13).mp hq
      have hx := powViaMod 3 ((36343632130807-1)/13) 36343632130807 3784538341234 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (3784538341234:ZMod 36343632130807)≠1) (hx.symm.trans h)
    · have hq : r ∣ 31 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue31).mp hq
      have hx := powViaMod 3 ((36343632130807-1)/31) 36343632130807 36338562129550 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (36338562129550:ZMod 36343632130807)≠1) (hx.symm.trans h)
    · have hq : r ∣ 61 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue61).mp hq
      have hx := powViaMod 3 ((36343632130807-1)/61) 36343632130807 18703033162630 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (18703033162630:ZMod 36343632130807)≠1) (hx.symm.trans h)
    · have hq : r ∣ 751 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue751).mp hq
      have hx := powViaMod 3 ((36343632130807-1)/751) 36343632130807 8843811015465 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (8843811015465:ZMod 36343632130807)≠1) (hx.symm.trans h)
    · have hq : r ∣ 4261 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue4261).mp hq
      have hx := powViaMod 3 ((36343632130807-1)/4261) 36343632130807 27284676895051 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (27284676895051:ZMod 36343632130807)≠1) (hx.symm.trans h)

private theorem primeValue4711501 : Nat.Prime 4711501 := by
  apply lucas_primality 4711501 (2:ZMod 4711501)
  · exact powViaMod 2 (4711501-1) 4711501 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 4711501-1=(2^2 * 3^3 * 5^3 * 349:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with (((h | h) | h) | h)
    · have hq : r ∣ 2 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 2 ((4711501-1)/2) 4711501 4711500 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (4711500:ZMod 4711501)≠1) (hx.symm.trans h)
    · have hq : r ∣ 3 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue3).mp hq
      have hx := powViaMod 2 ((4711501-1)/3) 4711501 1349133 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (1349133:ZMod 4711501)≠1) (hx.symm.trans h)
    · have hq : r ∣ 5 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue5).mp hq
      have hx := powViaMod 2 ((4711501-1)/5) 4711501 2455131 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (2455131:ZMod 4711501)≠1) (hx.symm.trans h)
    · have hq : r ∣ 349 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue349).mp hq
      have hx := powViaMod 2 ((4711501-1)/349) 4711501 1702495 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (1702495:ZMod 4711501)≠1) (hx.symm.trans h)

private theorem primeValue48551226272833 : Nat.Prime 48551226272833 := by
  apply lucas_primality 48551226272833 (10:ZMod 48551226272833)
  · exact powViaMod 10 (48551226272833-1) 48551226272833 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 48551226272833-1=(2^6 * 3 * 191 * 281 * 4711501:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with ((((h | h) | h) | h) | h)
    · have hq : r ∣ 2 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 10 ((48551226272833-1)/2) 48551226272833 48551226272832 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (48551226272832:ZMod 48551226272833)≠1) (hx.symm.trans h)
    · have hq : r ∣ 3 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue3).mp hq
      have hx := powViaMod 10 ((48551226272833-1)/3) 48551226272833 21241161058872 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (21241161058872:ZMod 48551226272833)≠1) (hx.symm.trans h)
    · have hq : r ∣ 191 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue191).mp hq
      have hx := powViaMod 10 ((48551226272833-1)/191) 48551226272833 44135948531172 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (44135948531172:ZMod 48551226272833)≠1) (hx.symm.trans h)
    · have hq : r ∣ 281 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue281).mp hq
      have hx := powViaMod 10 ((48551226272833-1)/281) 48551226272833 27589776310007 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (27589776310007:ZMod 48551226272833)≠1) (hx.symm.trans h)
    · have hq : r ∣ 4711501 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue4711501).mp hq
      have hx := powViaMod 10 ((48551226272833-1)/4711501) 48551226272833 4315397426356 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (4315397426356:ZMod 48551226272833)≠1) (hx.symm.trans h)

private theorem primeValue19441 : Nat.Prime 19441 := by
  apply lucas_primality 19441 (13:ZMod 19441)
  · exact powViaMod 13 (19441-1) 19441 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 19441-1=(2^4 * 3^5 * 5:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with ((h | h) | h)
    · have hq : r ∣ 2 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 13 ((19441-1)/2) 19441 19440 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (19440:ZMod 19441)≠1) (hx.symm.trans h)
    · have hq : r ∣ 3 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue3).mp hq
      have hx := powViaMod 13 ((19441-1)/3) 19441 19199 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (19199:ZMod 19441)≠1) (hx.symm.trans h)
    · have hq : r ∣ 5 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue5).mp hq
      have hx := powViaMod 13 ((19441-1)/5) 19441 14381 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (14381:ZMod 19441)≠1) (hx.symm.trans h)

private theorem primeValue77081 : Nat.Prime 77081 := by
  apply lucas_primality 77081 (3:ZMod 77081)
  · exact powViaMod 3 (77081-1) 77081 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 77081-1=(2^3 * 5 * 41 * 47:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with (((h | h) | h) | h)
    · have hq : r ∣ 2 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 3 ((77081-1)/2) 77081 77080 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (77080:ZMod 77081)≠1) (hx.symm.trans h)
    · have hq : r ∣ 5 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue5).mp hq
      have hx := powViaMod 3 ((77081-1)/5) 77081 76884 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (76884:ZMod 77081)≠1) (hx.symm.trans h)
    · have hq : r ∣ 41 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue41).mp hq
      have hx := powViaMod 3 ((77081-1)/41) 77081 25066 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (25066:ZMod 77081)≠1) (hx.symm.trans h)
    · have hq : r ∣ 47 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue47).mp hq
      have hx := powViaMod 3 ((77081-1)/47) 77081 52248 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (52248:ZMod 77081)≠1) (hx.symm.trans h)

private theorem primeValue58451728309327 : Nat.Prime 58451728309327 := by
  apply lucas_primality 58451728309327 (5:ZMod 58451728309327)
  · exact powViaMod 5 (58451728309327-1) 58451728309327 1 (by simp only [Nat.reduceSub,Nat.reducePowMod])
  · intro r hr hd
    rw [show 58451728309327-1=(2 * 3^2 * 11 * 197 * 19441 * 77081:ℕ) by decide] at hd
    simp only [hr.dvd_mul] at hd
    rcases hd with (((((h | h) | h) | h) | h) | h)
    · have hq : r ∣ 2 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue2).mp hq
      have hx := powViaMod 5 ((58451728309327-1)/2) 58451728309327 58451728309326 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (58451728309326:ZMod 58451728309327)≠1) (hx.symm.trans h)
    · have hq : r ∣ 3 := hr.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue3).mp hq
      have hx := powViaMod 5 ((58451728309327-1)/3) 58451728309327 12452433853210 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (12452433853210:ZMod 58451728309327)≠1) (hx.symm.trans h)
    · have hq : r ∣ 11 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue11).mp hq
      have hx := powViaMod 5 ((58451728309327-1)/11) 58451728309327 47962229014297 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (47962229014297:ZMod 58451728309327)≠1) (hx.symm.trans h)
    · have hq : r ∣ 197 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue197).mp hq
      have hx := powViaMod 5 ((58451728309327-1)/197) 58451728309327 40507799893750 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (40507799893750:ZMod 58451728309327)≠1) (hx.symm.trans h)
    · have hq : r ∣ 19441 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue19441).mp hq
      have hx := powViaMod 5 ((58451728309327-1)/19441) 58451728309327 37998061565425 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (37998061565425:ZMod 58451728309327)≠1) (hx.symm.trans h)
    · have hq : r ∣ 77081 := h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hr primeValue77081).mp hq
      have hx := powViaMod 5 ((58451728309327-1)/77081) 58451728309327 6249148838212 (by
        simp only [Nat.reduceSub,Nat.reduceDiv,Nat.reducePowMod])
      exact fun h => (by decide : (6249148838212:ZMod 58451728309327)≠1) (hx.symm.trans h)
private def affineGood : List ℕ := [1, 2, 3, 4, 6, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 28, 29, 30, 31, 32, 33, 35, 37, 38, 39, 40, 42, 44, 45, 46, 47, 48, 49, 50, 51, 53, 55, 56, 57, 58, 59, 60, 62, 63, 64, 65, 66, 67, 68, 69, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 104, 105, 107, 108, 109, 110, 111, 112, 113, 114, 116, 117, 118, 119, 120, 121, 122, 123, 125, 126, 127, 128, 129, 130, 131, 132, 134, 135, 136, 137, 138, 139, 140, 141, 143, 144, 145, 146, 147, 148, 149, 150, 153, 154, 155, 156, 157, 158, 159, 161, 162, 163, 164, 165, 166, 167, 168, 170, 171, 172, 173, 174, 175, 176, 177, 179, 180, 181, 182, 183, 184, 185, 186, 188, 189, 190, 191, 193, 194, 195, 197, 198, 199, 200]


private theorem good1 : Squarefree (1^6+1+1 : ℕ) := by
  rw [show (1^6+1+1 : ℕ) = 3 by norm_num]
  exact primeValue3.squarefree


private theorem good2 : Squarefree (2^6+2+1 : ℕ) := by
  rw [show (2^6+2+1 : ℕ) = 67 by norm_num]
  exact primeValue67.squarefree


private theorem good3 : Squarefree (3^6+3+1 : ℕ) := by
  rw [show (3^6+3+1 : ℕ) = 733 by norm_num]
  exact primeValue733.squarefree


private theorem good4 : Squarefree (4^6+4+1 : ℕ) := by
  rw [show (4^6+4+1 : ℕ) = 3*(1367) by norm_num]
  exact Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue3.squarefree, primeValue1367.squarefree⟩


private theorem good6 : Squarefree (6^6+6+1 : ℕ) := by
  rw [show (6^6+6+1 : ℕ) = 46663 by norm_num]
  exact primeValue46663.squarefree


private theorem good8 : Squarefree (8^6+8+1 : ℕ) := by
  rw [show (8^6+8+1 : ℕ) = 262153 by norm_num]
  exact primeValue262153.squarefree


private theorem good9 : Squarefree (9^6+9+1 : ℕ) := by
  rw [show (9^6+9+1 : ℕ) = 179*(2969) by norm_num]
  exact Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue179.squarefree, primeValue2969.squarefree⟩


private theorem good10 : Squarefree (10^6+10+1 : ℕ) := by
  rw [show (10^6+10+1 : ℕ) = 3*(333337) by norm_num]
  exact Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue3.squarefree, primeValue333337.squarefree⟩


private theorem good11 : Squarefree (11^6+11+1 : ℕ) := by
  rw [show (11^6+11+1 : ℕ) = 829*(2137) by norm_num]
  exact Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue829.squarefree, primeValue2137.squarefree⟩


private theorem good12 : Squarefree (12^6+12+1 : ℕ) := by
  rw [show (12^6+12+1 : ℕ) = 7*(163*(2617)) by norm_num]
  exact Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue7.squarefree, Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue163.squarefree, primeValue2617.squarefree⟩⟩


private theorem good13 : Squarefree (13^6+13+1 : ℕ) := by
  rw [show (13^6+13+1 : ℕ) = 3*(1608941) by norm_num]
  exact Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue3.squarefree, primeValue1608941.squarefree⟩


private theorem good14 : Squarefree (14^6+14+1 : ℕ) := by
  rw [show (14^6+14+1 : ℕ) = 53*(142067) by norm_num]
  exact Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue53.squarefree, primeValue142067.squarefree⟩


private theorem good15 : Squarefree (15^6+15+1 : ℕ) := by
  rw [show (15^6+15+1 : ℕ) = 11390641 by norm_num]
  exact primeValue11390641.squarefree


private theorem good17 : Squarefree (17^6+17+1 : ℕ) := by
  rw [show (17^6+17+1 : ℕ) = 24137587 by norm_num]
  exact primeValue24137587.squarefree


private theorem good18 : Squarefree (18^6+18+1 : ℕ) := by
  rw [show (18^6+18+1 : ℕ) = 3767*(9029) by norm_num]
  exact Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue3767.squarefree, primeValue9029.squarefree⟩


private theorem good19 : Squarefree (19^6+19+1 : ℕ) := by
  rw [show (19^6+19+1 : ℕ) = 3*(7*(41*(101*(541)))) by norm_num]
  exact Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue3.squarefree, Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue7.squarefree, Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue41.squarefree, Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue101.squarefree, primeValue541.squarefree⟩⟩⟩⟩


private theorem good20 : Squarefree (20^6+20+1 : ℕ) := by
  rw [show (20^6+20+1 : ℕ) = 6977*(9173) by norm_num]
  exact Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue6977.squarefree, primeValue9173.squarefree⟩


private theorem good21 : Squarefree (21^6+21+1 : ℕ) := by
  rw [show (21^6+21+1 : ℕ) = 103*(832681) by norm_num]
  exact Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue103.squarefree, primeValue832681.squarefree⟩


private theorem good22 : Squarefree (22^6+22+1 : ℕ) := by
  rw [show (22^6+22+1 : ℕ) = 3*(31*(239*(5101))) by norm_num]
  exact Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue3.squarefree, Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue31.squarefree, Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue239.squarefree, primeValue5101.squarefree⟩⟩⟩


private theorem good23 : Squarefree (23^6+23+1 : ℕ) := by
  rw [show (23^6+23+1 : ℕ) = 7681*(19273) by norm_num]
  exact Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue7681.squarefree, primeValue19273.squarefree⟩


private theorem good24 : Squarefree (24^6+24+1 : ℕ) := by
  rw [show (24^6+24+1 : ℕ) = 17*(53*(113*(1877))) by norm_num]
  exact Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue17.squarefree, Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue53.squarefree, Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue113.squarefree, primeValue1877.squarefree⟩⟩⟩


private theorem good26 : Squarefree (26^6+26+1 : ℕ) := by
  rw [show (26^6+26+1 : ℕ) = 7*(97*(601*(757))) by norm_num]
  exact Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue7.squarefree, Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue97.squarefree, Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue601.squarefree, primeValue757.squarefree⟩⟩⟩


private theorem good27 : Squarefree (27^6+27+1 : ℕ) := by
  rw [show (27^6+27+1 : ℕ) = 11*(71*(233*(2129))) by norm_num]
  exact Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue11.squarefree, Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue71.squarefree, Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue233.squarefree, primeValue2129.squarefree⟩⟩⟩


private theorem good28 : Squarefree (28^6+28+1 : ℕ) := by
  rw [show (28^6+28+1 : ℕ) = 3*(160630111) by norm_num]
  exact Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue3.squarefree, primeValue160630111.squarefree⟩


private theorem good29 : Squarefree (29^6+29+1 : ℕ) := by
  rw [show (29^6+29+1 : ℕ) = 594823351 by norm_num]
  exact primeValue594823351.squarefree


private theorem good30 : Squarefree (30^6+30+1 : ℕ) := by
  rw [show (30^6+30+1 : ℕ) = 729000031 by norm_num]
  exact primeValue729000031.squarefree


private theorem good31 : Squarefree (31^6+31+1 : ℕ) := by
  rw [show (31^6+31+1 : ℕ) = 3*(4019*(73609)) by norm_num]
  exact Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue3.squarefree, Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue4019.squarefree, primeValue73609.squarefree⟩⟩


private theorem good32 : Squarefree (32^6+32+1 : ℕ) := by
  rw [show (32^6+32+1 : ℕ) = 1073741857 by norm_num]
  exact primeValue1073741857.squarefree


private theorem good33 : Squarefree (33^6+33+1 : ℕ) := by
  rw [show (33^6+33+1 : ℕ) = 7*(1747*(105607)) by norm_num]
  exact Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue7.squarefree, Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue1747.squarefree, primeValue105607.squarefree⟩⟩


private theorem good35 : Squarefree (35^6+35+1 : ℕ) := by
  rw [show (35^6+35+1 : ℕ) = 521*(3528341) by norm_num]
  exact Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue521.squarefree, primeValue3528341.squarefree⟩


private theorem good37 : Squarefree (37^6+37+1 : ℕ) := by
  rw [show (37^6+37+1 : ℕ) = 3*(7219*(118471)) by norm_num]
  exact Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue3.squarefree, Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue7219.squarefree, primeValue118471.squarefree⟩⟩


private theorem good38 : Squarefree (38^6+38+1 : ℕ) := by
  rw [show (38^6+38+1 : ℕ) = 11*(149*(157*(11701))) by norm_num]
  exact Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue11.squarefree, Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue149.squarefree, Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue157.squarefree, primeValue11701.squarefree⟩⟩⟩


private theorem good39 : Squarefree (39^6+39+1 : ℕ) := by
  rw [show (39^6+39+1 : ℕ) = 53773*(65437) by norm_num]
  exact Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue53773.squarefree, primeValue65437.squarefree⟩


private theorem good40 : Squarefree (40^6+40+1 : ℕ) := by
  rw [show (40^6+40+1 : ℕ) = 3*(7*(195047621)) by norm_num]
  exact Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue3.squarefree, Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue7.squarefree, primeValue195047621.squarefree⟩⟩


private theorem good42 : Squarefree (42^6+42+1 : ℕ) := by
  rw [show (42^6+42+1 : ℕ) = 3461*(1585967) by norm_num]
  exact Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue3461.squarefree, primeValue1585967.squarefree⟩


private theorem good44 : Squarefree (44^6+44+1 : ℕ) := by
  rw [show (44^6+44+1 : ℕ) = 2803*(2588767) by norm_num]
  exact Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue2803.squarefree, primeValue2588767.squarefree⟩


private theorem good45 : Squarefree (45^6+45+1 : ℕ) := by
  rw [show (45^6+45+1 : ℕ) = 8303765671 by norm_num]
  exact primeValue8303765671.squarefree


private theorem good46 : Squarefree (46^6+46+1 : ℕ) := by
  rw [show (46^6+46+1 : ℕ) = 3*(733*(1787*(2411))) by norm_num]
  exact Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue3.squarefree, Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue733.squarefree, Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue1787.squarefree, primeValue2411.squarefree⟩⟩⟩


private theorem good47 : Squarefree (47^6+47+1 : ℕ) := by
  rw [show (47^6+47+1 : ℕ) = 7*(421*(3657691)) by norm_num]
  exact Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue7.squarefree, Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue421.squarefree, primeValue3657691.squarefree⟩⟩


private theorem good48 : Squarefree (48^6+48+1 : ℕ) := by
  rw [show (48^6+48+1 : ℕ) = 12230590513 by norm_num]
  exact primeValue12230590513.squarefree


private theorem good49 : Squarefree (49^6+49+1 : ℕ) := by
  rw [show (49^6+49+1 : ℕ) = 3*(11*(59*(83*(97*(883))))) by norm_num]
  exact Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue3.squarefree, Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue11.squarefree, Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue59.squarefree, Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue83.squarefree, Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue97.squarefree, primeValue883.squarefree⟩⟩⟩⟩⟩


private theorem good50 : Squarefree (50^6+50+1 : ℕ) := by
  rw [show (50^6+50+1 : ℕ) = 37907*(412193) by norm_num]
  exact Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue37907.squarefree, primeValue412193.squarefree⟩


private theorem good51 : Squarefree (51^6+51+1 : ℕ) := by
  rw [show (51^6+51+1 : ℕ) = 59*(3389*(88003)) by norm_num]
  exact Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue59.squarefree, Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue3389.squarefree, primeValue88003.squarefree⟩⟩


private theorem good53 : Squarefree (53^6+53+1 : ℕ) := by
  rw [show (53^6+53+1 : ℕ) = 31*(127*(773*(7283))) by norm_num]
  exact Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue31.squarefree, Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue127.squarefree, Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue773.squarefree, primeValue7283.squarefree⟩⟩⟩


private theorem good55 : Squarefree (55^6+55+1 : ℕ) := by
  rw [show (55^6+55+1 : ℕ) = 3*(9226880227) by norm_num]
  exact Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue3.squarefree, primeValue9226880227.squarefree⟩


private theorem good56 : Squarefree (56^6+56+1 : ℕ) := by
  rw [show (56^6+56+1 : ℕ) = 1063*(1889*(15359)) by norm_num]
  exact Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue1063.squarefree, Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue1889.squarefree, primeValue15359.squarefree⟩⟩


private theorem good57 : Squarefree (57^6+57+1 : ℕ) := by
  rw [show (57^6+57+1 : ℕ) = 1117*(1423*(21577)) by norm_num]
  exact Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue1117.squarefree, Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue1423.squarefree, primeValue21577.squarefree⟩⟩


private theorem good58 : Squarefree (58^6+58+1 : ℕ) := by
  rw [show (58^6+58+1 : ℕ) = 3*(17*(653*(1143101))) by norm_num]
  exact Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue3.squarefree, Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue17.squarefree, Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue653.squarefree, primeValue1143101.squarefree⟩⟩⟩


private theorem good59 : Squarefree (59^6+59+1 : ℕ) := by
  rw [show (59^6+59+1 : ℕ) = 42180533701 by norm_num]
  exact primeValue42180533701.squarefree


private theorem good60 : Squarefree (60^6+60+1 : ℕ) := by
  rw [show (60^6+60+1 : ℕ) = 11*(41*(103450111)) by norm_num]
  exact Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue11.squarefree, Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue41.squarefree, primeValue103450111.squarefree⟩⟩


private theorem good62 : Squarefree (62^6+62+1 : ℕ) := by
  rw [show (62^6+62+1 : ℕ) = 1297*(43793551) by norm_num]
  exact Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue1297.squarefree, primeValue43793551.squarefree⟩


private theorem good63 : Squarefree (63^6+63+1 : ℕ) := by
  rw [show (63^6+63+1 : ℕ) = 29*(137*(15737101)) by norm_num]
  exact Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue29.squarefree, Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue137.squarefree, primeValue15737101.squarefree⟩⟩


private theorem good64 : Squarefree (64^6+64+1 : ℕ) := by
  rw [show (64^6+64+1 : ℕ) = 3*(9293*(2464919)) by norm_num]
  exact Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue3.squarefree, Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue9293.squarefree, primeValue2464919.squarefree⟩⟩


private theorem good65 : Squarefree (65^6+65+1 : ℕ) := by
  rw [show (65^6+65+1 : ℕ) = 127*(3529*(168277)) by norm_num]
  exact Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue127.squarefree, Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue3529.squarefree, primeValue168277.squarefree⟩⟩


private theorem good66 : Squarefree (66^6+66+1 : ℕ) := by
  rw [show (66^6+66+1 : ℕ) = 224677*(367879) by norm_num]
  exact Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue224677.squarefree, primeValue367879.squarefree⟩


private theorem good67 : Squarefree (67^6+67+1 : ℕ) := by
  rw [show (67^6+67+1 : ℕ) = 3*(53*(257*(2213699))) by norm_num]
  exact Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue3.squarefree, Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue53.squarefree, Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue257.squarefree, primeValue2213699.squarefree⟩⟩⟩


private theorem good68 : Squarefree (68^6+68+1 : ℕ) := by
  rw [show (68^6+68+1 : ℕ) = 7*(4001*(3530099)) by norm_num]
  exact Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue7.squarefree, Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue4001.squarefree, primeValue3530099.squarefree⟩⟩


private theorem good69 : Squarefree (69^6+69+1 : ℕ) := by
  rw [show (69^6+69+1 : ℕ) = 67*(97*(191*(86939))) by norm_num]
  exact Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue67.squarefree, Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue97.squarefree, Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue191.squarefree, primeValue86939.squarefree⟩⟩⟩


private theorem good72 : Squarefree (72^6+72+1 : ℕ) := by
  rw [show (72^6+72+1 : ℕ) = 139314069577 by norm_num]
  exact primeValue139314069577.squarefree


private theorem good73 : Squarefree (73^6+73+1 : ℕ) := by
  rw [show (73^6+73+1 : ℕ) = 3*(9187*(5490883)) by norm_num]
  exact Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue3.squarefree, Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue9187.squarefree, primeValue5490883.squarefree⟩⟩


private theorem good74 : Squarefree (74^6+74+1 : ℕ) := by
  rw [show (74^6+74+1 : ℕ) = 164206490251 by norm_num]
  exact primeValue164206490251.squarefree


private theorem good75 : Squarefree (75^6+75+1 : ℕ) := by
  rw [show (75^6+75+1 : ℕ) = 7*(17*(21101*(70879))) by norm_num]
  exact Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue7.squarefree, Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue17.squarefree, Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue21101.squarefree, primeValue70879.squarefree⟩⟩⟩


private theorem good76 : Squarefree (76^6+76+1 : ℕ) := by
  rw [show (76^6+76+1 : ℕ) = 3*(78653*(816667)) by norm_num]
  exact Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue3.squarefree, Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue78653.squarefree, primeValue816667.squarefree⟩⟩


private theorem good77 : Squarefree (77^6+77+1 : ℕ) := by
  rw [show (77^6+77+1 : ℕ) = 41*(53*(163*(588433))) by norm_num]
  exact Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue41.squarefree, Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue53.squarefree, Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue163.squarefree, primeValue588433.squarefree⟩⟩⟩


private theorem good78 : Squarefree (78^6+78+1 : ℕ) := by
  rw [show (78^6+78+1 : ℕ) = 357517*(629899) by norm_num]
  exact Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue357517.squarefree, primeValue629899.squarefree⟩


private theorem good80 : Squarefree (80^6+80+1 : ℕ) := by
  rw [show (80^6+80+1 : ℕ) = 262144000081 by norm_num]
  exact primeValue262144000081.squarefree


private theorem good81 : Squarefree (81^6+81+1 : ℕ) := by
  rw [show (81^6+81+1 : ℕ) = 761*(371129483) by norm_num]
  exact Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue761.squarefree, primeValue371129483.squarefree⟩


private theorem good82 : Squarefree (82^6+82+1 : ℕ) := by
  rw [show (82^6+82+1 : ℕ) = 3*(7*(11*(12143*(108379)))) by norm_num]
  exact Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue3.squarefree, Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue7.squarefree, Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue11.squarefree, Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue12143.squarefree, primeValue108379.squarefree⟩⟩⟩⟩


private theorem good83 : Squarefree (83^6+83+1 : ℕ) := by
  rw [show (83^6+83+1 : ℕ) = 757*(431889529) by norm_num]
  exact Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue757.squarefree, primeValue431889529.squarefree⟩


private theorem good84 : Squarefree (84^6+84+1 : ℕ) := by
  rw [show (84^6+84+1 : ℕ) = 31*(6869*(1649759)) by norm_num]
  exact Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue31.squarefree, Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue6869.squarefree, primeValue1649759.squarefree⟩⟩


private theorem good85 : Squarefree (85^6+85+1 : ℕ) := by
  rw [show (85^6+85+1 : ℕ) = 3*(373*(431*(781999))) by norm_num]
  exact Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue3.squarefree, Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue373.squarefree, Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue431.squarefree, primeValue781999.squarefree⟩⟩⟩


private theorem good86 : Squarefree (86^6+86+1 : ℕ) := by
  rw [show (86^6+86+1 : ℕ) = 25763*(15703421) by norm_num]
  exact Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue25763.squarefree, primeValue15703421.squarefree⟩


private theorem good87 : Squarefree (87^6+87+1 : ℕ) := by
  rw [show (87^6+87+1 : ℕ) = 433626201097 by norm_num]
  exact primeValue433626201097.squarefree


private theorem good89 : Squarefree (89^6+89+1 : ℕ) := by
  rw [show (89^6+89+1 : ℕ) = 7*(70997327293) by norm_num]
  exact Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue7.squarefree, primeValue70997327293.squarefree⟩


private theorem good90 : Squarefree (90^6+90+1 : ℕ) := by
  rw [show (90^6+90+1 : ℕ) = 445799*(1192109) by norm_num]
  exact Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue445799.squarefree, primeValue1192109.squarefree⟩


private theorem good91 : Squarefree (91^6+91+1 : ℕ) := by
  rw [show (91^6+91+1 : ℕ) = 3*(47777*(3961943)) by norm_num]
  exact Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue3.squarefree, Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue47777.squarefree, primeValue3961943.squarefree⟩⟩


private theorem good92 : Squarefree (92^6+92+1 : ℕ) := by
  rw [show (92^6+92+1 : ℕ) = 17*(29*(9767*(125927))) by norm_num]
  exact Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue17.squarefree, Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue29.squarefree, Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue9767.squarefree, primeValue125927.squarefree⟩⟩⟩


private theorem good93 : Squarefree (93^6+93+1 : ℕ) := by
  rw [show (93^6+93+1 : ℕ) = 11*(139*(3779*(111973))) by norm_num]
  exact Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue11.squarefree, Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue139.squarefree, Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue3779.squarefree, primeValue111973.squarefree⟩⟩⟩


private theorem good94 : Squarefree (94^6+94+1 : ℕ) := by
  rw [show (94^6+94+1 : ℕ) = 3*(229956593717) by norm_num]
  exact Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue3.squarefree, primeValue229956593717.squarefree⟩


private theorem good95 : Squarefree (95^6+95+1 : ℕ) := by
  rw [show (95^6+95+1 : ℕ) = 1787*(411355283) by norm_num]
  exact Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue1787.squarefree, primeValue411355283.squarefree⟩


private theorem good96 : Squarefree (96^6+96+1 : ℕ) := by
  rw [show (96^6+96+1 : ℕ) = 7*(111822541399) by norm_num]
  exact Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue7.squarefree, primeValue111822541399.squarefree⟩


private theorem good98 : Squarefree (98^6+98+1 : ℕ) := by
  rw [show (98^6+98+1 : ℕ) = 71*(157*(1543*(51503))) by norm_num]
  exact Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue71.squarefree, Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue157.squarefree, Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue1543.squarefree, primeValue51503.squarefree⟩⟩⟩


private theorem good99 : Squarefree (99^6+99+1 : ℕ) := by
  rw [show (99^6+99+1 : ℕ) = 347161*(2711941) by norm_num]
  exact Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue347161.squarefree, primeValue2711941.squarefree⟩


private theorem good100 : Squarefree (100^6+100+1 : ℕ) := by
  rw [show (100^6+100+1 : ℕ) = 3*(333333333367) by norm_num]
  exact Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue3.squarefree, primeValue333333333367.squarefree⟩


private theorem good101 : Squarefree (101^6+101+1 : ℕ) := by
  rw [show (101^6+101+1 : ℕ) = 41*(311*(83249953)) by norm_num]
  exact Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue41.squarefree, Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue311.squarefree, primeValue83249953.squarefree⟩⟩


private theorem good102 : Squarefree (102^6+102+1 : ℕ) := by
  rw [show (102^6+102+1 : ℕ) = 877907*(1282781) by norm_num]
  exact Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue877907.squarefree, primeValue1282781.squarefree⟩


private theorem good104 : Squarefree (104^6+104+1 : ℕ) := by
  rw [show (104^6+104+1 : ℕ) = 11*(3881*(29639011)) by norm_num]
  exact Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue11.squarefree, Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue3881.squarefree, primeValue29639011.squarefree⟩⟩


private theorem good105 : Squarefree (105^6+105+1 : ℕ) := by
  rw [show (105^6+105+1 : ℕ) = 409*(25913*(126443)) by norm_num]
  exact Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue409.squarefree, Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue25913.squarefree, primeValue126443.squarefree⟩⟩


private theorem good107 : Squarefree (107^6+107+1 : ℕ) := by
  rw [show (107^6+107+1 : ℕ) = 1069*(1403863753) by norm_num]
  exact Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue1069.squarefree, primeValue1403863753.squarefree⟩


private theorem good108 : Squarefree (108^6+108+1 : ℕ) := by
  rw [show (108^6+108+1 : ℕ) = 59*(293*(953*(96323))) by norm_num]
  exact Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue59.squarefree, Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue293.squarefree, Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue953.squarefree, primeValue96323.squarefree⟩⟩⟩


private theorem good109 : Squarefree (109^6+109+1 : ℕ) := by
  rw [show (109^6+109+1 : ℕ) = 3*(17*(32884315901)) by norm_num]
  exact Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue3.squarefree, Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue17.squarefree, primeValue32884315901.squarefree⟩⟩


private theorem good110 : Squarefree (110^6+110+1 : ℕ) := by
  rw [show (110^6+110+1 : ℕ) = 7*(59*(4289493947)) by norm_num]
  exact Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue7.squarefree, Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue59.squarefree, primeValue4289493947.squarefree⟩⟩


private theorem good111 : Squarefree (111^6+111+1 : ℕ) := by
  rw [show (111^6+111+1 : ℕ) = 966631*(1934983) by norm_num]
  exact Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue966631.squarefree, primeValue1934983.squarefree⟩


private theorem good112 : Squarefree (112^6+112+1 : ℕ) := by
  rw [show (112^6+112+1 : ℕ) = 3*(23201*(28358299)) by norm_num]
  exact Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue3.squarefree, Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue23201.squarefree, primeValue28358299.squarefree⟩⟩


private theorem good113 : Squarefree (113^6+113+1 : ℕ) := by
  rw [show (113^6+113+1 : ℕ) = 7841*(265521203) by norm_num]
  exact Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue7841.squarefree, primeValue265521203.squarefree⟩


private theorem good114 : Squarefree (114^6+114+1 : ℕ) := by
  rw [show (114^6+114+1 : ℕ) = 71*(1907*(16211383)) by norm_num]
  exact Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue71.squarefree, Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue1907.squarefree, primeValue16211383.squarefree⟩⟩


private theorem good116 : Squarefree (116^6+116+1 : ℕ) := by
  rw [show (116^6+116+1 : ℕ) = 611879*(3981827) by norm_num]
  exact Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue611879.squarefree, primeValue3981827.squarefree⟩


private theorem good117 : Squarefree (117^6+117+1 : ℕ) := by
  rw [show (117^6+117+1 : ℕ) = 7*(20639*(17755319)) by norm_num]
  exact Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue7.squarefree, Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue20639.squarefree, primeValue17755319.squarefree⟩⟩


private theorem good118 : Squarefree (118^6+118+1 : ℕ) := by
  rw [show (118^6+118+1 : ℕ) = 3*(41*(167*(1567*(83869)))) by norm_num]
  exact Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue3.squarefree, Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue41.squarefree, Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue167.squarefree, Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue1567.squarefree, primeValue83869.squarefree⟩⟩⟩⟩


private theorem good119 : Squarefree (119^6+119+1 : ℕ) := by
  rw [show (119^6+119+1 : ℕ) = 1223*(2321963087) by norm_num]
  exact Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue1223.squarefree, primeValue2321963087.squarefree⟩


private theorem good120 : Squarefree (120^6+120+1 : ℕ) := by
  rw [show (120^6+120+1 : ℕ) = 53*(101*(1297*(430081))) by norm_num]
  exact Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue53.squarefree, Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue101.squarefree, Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue1297.squarefree, primeValue430081.squarefree⟩⟩⟩


private theorem good121 : Squarefree (121^6+121+1 : ℕ) := by
  rw [show (121^6+121+1 : ℕ) = 3*(29*(49877*(723257))) by norm_num]
  exact Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue3.squarefree, Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue29.squarefree, Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue49877.squarefree, primeValue723257.squarefree⟩⟩⟩


private theorem good122 : Squarefree (122^6+122+1 : ℕ) := by
  rw [show (122^6+122+1 : ℕ) = 127*(25963023301) by norm_num]
  exact Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue127.squarefree, primeValue25963023301.squarefree⟩


private theorem good123 : Squarefree (123^6+123+1 : ℕ) := by
  rw [show (123^6+123+1 : ℕ) = 97*(997*(2251*(15907))) by norm_num]
  exact Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue97.squarefree, Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue997.squarefree, Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue2251.squarefree, primeValue15907.squarefree⟩⟩⟩


private theorem good125 : Squarefree (125^6+125+1 : ℕ) := by
  rw [show (125^6+125+1 : ℕ) = 193*(431*(2693*(17029))) by norm_num]
  exact Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue193.squarefree, Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue431.squarefree, Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue2693.squarefree, primeValue17029.squarefree⟩⟩⟩


private theorem good126 : Squarefree (126^6+126+1 : ℕ) := by
  rw [show (126^6+126+1 : ℕ) = 11*(17*(21398417869)) by norm_num]
  exact Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue11.squarefree, Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue17.squarefree, primeValue21398417869.squarefree⟩⟩


private theorem good127 : Squarefree (127^6+127+1 : ℕ) := by
  rw [show (127^6+127+1 : ℕ) = 3*(22721*(61556459)) by norm_num]
  exact Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue3.squarefree, Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue22721.squarefree, primeValue61556459.squarefree⟩⟩


private theorem good128 : Squarefree (128^6+128+1 : ℕ) := by
  rw [show (128^6+128+1 : ℕ) = 4398046511233 by norm_num]
  exact primeValue4398046511233.squarefree


private theorem good129 : Squarefree (129^6+129+1 : ℕ) := by
  rw [show (129^6+129+1 : ℕ) = 241919*(19048829) by norm_num]
  exact Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue241919.squarefree, primeValue19048829.squarefree⟩


private theorem good130 : Squarefree (130^6+130+1 : ℕ) := by
  rw [show (130^6+130+1 : ℕ) = 3*(53*(105649*(287341))) by norm_num]
  exact Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue3.squarefree, Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue53.squarefree, Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue105649.squarefree, primeValue287341.squarefree⟩⟩⟩


private theorem good131 : Squarefree (131^6+131+1 : ℕ) := by
  rw [show (131^6+131+1 : ℕ) = 7*(191*(14303*(264283))) by norm_num]
  exact Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue7.squarefree, Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue191.squarefree, Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue14303.squarefree, primeValue264283.squarefree⟩⟩⟩


private theorem good132 : Squarefree (132^6+132+1 : ℕ) := by
  rw [show (132^6+132+1 : ℕ) = 83*(149*(3463*(123517))) by norm_num]
  exact Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue83.squarefree, Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue149.squarefree, Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue3463.squarefree, primeValue123517.squarefree⟩⟩⟩


private theorem good134 : Squarefree (134^6+134+1 : ℕ) := by
  rw [show (134^6+134+1 : ℕ) = 2159537*(2680823) by norm_num]
  exact Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue2159537.squarefree, primeValue2680823.squarefree⟩


private theorem good135 : Squarefree (135^6+135+1 : ℕ) := by
  rw [show (135^6+135+1 : ℕ) = 45247*(133786663) by norm_num]
  exact Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue45247.squarefree, primeValue133786663.squarefree⟩


private theorem good136 : Squarefree (136^6+136+1 : ℕ) := by
  rw [show (136^6+136+1 : ℕ) = 3*(67*(199*(3461*(45707)))) by norm_num]
  exact Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue3.squarefree, Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue67.squarefree, Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue199.squarefree, Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue3461.squarefree, primeValue45707.squarefree⟩⟩⟩⟩


private theorem good137 : Squarefree (137^6+137+1 : ℕ) := by
  rw [show (137^6+137+1 : ℕ) = 11*(113*(5319272929)) by norm_num]
  exact Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue11.squarefree, Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue113.squarefree, primeValue5319272929.squarefree⟩⟩


private theorem good138 : Squarefree (138^6+138+1 : ℕ) := by
  rw [show (138^6+138+1 : ℕ) = 7*(2939*(335719751)) by norm_num]
  exact Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue7.squarefree, Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue2939.squarefree, primeValue335719751.squarefree⟩⟩


private theorem good139 : Squarefree (139^6+139+1 : ℕ) := by
  rw [show (139^6+139+1 : ℕ) = 3*(2404183137767) by norm_num]
  exact Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue3.squarefree, primeValue2404183137767.squarefree⟩


private theorem good140 : Squarefree (140^6+140+1 : ℕ) := by
  rw [show (140^6+140+1 : ℕ) = 191*(39421654451) by norm_num]
  exact Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue191.squarefree, primeValue39421654451.squarefree⟩


private theorem good141 : Squarefree (141^6+141+1 : ℕ) := by
  rw [show (141^6+141+1 : ℕ) = 7858047974983 by norm_num]
  exact primeValue7858047974983.squarefree


private theorem good143 : Squarefree (143^6+143+1 : ℕ) := by
  rw [show (143^6+143+1 : ℕ) = 17*(269*(1869885541)) by norm_num]
  exact Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue17.squarefree, Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue269.squarefree, primeValue1869885541.squarefree⟩⟩


private theorem good144 : Squarefree (144^6+144+1 : ℕ) := by
  rw [show (144^6+144+1 : ℕ) = 293*(7079*(4298683)) by norm_num]
  exact Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue293.squarefree, Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue7079.squarefree, primeValue4298683.squarefree⟩⟩


private theorem good145 : Squarefree (145^6+145+1 : ℕ) := by
  rw [show (145^6+145+1 : ℕ) = 3*(7*(442576875751)) by norm_num]
  exact Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue3.squarefree, Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue7.squarefree, primeValue442576875751.squarefree⟩⟩


private theorem good146 : Squarefree (146^6+146+1 : ℕ) := by
  rw [show (146^6+146+1 : ℕ) = 31*(97*(3220947949)) by norm_num]
  exact Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue31.squarefree, Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue97.squarefree, primeValue3220947949.squarefree⟩⟩


private theorem good147 : Squarefree (147^6+147+1 : ℕ) := by
  rw [show (147^6+147+1 : ℕ) = 170047*(59338291) by norm_num]
  exact Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue170047.squarefree, primeValue59338291.squarefree⟩


private theorem good148 : Squarefree (148^6+148+1 : ℕ) := by
  rw [show (148^6+148+1 : ℕ) = 3*(11*(1361*(233990501))) by norm_num]
  exact Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue3.squarefree, Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue11.squarefree, Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue1361.squarefree, primeValue233990501.squarefree⟩⟩⟩


private theorem good149 : Squarefree (149^6+149+1 : ℕ) := by
  rw [show (149^6+149+1 : ℕ) = 79*(491*(282103859)) by norm_num]
  exact Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue79.squarefree, Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue491.squarefree, primeValue282103859.squarefree⟩⟩


private theorem good150 : Squarefree (150^6+150+1 : ℕ) := by
  rw [show (150^6+150+1 : ℕ) = 29*(72689*(5403571)) by norm_num]
  exact Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue29.squarefree, Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue72689.squarefree, primeValue5403571.squarefree⟩⟩


private theorem good153 : Squarefree (153^6+153+1 : ℕ) := by
  rw [show (153^6+153+1 : ℕ) = 12827693807083 by norm_num]
  exact primeValue12827693807083.squarefree


private theorem good154 : Squarefree (154^6+154+1 : ℕ) := by
  rw [show (154^6+154+1 : ℕ) = 3*(4446344108617) by norm_num]
  exact Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue3.squarefree, primeValue4446344108617.squarefree⟩


private theorem good155 : Squarefree (155^6+155+1 : ℕ) := by
  rw [show (155^6+155+1 : ℕ) = 13867245015781 by norm_num]
  exact primeValue13867245015781.squarefree


private theorem good156 : Squarefree (156^6+156+1 : ℕ) := by
  rw [show (156^6+156+1 : ℕ) = 14412774445213 by norm_num]
  exact primeValue14412774445213.squarefree


private theorem good157 : Squarefree (157^6+157+1 : ℕ) := by
  rw [show (157^6+157+1 : ℕ) = 3*(4992023943869) by norm_num]
  exact Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue3.squarefree, primeValue4992023943869.squarefree⟩


private theorem good158 : Squarefree (158^6+158+1 : ℕ) := by
  rw [show (158^6+158+1 : ℕ) = 15557597153503 by norm_num]
  exact primeValue15557597153503.squarefree


private theorem good159 : Squarefree (159^6+159+1 : ℕ) := by
  rw [show (159^6+159+1 : ℕ) = 7*(11*(41*(5118092893))) by norm_num]
  exact Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue7.squarefree, Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue11.squarefree, Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue41.squarefree, primeValue5118092893.squarefree⟩⟩⟩


private theorem good161 : Squarefree (161^6+161+1 : ℕ) := by
  rw [show (161^6+161+1 : ℕ) = 4507*(4801*(804889)) by norm_num]
  exact Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue4507.squarefree, Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue4801.squarefree, primeValue804889.squarefree⟩⟩


private theorem good162 : Squarefree (162^6+162+1 : ℕ) := by
  rw [show (162^6+162+1 : ℕ) = 487*(20431*(1816651)) by norm_num]
  exact Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue487.squarefree, Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue20431.squarefree, primeValue1816651.squarefree⟩⟩


private theorem good163 : Squarefree (163^6+163+1 : ℕ) := by
  rw [show (163^6+163+1 : ℕ) = 3*(24181*(258541411)) by norm_num]
  exact Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue3.squarefree, Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue24181.squarefree, primeValue258541411.squarefree⟩⟩


private theorem good164 : Squarefree (164^6+164+1 : ℕ) := by
  rw [show (164^6+164+1 : ℕ) = 6007*(3238959043) by norm_num]
  exact Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue6007.squarefree, primeValue3238959043.squarefree⟩


private theorem good165 : Squarefree (165^6+165+1 : ℕ) := by
  rw [show (165^6+165+1 : ℕ) = 1375357*(14671963) by norm_num]
  exact Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue1375357.squarefree, primeValue14671963.squarefree⟩


private theorem good166 : Squarefree (166^6+166+1 : ℕ) := by
  rw [show (166^6+166+1 : ℕ) = 3*(7*(97*(5573*(1843183)))) by norm_num]
  exact Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue3.squarefree, Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue7.squarefree, Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue97.squarefree, Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue5573.squarefree, primeValue1843183.squarefree⟩⟩⟩⟩


private theorem good167 : Squarefree (167^6+167+1 : ℕ) := by
  rw [show (167^6+167+1 : ℕ) = 59*(294997*(1246319)) by norm_num]
  exact Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue59.squarefree, Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue294997.squarefree, primeValue1246319.squarefree⟩⟩


private theorem good168 : Squarefree (168^6+168+1 : ℕ) := by
  rw [show (168^6+168+1 : ℕ) = 1463353*(15364081) by norm_num]
  exact Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue1463353.squarefree, primeValue15364081.squarefree⟩


private theorem good170 : Squarefree (170^6+170+1 : ℕ) := by
  rw [show (170^6+170+1 : ℕ) = 11*(285301*(7691261)) by norm_num]
  exact Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue11.squarefree, Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue285301.squarefree, primeValue7691261.squarefree⟩⟩


private theorem good171 : Squarefree (171^6+171+1 : ℕ) := by
  rw [show (171^6+171+1 : ℕ) = 1493*(16746222401) by norm_num]
  exact Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue1493.squarefree, primeValue16746222401.squarefree⟩


private theorem good172 : Squarefree (172^6+172+1 : ℕ) := by
  rw [show (172^6+172+1 : ℕ) = 3*(1259*(6855256301)) by norm_num]
  exact Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue3.squarefree, Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue1259.squarefree, primeValue6855256301.squarefree⟩⟩


private theorem good173 : Squarefree (173^6+173+1 : ℕ) := by
  rw [show (173^6+173+1 : ℕ) = 7*(53*(72260790653)) by norm_num]
  exact Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue7.squarefree, Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue53.squarefree, primeValue72260790653.squarefree⟩⟩


private theorem good174 : Squarefree (174^6+174+1 : ℕ) := by
  rw [show (174^6+174+1 : ℕ) = 659*(10781*(3906169)) by norm_num]
  exact Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue659.squarefree, Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue10781.squarefree, primeValue3906169.squarefree⟩⟩


private theorem good175 : Squarefree (175^6+175+1 : ℕ) := by
  rw [show (175^6+175+1 : ℕ) = 3*(163*(653*(2311*(38923)))) by norm_num]
  exact Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue3.squarefree, Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue163.squarefree, Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue653.squarefree, Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue2311.squarefree, primeValue38923.squarefree⟩⟩⟩⟩


private theorem good176 : Squarefree (176^6+176+1 : ℕ) := by
  rw [show (176^6+176+1 : ℕ) = 29721861554353 by norm_num]
  exact primeValue29721861554353.squarefree


private theorem good177 : Squarefree (177^6+177+1 : ℕ) := by
  rw [show (177^6+177+1 : ℕ) = 17*(31*(197*(296184793))) by norm_num]
  exact Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue17.squarefree, Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue31.squarefree, Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue197.squarefree, primeValue296184793.squarefree⟩⟩⟩


private theorem good179 : Squarefree (179^6+179+1 : ℕ) := by
  rw [show (179^6+179+1 : ℕ) = 29*(111623*(10161703)) by norm_num]
  exact Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue29.squarefree, Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue111623.squarefree, primeValue10161703.squarefree⟩⟩


private theorem good180 : Squarefree (180^6+180+1 : ℕ) := by
  rw [show (180^6+180+1 : ℕ) = 7*(127*(5693*(6720353))) by norm_num]
  exact Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue7.squarefree, Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue127.squarefree, Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue5693.squarefree, primeValue6720353.squarefree⟩⟩⟩


private theorem good181 : Squarefree (181^6+181+1 : ℕ) := by
  rw [show (181^6+181+1 : ℕ) = 3*(11*(39313*(27103247))) by norm_num]
  exact Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue3.squarefree, Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue11.squarefree, Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue39313.squarefree, primeValue27103247.squarefree⟩⟩⟩


private theorem good182 : Squarefree (182^6+182+1 : ℕ) := by
  rw [show (182^6+182+1 : ℕ) = 36343632130807 by norm_num]
  exact primeValue36343632130807.squarefree


private theorem good183 : Squarefree (183^6+183+1 : ℕ) := by
  rw [show (183^6+183+1 : ℕ) = 41*(53*(94597*(182713))) by norm_num]
  exact Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue41.squarefree, Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue53.squarefree, Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue94597.squarefree, primeValue182713.squarefree⟩⟩⟩


private theorem good184 : Squarefree (184^6+184+1 : ℕ) := by
  rw [show (184^6+184+1 : ℕ) = 3*(12935573362067) by norm_num]
  exact Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue3.squarefree, primeValue12935573362067.squarefree⟩


private theorem good185 : Squarefree (185^6+185+1 : ℕ) := by
  rw [show (185^6+185+1 : ℕ) = 71*(463*(1219525907)) by norm_num]
  exact Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue71.squarefree, Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue463.squarefree, primeValue1219525907.squarefree⟩⟩


private theorem good186 : Squarefree (186^6+186+1 : ℕ) := by
  rw [show (186^6+186+1 : ℕ) = 571*(6841*(10600393)) by norm_num]
  exact Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue571.squarefree, Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue6841.squarefree, primeValue10600393.squarefree⟩⟩


private theorem good188 : Squarefree (188^6+188+1 : ℕ) := by
  rw [show (188^6+188+1 : ℕ) = 179*(246657351887) by norm_num]
  exact Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue179.squarefree, primeValue246657351887.squarefree⟩


private theorem good189 : Squarefree (189^6+189+1 : ℕ) := by
  rw [show (189^6+189+1 : ℕ) = 1373*(33197110787) by norm_num]
  exact Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue1373.squarefree, primeValue33197110787.squarefree⟩


private theorem good190 : Squarefree (190^6+190+1 : ℕ) := by
  rw [show (190^6+190+1 : ℕ) = 3*(4523*(32587*(106397))) by norm_num]
  exact Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue3.squarefree, Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue4523.squarefree, Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue32587.squarefree, primeValue106397.squarefree⟩⟩⟩


private theorem good191 : Squarefree (191^6+191+1 : ℕ) := by
  rw [show (191^6+191+1 : ℕ) = 48551226272833 by norm_num]
  exact primeValue48551226272833.squarefree


private theorem good193 : Squarefree (193^6+193+1 : ℕ) := by
  rw [show (193^6+193+1 : ℕ) = 3*(17227513516481) by norm_num]
  exact Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue3.squarefree, primeValue17227513516481.squarefree⟩


private theorem good194 : Squarefree (194^6+194+1 : ℕ) := by
  rw [show (194^6+194+1 : ℕ) = 7*(17*(9467*(47320687))) by norm_num]
  exact Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue7.squarefree, Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue17.squarefree, Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue9467.squarefree, primeValue47320687.squarefree⟩⟩⟩


private theorem good195 : Squarefree (195^6+195+1 : ℕ) := by
  rw [show (195^6+195+1 : ℕ) = 157*(1409*(14221*(17477))) by norm_num]
  exact Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue157.squarefree, Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue1409.squarefree, Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue14221.squarefree, primeValue17477.squarefree⟩⟩⟩


private theorem good197 : Squarefree (197^6+197+1 : ℕ) := by
  rw [show (197^6+197+1 : ℕ) = 58451728309327 by norm_num]
  exact primeValue58451728309327.squarefree


private theorem good198 : Squarefree (198^6+198+1 : ℕ) := by
  rw [show (198^6+198+1 : ℕ) = 49811*(1209667133) by norm_num]
  exact Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue49811.squarefree, primeValue1209667133.squarefree⟩


private theorem good199 : Squarefree (199^6+199+1 : ℕ) := by
  rw [show (199^6+199+1 : ℕ) = 3*(1459*(14188677313)) by norm_num]
  exact Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue3.squarefree, Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue1459.squarefree, primeValue14188677313.squarefree⟩⟩


private theorem good200 : Squarefree (200^6+200+1 : ℕ) := by
  rw [show (200^6+200+1 : ℕ) = 41*(137*(4127*(2760839))) by norm_num]
  exact Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue41.squarefree, Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue137.squarefree, Nat.squarefree_mul_iff.mpr ⟨by decide, primeValue4127.squarefree, primeValue2760839.squarefree⟩⟩⟩

set_option maxHeartbeats 400000 in
set_option maxRecDepth 12000 in
private theorem goodSubset : affineGood.toFinset ⊆
    (Finset.Icc (1:ℕ) 200).filter (fun n => Squarefree (n^6+n+1)) := by
  intro n hn
  simp only [List.mem_toFinset, affineGood, List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Finset.mem_filter.mpr ⟨by decide, good1⟩
  · exact Finset.mem_filter.mpr ⟨by decide, good2⟩
  · exact Finset.mem_filter.mpr ⟨by decide, good3⟩
  · exact Finset.mem_filter.mpr ⟨by decide, good4⟩
  · exact Finset.mem_filter.mpr ⟨by decide, good6⟩
  · exact Finset.mem_filter.mpr ⟨by decide, good8⟩
  · exact Finset.mem_filter.mpr ⟨by decide, good9⟩
  · exact Finset.mem_filter.mpr ⟨by decide, good10⟩
  · exact Finset.mem_filter.mpr ⟨by decide, good11⟩
  · exact Finset.mem_filter.mpr ⟨by decide, good12⟩
  · exact Finset.mem_filter.mpr ⟨by decide, good13⟩
  · exact Finset.mem_filter.mpr ⟨by decide, good14⟩
  · exact Finset.mem_filter.mpr ⟨by decide, good15⟩
  · exact Finset.mem_filter.mpr ⟨by decide, good17⟩
  · exact Finset.mem_filter.mpr ⟨by decide, good18⟩
  · exact Finset.mem_filter.mpr ⟨by decide, good19⟩
  · exact Finset.mem_filter.mpr ⟨by decide, good20⟩
  · exact Finset.mem_filter.mpr ⟨by decide, good21⟩
  · exact Finset.mem_filter.mpr ⟨by decide, good22⟩
  · exact Finset.mem_filter.mpr ⟨by decide, good23⟩
  · exact Finset.mem_filter.mpr ⟨by decide, good24⟩
  · exact Finset.mem_filter.mpr ⟨by decide, good26⟩
  · exact Finset.mem_filter.mpr ⟨by decide, good27⟩
  · exact Finset.mem_filter.mpr ⟨by decide, good28⟩
  · exact Finset.mem_filter.mpr ⟨by decide, good29⟩
  · exact Finset.mem_filter.mpr ⟨by decide, good30⟩
  · exact Finset.mem_filter.mpr ⟨by decide, good31⟩
  · exact Finset.mem_filter.mpr ⟨by decide, good32⟩
  · exact Finset.mem_filter.mpr ⟨by decide, good33⟩
  · exact Finset.mem_filter.mpr ⟨by decide, good35⟩
  · exact Finset.mem_filter.mpr ⟨by decide, good37⟩
  · exact Finset.mem_filter.mpr ⟨by decide, good38⟩
  · exact Finset.mem_filter.mpr ⟨by decide, good39⟩
  · exact Finset.mem_filter.mpr ⟨by decide, good40⟩
  · exact Finset.mem_filter.mpr ⟨by decide, good42⟩
  · exact Finset.mem_filter.mpr ⟨by decide, good44⟩
  · exact Finset.mem_filter.mpr ⟨by decide, good45⟩
  · exact Finset.mem_filter.mpr ⟨by decide, good46⟩
  · exact Finset.mem_filter.mpr ⟨by decide, good47⟩
  · exact Finset.mem_filter.mpr ⟨by decide, good48⟩
  · exact Finset.mem_filter.mpr ⟨by decide, good49⟩
  · exact Finset.mem_filter.mpr ⟨by decide, good50⟩
  · exact Finset.mem_filter.mpr ⟨by decide, good51⟩
  · exact Finset.mem_filter.mpr ⟨by decide, good53⟩
  · exact Finset.mem_filter.mpr ⟨by decide, good55⟩
  · exact Finset.mem_filter.mpr ⟨by decide, good56⟩
  · exact Finset.mem_filter.mpr ⟨by decide, good57⟩
  · exact Finset.mem_filter.mpr ⟨by decide, good58⟩
  · exact Finset.mem_filter.mpr ⟨by decide, good59⟩
  · exact Finset.mem_filter.mpr ⟨by decide, good60⟩
  · exact Finset.mem_filter.mpr ⟨by decide, good62⟩
  · exact Finset.mem_filter.mpr ⟨by decide, good63⟩
  · exact Finset.mem_filter.mpr ⟨by decide, good64⟩
  · exact Finset.mem_filter.mpr ⟨by decide, good65⟩
  · exact Finset.mem_filter.mpr ⟨by decide, good66⟩
  · exact Finset.mem_filter.mpr ⟨by decide, good67⟩
  · exact Finset.mem_filter.mpr ⟨by decide, good68⟩
  · exact Finset.mem_filter.mpr ⟨by decide, good69⟩
  · exact Finset.mem_filter.mpr ⟨by decide, good72⟩
  · exact Finset.mem_filter.mpr ⟨by decide, good73⟩
  · exact Finset.mem_filter.mpr ⟨by decide, good74⟩
  · exact Finset.mem_filter.mpr ⟨by decide, good75⟩
  · exact Finset.mem_filter.mpr ⟨by decide, good76⟩
  · exact Finset.mem_filter.mpr ⟨by decide, good77⟩
  · exact Finset.mem_filter.mpr ⟨by decide, good78⟩
  · exact Finset.mem_filter.mpr ⟨by decide, good80⟩
  · exact Finset.mem_filter.mpr ⟨by decide, good81⟩
  · exact Finset.mem_filter.mpr ⟨by decide, good82⟩
  · exact Finset.mem_filter.mpr ⟨by decide, good83⟩
  · exact Finset.mem_filter.mpr ⟨by decide, good84⟩
  · exact Finset.mem_filter.mpr ⟨by decide, good85⟩
  · exact Finset.mem_filter.mpr ⟨by decide, good86⟩
  · exact Finset.mem_filter.mpr ⟨by decide, good87⟩
  · exact Finset.mem_filter.mpr ⟨by decide, good89⟩
  · exact Finset.mem_filter.mpr ⟨by decide, good90⟩
  · exact Finset.mem_filter.mpr ⟨by decide, good91⟩
  · exact Finset.mem_filter.mpr ⟨by decide, good92⟩
  · exact Finset.mem_filter.mpr ⟨by decide, good93⟩
  · exact Finset.mem_filter.mpr ⟨by decide, good94⟩
  · exact Finset.mem_filter.mpr ⟨by decide, good95⟩
  · exact Finset.mem_filter.mpr ⟨by decide, good96⟩
  · exact Finset.mem_filter.mpr ⟨by decide, good98⟩
  · exact Finset.mem_filter.mpr ⟨by decide, good99⟩
  · exact Finset.mem_filter.mpr ⟨by decide, good100⟩
  · exact Finset.mem_filter.mpr ⟨by decide, good101⟩
  · exact Finset.mem_filter.mpr ⟨by decide, good102⟩
  · exact Finset.mem_filter.mpr ⟨by decide, good104⟩
  · exact Finset.mem_filter.mpr ⟨by decide, good105⟩
  · exact Finset.mem_filter.mpr ⟨by decide, good107⟩
  · exact Finset.mem_filter.mpr ⟨by decide, good108⟩
  · exact Finset.mem_filter.mpr ⟨by decide, good109⟩
  · exact Finset.mem_filter.mpr ⟨by decide, good110⟩
  · exact Finset.mem_filter.mpr ⟨by decide, good111⟩
  · exact Finset.mem_filter.mpr ⟨by decide, good112⟩
  · exact Finset.mem_filter.mpr ⟨by decide, good113⟩
  · exact Finset.mem_filter.mpr ⟨by decide, good114⟩
  · exact Finset.mem_filter.mpr ⟨by decide, good116⟩
  · exact Finset.mem_filter.mpr ⟨by decide, good117⟩
  · exact Finset.mem_filter.mpr ⟨by decide, good118⟩
  · exact Finset.mem_filter.mpr ⟨by decide, good119⟩
  · exact Finset.mem_filter.mpr ⟨by decide, good120⟩
  · exact Finset.mem_filter.mpr ⟨by decide, good121⟩
  · exact Finset.mem_filter.mpr ⟨by decide, good122⟩
  · exact Finset.mem_filter.mpr ⟨by decide, good123⟩
  · exact Finset.mem_filter.mpr ⟨by decide, good125⟩
  · exact Finset.mem_filter.mpr ⟨by decide, good126⟩
  · exact Finset.mem_filter.mpr ⟨by decide, good127⟩
  · exact Finset.mem_filter.mpr ⟨by decide, good128⟩
  · exact Finset.mem_filter.mpr ⟨by decide, good129⟩
  · exact Finset.mem_filter.mpr ⟨by decide, good130⟩
  · exact Finset.mem_filter.mpr ⟨by decide, good131⟩
  · exact Finset.mem_filter.mpr ⟨by decide, good132⟩
  · exact Finset.mem_filter.mpr ⟨by decide, good134⟩
  · exact Finset.mem_filter.mpr ⟨by decide, good135⟩
  · exact Finset.mem_filter.mpr ⟨by decide, good136⟩
  · exact Finset.mem_filter.mpr ⟨by decide, good137⟩
  · exact Finset.mem_filter.mpr ⟨by decide, good138⟩
  · exact Finset.mem_filter.mpr ⟨by decide, good139⟩
  · exact Finset.mem_filter.mpr ⟨by decide, good140⟩
  · exact Finset.mem_filter.mpr ⟨by decide, good141⟩
  · exact Finset.mem_filter.mpr ⟨by decide, good143⟩
  · exact Finset.mem_filter.mpr ⟨by decide, good144⟩
  · exact Finset.mem_filter.mpr ⟨by decide, good145⟩
  · exact Finset.mem_filter.mpr ⟨by decide, good146⟩
  · exact Finset.mem_filter.mpr ⟨by decide, good147⟩
  · exact Finset.mem_filter.mpr ⟨by decide, good148⟩
  · exact Finset.mem_filter.mpr ⟨by decide, good149⟩
  · exact Finset.mem_filter.mpr ⟨by decide, good150⟩
  · exact Finset.mem_filter.mpr ⟨by decide, good153⟩
  · exact Finset.mem_filter.mpr ⟨by decide, good154⟩
  · exact Finset.mem_filter.mpr ⟨by decide, good155⟩
  · exact Finset.mem_filter.mpr ⟨by decide, good156⟩
  · exact Finset.mem_filter.mpr ⟨by decide, good157⟩
  · exact Finset.mem_filter.mpr ⟨by decide, good158⟩
  · exact Finset.mem_filter.mpr ⟨by decide, good159⟩
  · exact Finset.mem_filter.mpr ⟨by decide, good161⟩
  · exact Finset.mem_filter.mpr ⟨by decide, good162⟩
  · exact Finset.mem_filter.mpr ⟨by decide, good163⟩
  · exact Finset.mem_filter.mpr ⟨by decide, good164⟩
  · exact Finset.mem_filter.mpr ⟨by decide, good165⟩
  · exact Finset.mem_filter.mpr ⟨by decide, good166⟩
  · exact Finset.mem_filter.mpr ⟨by decide, good167⟩
  · exact Finset.mem_filter.mpr ⟨by decide, good168⟩
  · exact Finset.mem_filter.mpr ⟨by decide, good170⟩
  · exact Finset.mem_filter.mpr ⟨by decide, good171⟩
  · exact Finset.mem_filter.mpr ⟨by decide, good172⟩
  · exact Finset.mem_filter.mpr ⟨by decide, good173⟩
  · exact Finset.mem_filter.mpr ⟨by decide, good174⟩
  · exact Finset.mem_filter.mpr ⟨by decide, good175⟩
  · exact Finset.mem_filter.mpr ⟨by decide, good176⟩
  · exact Finset.mem_filter.mpr ⟨by decide, good177⟩
  · exact Finset.mem_filter.mpr ⟨by decide, good179⟩
  · exact Finset.mem_filter.mpr ⟨by decide, good180⟩
  · exact Finset.mem_filter.mpr ⟨by decide, good181⟩
  · exact Finset.mem_filter.mpr ⟨by decide, good182⟩
  · exact Finset.mem_filter.mpr ⟨by decide, good183⟩
  · exact Finset.mem_filter.mpr ⟨by decide, good184⟩
  · exact Finset.mem_filter.mpr ⟨by decide, good185⟩
  · exact Finset.mem_filter.mpr ⟨by decide, good186⟩
  · exact Finset.mem_filter.mpr ⟨by decide, good188⟩
  · exact Finset.mem_filter.mpr ⟨by decide, good189⟩
  · exact Finset.mem_filter.mpr ⟨by decide, good190⟩
  · exact Finset.mem_filter.mpr ⟨by decide, good191⟩
  · exact Finset.mem_filter.mpr ⟨by decide, good193⟩
  · exact Finset.mem_filter.mpr ⟨by decide, good194⟩
  · exact Finset.mem_filter.mpr ⟨by decide, good195⟩
  · exact Finset.mem_filter.mpr ⟨by decide, good197⟩
  · exact Finset.mem_filter.mpr ⟨by decide, good198⟩
  · exact Finset.mem_filter.mpr ⟨by decide, good199⟩
  · exact Finset.mem_filter.mpr ⟨by decide, good200⟩

set_option maxRecDepth 12000 in
private theorem at_least :
    170 ≤ ((Finset.Icc (1:ℕ) 200).filter (fun n => Squarefree (n^6+n+1))).card := by
  have hn : affineGood.Nodup := by decide
  have hc : affineGood.toFinset.card = 170 := by
    rw [List.toFinset_card_of_nodup hn]
    rfl
  have h := Finset.card_le_card goodSubset
  rw [hc] at h
  exact h

theorem target_bound : target_pred (170) := by
  unfold target_pred
  exact_mod_cast at_least

end SharpBounds

#print axioms SharpBounds.target_bound
