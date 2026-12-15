import LemoineConjectureDag.Specs

open scoped Classical

namespace LemoineConjectureDag.LemoineOddShard2

private def primeTest (p : ℕ) : Bool :=
  decide (2 ≤ p) && (List.range' 2 99).all (fun d => decide (p ≤ d ∨ p % d ≠ 0))

private theorem primeTest_sound {p : ℕ} (hp : primeTest p = true) (hmax : p ≤ 10001) :
    Nat.Prime p := by
  obtain ⟨h₂, ht⟩ := Bool.and_eq_true_iff.mp hp
  have hp₂ : 2 ≤ p := of_decide_eq_true h₂
  by_contra h
  have hd₂ : 2 ≤ p.minFac := (Nat.minFac_prime (by omega)).two_le
  have hdlt : p.minFac < p := (Nat.not_prime_iff_minFac_lt hp₂).mp h
  have hsq := Nat.minFac_sq_le_self (by omega : 0 < p) h
  have hdmax : p.minFac ≤ 100 := by
    by_contra! h'
    have hh := Nat.mul_le_mul (show 101 ≤ p.minFac by omega) (show 101 ≤ p.minFac by omega)
    rw [pow_two] at hsq
    omega
  have hmem : p.minFac ∈ List.range' 2 99 := List.mem_range'_1.mpr ⟨hd₂, by omega⟩
  have htest : p ≤ p.minFac ∨ p % p.minFac ≠ 0 :=
    of_decide_eq_true (List.all_eq_true.mp ht _ hmem)
  exact htest.elim (not_le.mpr hdlt) (fun h' => h' (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd p)))

private def check : ℕ → List ℕ → Bool
  | _, [] => true
  | n, q :: qs =>
    (decide (2 * q ≤ n) && primeTest q && primeTest (n - 2 * q)) && check (n + 2) qs

private theorem check_sound {qs : List ℕ} {lo i : ℕ} (h : check lo qs = true)
    (hi : i < qs.length) (hmax : lo + 2 * i ≤ 10001) :
    Specs.HasLemoineRep (lo + 2 * i) := by
  induction qs generalizing lo i with
  | nil => simp at hi
  | cons q qs ih =>
    obtain ⟨hq, htail⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨hq₂, hp⟩ := Bool.and_eq_true_iff.mp hq
    obtain ⟨hfit, hqPrime⟩ := Bool.and_eq_true_iff.mp hq₂
    cases i with
    | zero =>
      have hle : 2 * q ≤ lo := of_decide_eq_true hfit
      refine ⟨lo - 2 * q, q, primeTest_sound hp (by omega),
        primeTest_sound hqPrime (by omega), by omega⟩
    | succ i =>
      rw [show lo + 2 * (i + 1) = (lo + 2) + 2 * i by omega]
      exact ih htail (by simp at hi; omega) (by omega)

private theorem segment_sound {lo count : ℕ} {qs : List ℕ}
    (hlen : qs.length = count) (hcheck : check lo qs = true)
    (hloOdd : lo % 2 = 1) (n : ℕ) (hlo : lo ≤ n) (hhi : n < lo + 2 * count)
    (hmax : n ≤ 10001) (hn : n % 2 = 1) : Specs.HasLemoineRep n := by
  have hidx : (n - lo) / 2 < qs.length := by omega
  have he : lo + 2 * ((n - lo) / 2) = n := by omega
  simpa only [he] using check_sound hcheck hidx (by omega)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
private theorem segment_5003 (n : ℕ) (hlo : 5003 ≤ n) (hhi : n < 5131)
    (hmax : n ≤ 10001) (hn : n % 2 = 1) : Specs.HasLemoineRep n :=
  segment_sound (lo := 5003) (count := 64) (qs :=
    [2, 3, 2, 3, 19, 2, 2, 3, 5, 5, 7, 2, 2, 3, 5, 5,
     7, 7, 23, 19, 2, 3, 13, 5, 29, 7, 2, 3, 19, 5, 2, 3,
     23, 5, 31, 7, 41, 13, 29, 2, 3, 2, 3, 19, 2, 3, 7, 5,
     11, 7, 2, 2, 3, 5, 2, 3, 7, 2, 3, 7, 2, 3, 7, 5])
    rfl rfl rfl n hlo hhi hmax hn

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
private theorem segment_5131 (n : ℕ) (hlo : 5131 ≤ n) (hhi : n < 5259)
    (hmax : n ≤ 10001) (hn : n % 2 = 1) : Specs.HasLemoineRep n :=
  segment_sound (lo := 5131) (count := 64) (qs :=
    [61, 7, 11, 19, 13, 11, 31, 13, 17, 31, 2, 3, 37, 2, 3, 7,
     5, 23, 7, 11, 2, 3, 2, 3, 13, 5, 2, 3, 17, 5, 19, 2,
     3, 13, 5, 2, 3, 13, 5, 19, 7, 2, 3, 19, 5, 37, 7, 23,
     19, 29, 2, 3, 2, 2, 3, 2, 3, 7, 5, 11, 7, 11, 11, 13])
    rfl rfl rfl n hlo hhi hmax hn

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
private theorem segment_5259 (n : ℕ) (hlo : 5259 ≤ n) (hhi : n < 5387)
    (hmax : n ≤ 10001) (hn : n % 2 = 1) : Specs.HasLemoineRep n :=
  segment_sound (lo := 5259) (count := 64) (qs :=
    [11, 17, 13, 2, 3, 19, 5, 23, 7, 2, 3, 67, 2, 2, 3, 5,
     5, 7, 7, 59, 13, 2, 3, 13, 2, 3, 7, 2, 3, 7, 5, 47,
     7, 11, 2, 3, 11, 5, 13, 2, 3, 19, 5, 11, 7, 13, 2, 3,
     2, 3, 13, 5, 41, 7, 17, 11, 19, 11, 47, 13, 23, 17, 37, 2])
    rfl rfl rfl n hlo hhi hmax hn

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
private theorem segment_5387 (n : ℕ) (hlo : 5387 ≤ n) (hhi : n < 5515)
    (hmax : n ≤ 10001) (hn : n % 2 = 1) : Specs.HasLemoineRep n :=
  segment_sound (lo := 5387) (count := 64) (qs :=
    [3, 19, 2, 3, 7, 2, 3, 7, 2, 3, 7, 5, 2, 3, 11, 2,
     3, 2, 2, 3, 5, 5, 7, 7, 2, 3, 11, 2, 3, 2, 2, 3,
     5, 2, 3, 7, 5, 31, 7, 11, 13, 13, 11, 37, 2, 3, 19, 2,
     2, 3, 2, 3, 7, 5, 23, 7, 11, 11, 13, 2, 2, 3, 2, 3])
    rfl rfl rfl n hlo hhi hmax hn

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
private theorem segment_5515 (n : ℕ) (hlo : 5515 ≤ n) (hhi : n < 5643)
    (hmax : n ≤ 10001) (hn : n % 2 = 1) : Specs.HasLemoineRep n :=
  segment_sound (lo := 5515) (count := 64) (qs :=
    [7, 5, 41, 7, 2, 2, 3, 5, 2, 3, 2, 3, 19, 5, 11, 7,
     13, 11, 37, 11, 17, 13, 19, 2, 3, 17, 2, 3, 7, 2, 3, 2,
     3, 31, 5, 2, 3, 13, 5, 31, 2, 3, 13, 5, 11, 7, 13, 23,
     19, 11, 17, 13, 19, 29, 61, 17, 2, 3, 29, 5, 31, 7, 29, 61])
    rfl rfl rfl n hlo hhi hmax hn

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
private theorem segment_5643 (n : ℕ) (hlo : 5643 ≤ n) (hhi : n < 5771)
    (hmax : n ≤ 10001) (hn : n % 2 = 1) : Specs.HasLemoineRep n :=
  segment_sound (lo := 5643) (count := 64) (qs :=
    [2, 2, 3, 5, 2, 3, 2, 2, 3, 2, 2, 3, 5, 5, 7, 2,
     3, 13, 5, 11, 7, 13, 2, 3, 11, 2, 3, 2, 3, 31, 5, 2,
     3, 13, 5, 31, 2, 3, 13, 2, 3, 7, 5, 23, 7, 11, 17, 13,
     11, 2, 3, 2, 2, 3, 5, 2, 3, 7, 5, 61, 7, 11, 13, 13])
    rfl rfl rfl n hlo hhi hmax hn

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
private theorem segment_5771 (n : ℕ) (hlo : 5771 ≤ n) (hhi : n < 5899)
    (hmax : n ≤ 10001) (hn : n % 2 = 1) : Specs.HasLemoineRep n :=
  segment_sound (lo := 5771) (count := 64) (qs :=
    [11, 31, 13, 17, 19, 19, 2, 3, 2, 3, 37, 5, 2, 3, 29, 5,
     31, 2, 3, 13, 2, 3, 7, 2, 3, 7, 5, 2, 3, 11, 2, 3,
     7, 5, 13, 7, 2, 3, 2, 3, 19, 2, 2, 3, 5, 2, 3, 2,
     3, 13, 2, 2, 3, 5, 5, 7, 2, 2, 3, 5, 5, 7, 7, 23])
    rfl rfl rfl n hlo hhi hmax hn

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
private theorem segment_5899 (n : ℕ) (hlo : 5899 ≤ n) (hhi : n < 6027)
    (hmax : n ≤ 10001) (hn : n % 2 = 1) : Specs.HasLemoineRep n :=
  segment_sound (lo := 5899) (count := 64) (qs :=
    [19, 2, 3, 13, 2, 3, 7, 5, 17, 7, 11, 41, 13, 11, 2, 3,
     2, 3, 19, 5, 29, 7, 2, 3, 43, 5, 41, 7, 29, 2, 3, 11,
     5, 13, 7, 23, 37, 17, 11, 19, 13, 29, 43, 2, 3, 31, 2, 3,
     7, 5, 23, 7, 11, 41, 13, 11, 2, 3, 2, 3, 19, 5, 71, 7])
    rfl rfl rfl n hlo hhi hmax hn

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
private theorem segment_6027 (n : ℕ) (hlo : 6027 ≤ n) (hhi : n < 6155)
    (hmax : n ≤ 10001) (hn : n % 2 = 1) : Specs.HasLemoineRep n :=
  segment_sound (lo := 6027) (count := 64) (qs :=
    [23, 11, 67, 2, 3, 13, 5, 2, 3, 17, 2, 3, 2, 3, 13, 2,
     3, 7, 5, 11, 7, 11, 2, 3, 11, 2, 3, 7, 2, 3, 7, 5,
     19, 2, 2, 3, 5, 5, 7, 2, 3, 31, 5, 11, 7, 2, 3, 37,
     5, 2, 3, 19, 5, 43, 2, 2, 3, 5, 5, 7, 2, 3, 19, 5])
    rfl rfl rfl n hlo hhi hmax hn

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
private theorem segment_6155 (n : ℕ) (hlo : 6155 ≤ n) (hhi : n < 6283)
    (hmax : n ≤ 10001) (hn : n % 2 = 1) : Specs.HasLemoineRep n :=
  segment_sound (lo := 6155) (count := 64) (qs :=
    [2, 3, 13, 5, 31, 7, 2, 3, 19, 5, 31, 2, 3, 19, 5, 11,
     7, 13, 29, 31, 11, 17, 13, 2, 2, 3, 2, 3, 7, 5, 2, 3,
     11, 2, 3, 2, 3, 13, 5, 2, 3, 13, 5, 19, 7, 17, 13, 19,
     2, 3, 13, 5, 19, 2, 3, 31, 2, 3, 7, 2, 2, 3, 5, 2])
    rfl rfl rfl n hlo hhi hmax hn

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
private theorem segment_6283 (n : ℕ) (hlo : 6283 ≤ n) (hhi : n < 6411)
    (hmax : n ≤ 10001) (hn : n % 2 = 1) : Specs.HasLemoineRep n :=
  segment_sound (lo := 6283) (count := 64) (qs :=
    [3, 7, 5, 13, 2, 3, 13, 5, 11, 7, 2, 2, 3, 5, 5, 7,
     2, 3, 31, 2, 3, 7, 2, 3, 7, 2, 3, 7, 5, 2, 3, 11,
     2, 3, 7, 5, 13, 2, 3, 19, 2, 2, 3, 5, 2, 3, 7, 2,
     3, 7, 2, 3, 7, 5, 19, 2, 3, 19, 5, 2, 3, 13, 5, 43])
    rfl rfl rfl n hlo hhi hmax hn

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
private theorem segment_6411 (n : ℕ) (hlo : 6411 ≤ n) (hhi : n < 6539)
    (hmax : n ≤ 10001) (hn : n % 2 = 1) : Specs.HasLemoineRep n :=
  segment_sound (lo := 6411) (count := 64) (qs :=
    [7, 17, 13, 19, 11, 31, 13, 2, 3, 31, 2, 3, 7, 5, 43, 7,
     11, 43, 13, 11, 31, 2, 2, 3, 5, 5, 7, 7, 23, 73, 11, 2,
     3, 2, 3, 61, 5, 2, 3, 19, 5, 67, 2, 3, 13, 5, 11, 7,
     13, 29, 19, 11, 17, 13, 19, 47, 37, 2, 3, 19, 5, 2, 3, 23])
    rfl rfl rfl n hlo hhi hmax hn

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
private theorem segment_6539 (n : ℕ) (hlo : 6539 ≤ n) (hhi : n < 6667)
    (hmax : n ≤ 10001) (hn : n % 2 = 1) : Specs.HasLemoineRep n :=
  segment_sound (lo := 6539) (count := 64) (qs :=
    [5, 109, 7, 47, 13, 29, 2, 3, 2, 2, 3, 5, 5, 7, 2, 3,
     61, 2, 2, 3, 5, 2, 3, 2, 3, 13, 5, 11, 7, 13, 11, 19,
     2, 3, 13, 5, 2, 3, 17, 5, 19, 7, 2, 3, 23, 5, 31, 7,
     29, 19, 29, 2, 3, 13, 5, 43, 7, 17, 37, 2, 3, 31, 2, 2])
    rfl rfl rfl n hlo hhi hmax hn

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
private theorem segment_6667 (n : ℕ) (hlo : 6667 ≤ n) (hhi : n < 6795)
    (hmax : n ≤ 10001) (hn : n % 2 = 1) : Specs.HasLemoineRep n :=
  segment_sound (lo := 6667) (count := 64) (qs :=
    [3, 5, 5, 7, 7, 2, 3, 11, 2, 3, 7, 5, 19, 2, 2, 3,
     5, 5, 7, 2, 2, 3, 5, 2, 3, 7, 5, 31, 2, 3, 13, 5,
     11, 7, 13, 2, 3, 2, 3, 13, 5, 23, 7, 17, 11, 19, 11, 29,
     13, 2, 2, 3, 5, 5, 7, 7, 23, 31, 2, 2, 3, 5, 5, 7])
    rfl rfl rfl n hlo hhi hmax hn

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
private theorem segment_6795 (n : ℕ) (hlo : 6795 ≤ n) (hhi : n < 6923)
    (hmax : n ≤ 10001) (hn : n % 2 = 1) : Specs.HasLemoineRep n :=
  segment_sound (lo := 6795) (count := 64) (qs :=
    [2, 2, 3, 5, 5, 7, 2, 3, 37, 5, 11, 7, 13, 29, 31, 11,
     2, 3, 2, 2, 3, 2, 3, 7, 5, 2, 3, 11, 5, 13, 7, 17,
     13, 2, 3, 19, 2, 3, 7, 2, 2, 3, 5, 5, 7, 7, 2, 3,
     11, 5, 13, 7, 29, 19, 2, 3, 19, 5, 2, 3, 2, 3, 31, 2])
    rfl rfl rfl n hlo hhi hmax hn

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
private theorem segment_6923 (n : ℕ) (hlo : 6923 ≤ n) (hhi : n < 7051)
    (hmax : n ≤ 10001) (hn : n % 2 = 1) : Specs.HasLemoineRep n :=
  segment_sound (lo := 6923) (count := 64) (qs :=
    [3, 7, 5, 11, 7, 11, 47, 13, 11, 17, 13, 17, 53, 19, 2, 2,
     3, 5, 5, 7, 2, 2, 3, 5, 2, 3, 2, 3, 31, 2, 3, 7,
     2, 3, 7, 5, 2, 3, 11, 2, 3, 2, 3, 13, 5, 11, 7, 2,
     3, 19, 2, 3, 7, 5, 2, 3, 11, 5, 13, 7, 2, 3, 2, 3])
    rfl rfl rfl n hlo hhi hmax hn

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
private theorem segment_7051 (n : ℕ) (hlo : 7051 ≤ n) (hhi : n < 7179)
    (hmax : n ≤ 10001) (hn : n % 2 = 1) : Specs.HasLemoineRep n :=
  segment_sound (lo := 7051) (count := 64) (qs :=
    [19, 5, 29, 7, 23, 2, 3, 11, 5, 13, 7, 2, 3, 17, 5, 19,
     2, 3, 37, 5, 11, 7, 13, 29, 43, 11, 17, 13, 2, 3, 67, 2,
     3, 7, 5, 41, 7, 2, 3, 13, 2, 2, 3, 5, 5, 7, 7, 53,
     13, 11, 11, 13, 2, 3, 19, 5, 2, 3, 19, 5, 31, 7, 23, 13])
    rfl rfl rfl n hlo hhi hmax hn

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
private theorem segment_7179 (n : ℕ) (hlo : 7179 ≤ n) (hhi : n < 7307)
    (hmax : n ≤ 10001) (hn : n % 2 = 1) : Specs.HasLemoineRep n :=
  segment_sound (lo := 7179) (count := 64) (qs :=
    [29, 2, 3, 13, 5, 19, 2, 3, 37, 2, 3, 7, 5, 23, 7, 11,
     2, 3, 2, 2, 3, 5, 2, 3, 7, 5, 19, 2, 3, 13, 5, 2,
     3, 13, 2, 3, 2, 3, 13, 2, 3, 7, 5, 11, 7, 11, 17, 13,
     11, 17, 13, 17, 23, 19, 2, 3, 19, 5, 29, 7, 23, 2, 3, 11])
    rfl rfl rfl n hlo hhi hmax hn

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
private theorem segment_7307 (n : ℕ) (hlo : 7307 ≤ n) (hhi : n < 7435)
    (hmax : n ≤ 10001) (hn : n % 2 = 1) : Specs.HasLemoineRep n :=
  segment_sound (lo := 7307) (count := 64) (qs :=
    [5, 13, 2, 2, 3, 5, 5, 7, 7, 2, 3, 11, 5, 13, 2, 2,
     3, 5, 5, 7, 7, 53, 61, 2, 2, 3, 5, 5, 7, 7, 17, 19,
     11, 2, 3, 13, 5, 37, 7, 17, 19, 19, 11, 31, 13, 2, 3, 47,
     5, 37, 7, 29, 31, 31, 2, 3, 13, 2, 3, 7, 5, 61, 7, 11])
    rfl rfl rfl n hlo hhi hmax hn

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
private theorem segment_7435 (n : ℕ) (hlo : 7435 ≤ n) (hhi : n < 7563)
    (hmax : n ≤ 10001) (hn : n % 2 = 1) : Specs.HasLemoineRep n :=
  segment_sound (lo := 7435) (count := 64) (qs :=
    [43, 2, 3, 67, 5, 17, 7, 19, 17, 61, 2, 3, 13, 2, 2, 3,
     5, 5, 7, 7, 29, 13, 11, 2, 3, 2, 3, 19, 2, 2, 3, 5,
     5, 7, 2, 3, 13, 5, 2, 3, 13, 5, 19, 2, 3, 13, 2, 3,
     7, 2, 3, 7, 5, 2, 3, 2, 3, 13, 2, 2, 3, 5, 5, 7])
    rfl rfl rfl n hlo hhi hmax hn

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
private theorem segment_7563 (n : ℕ) (hlo : 7563 ≤ n) (hhi : n < 7691)
    (hmax : n ≤ 10001) (hn : n % 2 = 1) : Specs.HasLemoineRep n :=
  segment_sound (lo := 7563) (count := 64) (qs :=
    [2, 2, 3, 5, 5, 7, 7, 2, 3, 2, 3, 13, 2, 3, 7, 2,
     2, 3, 5, 5, 7, 7, 2, 3, 2, 3, 13, 5, 23, 7, 17, 2,
     3, 11, 5, 13, 7, 17, 31, 17, 2, 3, 2, 3, 31, 2, 3, 7,
     5, 11, 7, 11, 23, 13, 11, 2, 3, 2, 3, 19, 5, 2, 3, 23])
    rfl rfl rfl n hlo hhi hmax hn

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
private theorem segment_7691 (n : ℕ) (hlo : 7691 ≤ n) (hhi : n < 7819)
    (hmax : n ≤ 10001) (hn : n % 2 = 1) : Specs.HasLemoineRep n :=
  segment_sound (lo := 7691) (count := 64) (qs :=
    [2, 3, 2, 3, 13, 5, 2, 3, 2, 3, 19, 5, 17, 7, 19, 2,
     3, 11, 2, 3, 2, 3, 31, 5, 11, 7, 13, 2, 3, 11, 5, 13,
     7, 2, 3, 2, 2, 3, 5, 5, 7, 7, 11, 37, 11, 11, 13, 13,
     17, 31, 17, 2, 3, 2, 3, 37, 5, 23, 7, 41, 11, 43, 11, 29])
    rfl rfl rfl n hlo hhi hmax hn

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
private theorem segment_7819 (n : ℕ) (hlo : 7819 ≤ n) (hhi : n < 7947)
    (hmax : n ≤ 10001) (hn : n % 2 = 1) : Specs.HasLemoineRep n :=
  segment_sound (lo := 7819) (count := 64) (qs :=
    [13, 2, 3, 61, 2, 3, 7, 2, 3, 7, 5, 41, 7, 2, 3, 13,
     5, 47, 7, 2, 3, 19, 5, 53, 7, 23, 2, 3, 11, 2, 3, 2,
     2, 3, 2, 3, 7, 5, 11, 7, 11, 11, 13, 2, 3, 13, 2, 3,
     7, 5, 23, 7, 2, 3, 13, 5, 2, 3, 17, 2, 3, 2, 3, 13])
    rfl rfl rfl n hlo hhi hmax hn

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
private theorem segment_7947 (n : ℕ) (hlo : 7947 ≤ n) (hhi : n < 8075)
    (hmax : n ≤ 10001) (hn : n % 2 = 1) : Specs.HasLemoineRep n :=
  segment_sound (lo := 7947) (count := 64) (qs :=
    [5, 11, 7, 2, 2, 3, 5, 5, 7, 7, 2, 3, 11, 5, 13, 7,
     23, 31, 17, 11, 19, 13, 29, 37, 23, 2, 3, 19, 5, 43, 7, 23,
     31, 2, 2, 3, 5, 2, 3, 7, 5, 61, 7, 11, 13, 13, 11, 61,
     2, 3, 19, 5, 17, 7, 19, 2, 3, 11, 2, 3, 7, 5, 31, 2])
    rfl rfl rfl n hlo hhi hmax hn

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
private theorem segment_8075 (n : ℕ) (hlo : 8075 ≤ n) (hhi : n < 8203)
    (hmax : n ≤ 10001) (hn : n % 2 = 1) : Specs.HasLemoineRep n :=
  segment_sound (lo := 8075) (count := 64) (qs :=
    [3, 19, 5, 11, 7, 2, 3, 103, 2, 2, 3, 2, 3, 7, 5, 2,
     3, 11, 5, 13, 2, 3, 13, 2, 3, 7, 2, 3, 7, 5, 17, 7,
     11, 41, 13, 11, 23, 13, 2, 3, 19, 5, 29, 7, 23, 2, 3, 11,
     2, 3, 2, 3, 31, 5, 2, 3, 13, 5, 37, 7, 2, 3, 19, 5])
    rfl rfl rfl n hlo hhi hmax hn

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
private theorem segment_8203 (n : ℕ) (hlo : 8203 ≤ n) (hhi : n < 8331)
    (hmax : n ≤ 10001) (hn : n % 2 = 1) : Specs.HasLemoineRep n :=
  segment_sound (lo := 8203) (count := 64) (qs :=
    [43, 7, 23, 19, 47, 2, 3, 13, 5, 37, 2, 2, 3, 5, 5, 7,
     2, 2, 3, 2, 3, 7, 2, 3, 7, 5, 11, 7, 11, 41, 13, 11,
     2, 3, 17, 2, 3, 2, 3, 19, 5, 11, 7, 13, 2, 3, 2, 2,
     3, 2, 3, 7, 5, 11, 7, 11, 2, 3, 11, 2, 3, 7, 5, 19])
    rfl rfl rfl n hlo hhi hmax hn

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
private theorem segment_8331 (n : ℕ) (hlo : 8331 ≤ n) (hhi : n < 8459)
    (hmax : n ≤ 10001) (hn : n % 2 = 1) : Specs.HasLemoineRep n :=
  segment_sound (lo := 8331) (count := 64) (qs :=
    [7, 2, 3, 13, 5, 61, 7, 17, 37, 19, 11, 31, 13, 2, 3, 37,
     5, 37, 2, 3, 37, 2, 3, 7, 5, 2, 3, 11, 5, 13, 2, 2,
     3, 5, 5, 7, 7, 47, 19, 11, 11, 13, 13, 53, 61, 17, 2, 3,
     2, 3, 31, 2, 2, 3, 5, 5, 7, 7, 2, 3, 2, 3, 13, 5])
    rfl rfl rfl n hlo hhi hmax hn

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
private theorem segment_8459 (n : ℕ) (hlo : 8459 ≤ n) (hhi : n < 8587)
    (hmax : n ≤ 10001) (hn : n % 2 = 1) : Specs.HasLemoineRep n :=
  segment_sound (lo := 8459) (count := 64) (qs :=
    [41, 7, 17, 2, 3, 11, 2, 3, 7, 5, 103, 7, 11, 19, 13, 11,
     31, 13, 17, 37, 19, 17, 37, 2, 3, 31, 5, 23, 7, 2, 3, 37,
     5, 2, 3, 31, 2, 3, 7, 5, 13, 2, 2, 3, 2, 3, 7, 5,
     17, 7, 11, 11, 13, 11, 2, 3, 17, 5, 19, 2, 3, 19, 5, 2])
    rfl rfl rfl n hlo hhi hmax hn

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
private theorem segment_8587 (n : ℕ) (hlo : 8587 ≤ n) (hhi : n < 8715)
    (hmax : n ≤ 10001) (hn : n % 2 = 1) : Specs.HasLemoineRep n :=
  segment_sound (lo := 8587) (count := 64) (qs :=
    [3, 13, 5, 73, 7, 17, 13, 2, 2, 3, 5, 5, 7, 2, 3, 37,
     5, 11, 7, 13, 2, 3, 2, 2, 3, 5, 5, 7, 7, 2, 3, 11,
     2, 3, 7, 5, 31, 7, 11, 19, 2, 3, 31, 2, 3, 7, 5, 2,
     3, 2, 3, 13, 5, 2, 3, 2, 3, 19, 2, 3, 7, 5, 2, 3])
    rfl rfl rfl n hlo hhi hmax hn

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
private theorem segment_8715 (n : ℕ) (hlo : 8715 ≤ n) (hhi : n < 8843)
    (hmax : n ≤ 10001) (hn : n % 2 = 1) : Specs.HasLemoineRep n :=
  segment_sound (lo := 8715) (count := 64) (qs :=
    [11, 2, 3, 7, 2, 3, 7, 5, 19, 7, 2, 3, 13, 2, 3, 2,
     3, 43, 2, 3, 7, 2, 3, 7, 5, 2, 3, 11, 5, 13, 7, 23,
     13, 17, 2, 3, 2, 3, 19, 5, 17, 7, 19, 11, 31, 11, 2, 3,
     2, 3, 31, 5, 29, 7, 2, 2, 3, 5, 5, 7, 2, 3, 43, 2])
    rfl rfl rfl n hlo hhi hmax hn

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
private theorem segment_8843 (n : ℕ) (hlo : 8843 ≤ n) (hhi : n < 8971)
    (hmax : n ≤ 10001) (hn : n % 2 = 1) : Specs.HasLemoineRep n :=
  segment_sound (lo := 8843) (count := 64) (qs :=
    [2, 3, 5, 5, 7, 2, 3, 13, 5, 11, 7, 2, 2, 3, 2, 3,
     7, 5, 29, 7, 11, 11, 13, 11, 2, 3, 17, 2, 3, 7, 5, 19,
     7, 11, 31, 13, 11, 43, 13, 17, 31, 19, 2, 3, 19, 2, 3, 2,
     3, 37, 5, 2, 3, 13, 5, 43, 2, 3, 13, 5, 11, 7, 2, 3])
    rfl rfl rfl n hlo hhi hmax hn

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
private theorem segment_8971 (n : ℕ) (hlo : 8971 ≤ n) (hhi : n < 9099)
    (hmax : n ≤ 10001) (hn : n % 2 = 1) : Specs.HasLemoineRep n :=
  segment_sound (lo := 8971) (count := 64) (qs :=
    [19, 2, 2, 3, 5, 5, 7, 7, 23, 13, 11, 11, 13, 13, 29, 19,
     2, 2, 3, 5, 2, 3, 2, 2, 3, 5, 5, 7, 7, 11, 31, 2,
     3, 13, 5, 17, 7, 2, 2, 3, 5, 2, 3, 7, 5, 31, 2, 3,
     13, 5, 2, 3, 13, 5, 19, 7, 17, 13, 19, 11, 31, 13, 2, 3])
    rfl rfl rfl n hlo hhi hmax hn

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
private theorem segment_9099 (n : ℕ) (hlo : 9099 ≤ n) (hhi : n < 9227)
    (hmax : n ≤ 10001) (hn : n % 2 = 1) : Specs.HasLemoineRep n :=
  segment_sound (lo := 9099) (count := 64) (qs :=
    [29, 5, 31, 7, 2, 3, 31, 2, 3, 7, 5, 31, 7, 11, 43, 13,
     2, 3, 13, 2, 3, 2, 3, 43, 5, 11, 7, 13, 2, 3, 11, 2,
     3, 2, 3, 79, 5, 11, 7, 2, 3, 61, 5, 2, 3, 19, 2, 3,
     7, 5, 13, 7, 2, 3, 2, 3, 19, 2, 3, 7, 5, 11, 7, 2])
    rfl rfl rfl n hlo hhi hmax hn

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
private theorem segment_9227 (n : ℕ) (hlo : 9227 ≤ n) (hhi : n < 9355)
    (hmax : n ≤ 10001) (hn : n % 2 = 1) : Specs.HasLemoineRep n :=
  segment_sound (lo := 9227) (count := 64) (qs :=
    [3, 13, 2, 3, 7, 5, 29, 7, 2, 2, 3, 5, 5, 7, 7, 29,
     19, 2, 3, 13, 5, 41, 7, 17, 17, 19, 11, 2, 3, 2, 2, 3,
     5, 5, 7, 2, 3, 31, 5, 11, 7, 13, 17, 37, 2, 3, 13, 5,
     2, 3, 2, 3, 19, 5, 29, 7, 23, 2, 3, 2, 2, 3, 5, 2])
    rfl rfl rfl n hlo hhi hmax hn

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
private theorem segment_9355 (n : ℕ) (hlo : 9355 ≤ n) (hhi : n < 9483)
    (hmax : n ≤ 10001) (hn : n % 2 = 1) : Specs.HasLemoineRep n :=
  segment_sound (lo := 9355) (count := 64) (qs :=
    [3, 7, 5, 19, 7, 11, 13, 13, 11, 31, 2, 3, 19, 2, 3, 7,
     5, 23, 7, 11, 2, 3, 11, 2, 3, 7, 2, 3, 7, 5, 19, 2,
     3, 97, 2, 2, 3, 5, 5, 7, 2, 2, 3, 2, 2, 3, 5, 5,
     7, 7, 11, 13, 11, 11, 13, 2, 2, 3, 2, 3, 7, 2, 3, 7])
    rfl rfl rfl n hlo hhi hmax hn

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
private theorem segment_9483 (n : ℕ) (hlo : 9483 ≤ n) (hhi : n < 9611)
    (hmax : n ≤ 10001) (hn : n % 2 = 1) : Specs.HasLemoineRep n :=
  segment_sound (lo := 9483) (count := 64) (qs :=
    [2, 3, 7, 5, 29, 7, 2, 3, 13, 2, 3, 7, 5, 23, 7, 11,
     2, 3, 11, 5, 13, 2, 3, 19, 5, 11, 7, 2, 3, 31, 2, 3,
     7, 5, 2, 3, 2, 3, 13, 5, 71, 7, 17, 11, 19, 11, 71, 13,
     23, 17, 31, 17, 83, 19, 2, 3, 31, 5, 83, 7, 41, 2, 3, 11])
    rfl rfl rfl n hlo hhi hmax hn

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
private theorem segment_9611 (n : ℕ) (hlo : 9611 ≤ n) (hhi : n < 9739)
    (hmax : n ≤ 10001) (hn : n % 2 = 1) : Specs.HasLemoineRep n :=
  segment_sound (lo := 9611) (count := 64) (qs :=
    [5, 13, 7, 2, 3, 17, 2, 3, 2, 3, 67, 2, 2, 3, 5, 5,
     7, 7, 2, 3, 11, 2, 3, 7, 5, 19, 7, 2, 3, 13, 5, 43,
     7, 17, 73, 2, 2, 3, 5, 5, 7, 2, 3, 37, 5, 2, 3, 13,
     5, 43, 7, 17, 13, 19, 11, 67, 2, 2, 3, 5, 5, 7, 7, 2])
    rfl rfl rfl n hlo hhi hmax hn

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
private theorem segment_9739 (n : ℕ) (hlo : 9739 ≤ n) (hhi : n < 9867)
    (hmax : n ≤ 10001) (hn : n % 2 = 1) : Specs.HasLemoineRep n :=
  segment_sound (lo := 9739) (count := 64) (qs :=
    [3, 11, 2, 3, 2, 3, 31, 2, 3, 7, 5, 11, 7, 11, 17, 13,
     2, 2, 3, 5, 5, 7, 7, 2, 3, 11, 2, 3, 2, 3, 61, 5,
     11, 7, 2, 3, 31, 5, 2, 3, 19, 2, 3, 7, 5, 13, 7, 2,
     3, 2, 3, 19, 2, 3, 7, 5, 11, 7, 2, 3, 13, 2, 2, 3])
    rfl rfl rfl n hlo hhi hmax hn

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
private theorem segment_9867 (n : ℕ) (hlo : 9867 ≤ n) (hhi : n < 9995)
    (hmax : n ≤ 10001) (hn : n % 2 = 1) : Specs.HasLemoineRep n :=
  segment_sound (lo := 9867) (count := 64) (qs :=
    [5, 5, 7, 7, 2, 3, 11, 5, 13, 7, 2, 3, 2, 3, 19, 5,
     41, 7, 23, 2, 3, 11, 2, 3, 7, 5, 31, 7, 11, 19, 2, 3,
     37, 2, 2, 3, 5, 5, 7, 2, 3, 13, 5, 2, 3, 13, 5, 19,
     7, 17, 13, 19, 2, 3, 13, 2, 3, 7, 5, 31, 7, 11, 31, 13])
    rfl rfl rfl n hlo hhi hmax hn

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
private theorem segment_9995 (n : ℕ) (hlo : 9995 ≤ n) (hhi : n < 10003)
    (hmax : n ≤ 10001) (hn : n % 2 = 1) : Specs.HasLemoineRep n :=
  segment_sound (lo := 9995) (count := 4) (qs :=
    [11, 37, 13, 17])
    rfl rfl rfl n hlo hhi hmax hn

theorem lemoine_odd_shard2_ok : LemoineConjectureDag.Specs.LemoineOddShard2Spec := by
  intro n hlo hmax hn
  by_cases h_20 : n < 7563
  · by_cases h_10 : n < 6283
    · by_cases h_5 : n < 5643
      · by_cases h_2 : n < 5259
        · by_cases h_1 : n < 5131
          · exact segment_5003 n (by omega) (by omega) hmax hn
          · exact segment_5131 n (by omega) (by omega) hmax hn
        · by_cases h_3 : n < 5387
          · exact segment_5259 n (by omega) (by omega) hmax hn
          · by_cases h_4 : n < 5515
            · exact segment_5387 n (by omega) (by omega) hmax hn
            · exact segment_5515 n (by omega) (by omega) hmax hn
      · by_cases h_7 : n < 5899
        · by_cases h_6 : n < 5771
          · exact segment_5643 n (by omega) (by omega) hmax hn
          · exact segment_5771 n (by omega) (by omega) hmax hn
        · by_cases h_8 : n < 6027
          · exact segment_5899 n (by omega) (by omega) hmax hn
          · by_cases h_9 : n < 6155
            · exact segment_6027 n (by omega) (by omega) hmax hn
            · exact segment_6155 n (by omega) (by omega) hmax hn
    · by_cases h_15 : n < 6923
      · by_cases h_12 : n < 6539
        · by_cases h_11 : n < 6411
          · exact segment_6283 n (by omega) (by omega) hmax hn
          · exact segment_6411 n (by omega) (by omega) hmax hn
        · by_cases h_13 : n < 6667
          · exact segment_6539 n (by omega) (by omega) hmax hn
          · by_cases h_14 : n < 6795
            · exact segment_6667 n (by omega) (by omega) hmax hn
            · exact segment_6795 n (by omega) (by omega) hmax hn
      · by_cases h_17 : n < 7179
        · by_cases h_16 : n < 7051
          · exact segment_6923 n (by omega) (by omega) hmax hn
          · exact segment_7051 n (by omega) (by omega) hmax hn
        · by_cases h_18 : n < 7307
          · exact segment_7179 n (by omega) (by omega) hmax hn
          · by_cases h_19 : n < 7435
            · exact segment_7307 n (by omega) (by omega) hmax hn
            · exact segment_7435 n (by omega) (by omega) hmax hn
  · by_cases h_30 : n < 8843
    · by_cases h_25 : n < 8203
      · by_cases h_22 : n < 7819
        · by_cases h_21 : n < 7691
          · exact segment_7563 n (by omega) (by omega) hmax hn
          · exact segment_7691 n (by omega) (by omega) hmax hn
        · by_cases h_23 : n < 7947
          · exact segment_7819 n (by omega) (by omega) hmax hn
          · by_cases h_24 : n < 8075
            · exact segment_7947 n (by omega) (by omega) hmax hn
            · exact segment_8075 n (by omega) (by omega) hmax hn
      · by_cases h_27 : n < 8459
        · by_cases h_26 : n < 8331
          · exact segment_8203 n (by omega) (by omega) hmax hn
          · exact segment_8331 n (by omega) (by omega) hmax hn
        · by_cases h_28 : n < 8587
          · exact segment_8459 n (by omega) (by omega) hmax hn
          · by_cases h_29 : n < 8715
            · exact segment_8587 n (by omega) (by omega) hmax hn
            · exact segment_8715 n (by omega) (by omega) hmax hn
    · by_cases h_35 : n < 9483
      · by_cases h_32 : n < 9099
        · by_cases h_31 : n < 8971
          · exact segment_8843 n (by omega) (by omega) hmax hn
          · exact segment_8971 n (by omega) (by omega) hmax hn
        · by_cases h_33 : n < 9227
          · exact segment_9099 n (by omega) (by omega) hmax hn
          · by_cases h_34 : n < 9355
            · exact segment_9227 n (by omega) (by omega) hmax hn
            · exact segment_9355 n (by omega) (by omega) hmax hn
      · by_cases h_37 : n < 9739
        · by_cases h_36 : n < 9611
          · exact segment_9483 n (by omega) (by omega) hmax hn
          · exact segment_9611 n (by omega) (by omega) hmax hn
        · by_cases h_38 : n < 9867
          · exact segment_9739 n (by omega) (by omega) hmax hn
          · by_cases h_39 : n < 9995
            · exact segment_9867 n (by omega) (by omega) hmax hn
            · exact segment_9995 n (by omega) (by omega) hmax hn

end LemoineConjectureDag.LemoineOddShard2
