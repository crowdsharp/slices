import LemoineConjectureDag.Specs
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime

namespace LemoineConjectureDag.LemoineOddShard1

open Specs

private def divFree (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel + 1, d =>
    if d < n ∧ n % d = 0 then false else divFree n fuel (d + 1)

private theorem divFree_sound {n fuel start d : ℕ} (ht : divFree n fuel start = true)
    (hs : start ≤ d) (hd : d < start + fuel) (hdn : d < n) : ¬ d ∣ n := by
  induction fuel generalizing start with
  | zero => omega
  | succ fuel ih =>
    by_cases hbad : start < n ∧ n % start = 0
    · simp [divFree, hbad] at ht
    · simp only [divFree, ite_eq_right hbad] at ht
      by_cases h : d = start
      · subst d
        exact fun hdiv => hbad ⟨hdn, Nat.mod_eq_zero_of_dvd hdiv⟩
      · exact ih ht (by omega) (by omega)

private def primeFlag (n : ℕ) : Bool := decide (2 ≤ n) && divFree n 49 2

private theorem primeFlag_sound {n : ℕ} (h : primeFlag n = true) (hn : n ≤ 2600) : n.Prime := by
  obtain ⟨h2, hdivfree⟩ := Bool.and_eq_true_iff.mp h
  have hn2 : 2 ≤ n := of_decide_eq_true h2
  refine Nat.prime_def_le_sqrt.mpr ⟨hn2, fun d hd2 hd => ?_⟩
  have hmax : n.sqrt < 51 := Nat.sqrt_lt.mpr (by omega)
  exact divFree_sound hdivfree hd2 (by omega) (hd.trans_lt (Nat.sqrt_lt_self (by omega)))

private def candidates : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 107, 109, 113, 131, 139, 157, 181, 191, 193, 277]

private theorem candidates_prime (p : ℕ) (hp : p ∈ candidates) : p.Prime ∧ p % 2 = 1 := by
  simp only [candidates, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private def admissible (n p : ℕ) : Bool := decide (p ≤ n) && primeFlag ((n - p) / 2)

private def checkRange (i : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => candidates.any (admissible (2 * i + 7)) && checkRange (i + 1) k

private theorem lookup {i k j : ℕ} (h : checkRange i k = true) (hi : i ≤ j) (hj : j < i + k) :
    candidates.any (admissible (2 * j + 7)) = true := by
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    obtain ⟨hs, ht⟩ := Bool.and_eq_true_iff.mp h
    by_cases he : j = i
    · subst j
      exact hs
    · exact ih ht (by omega) (by omega)

section Certificates

set_option maxRecDepth 10000
set_option maxHeartbeats 800000

private theorem chunk00 : checkRange 0 64 = true := rfl
private theorem chunk01 : checkRange 64 64 = true := rfl
private theorem chunk02 : checkRange 128 64 = true := rfl
private theorem chunk03 : checkRange 192 64 = true := rfl
private theorem chunk04 : checkRange 256 64 = true := rfl
private theorem chunk05 : checkRange 320 64 = true := rfl
private theorem chunk06 : checkRange 384 64 = true := rfl
private theorem chunk07 : checkRange 448 64 = true := rfl
private theorem chunk08 : checkRange 512 64 = true := rfl
private theorem chunk09 : checkRange 576 64 = true := rfl
private theorem chunk10 : checkRange 640 64 = true := rfl
private theorem chunk11 : checkRange 704 64 = true := rfl
private theorem chunk12 : checkRange 768 64 = true := rfl
private theorem chunk13 : checkRange 832 64 = true := rfl
private theorem chunk14 : checkRange 896 64 = true := rfl
private theorem chunk15 : checkRange 960 64 = true := rfl
private theorem chunk16 : checkRange 1024 64 = true := rfl
private theorem chunk17 : checkRange 1088 64 = true := rfl
private theorem chunk18 : checkRange 1152 64 = true := rfl
private theorem chunk19 : checkRange 1216 64 = true := rfl
private theorem chunk20 : checkRange 1280 64 = true := rfl
private theorem chunk21 : checkRange 1344 64 = true := rfl
private theorem chunk22 : checkRange 1408 64 = true := rfl
private theorem chunk23 : checkRange 1472 64 = true := rfl
private theorem chunk24 : checkRange 1536 64 = true := rfl
private theorem chunk25 : checkRange 1600 64 = true := rfl
private theorem chunk26 : checkRange 1664 64 = true := rfl
private theorem chunk27 : checkRange 1728 64 = true := rfl
private theorem chunk28 : checkRange 1792 64 = true := rfl
private theorem chunk29 : checkRange 1856 64 = true := rfl
private theorem chunk30 : checkRange 1920 64 = true := rfl
private theorem chunk31 : checkRange 1984 64 = true := rfl
private theorem chunk32 : checkRange 2048 64 = true := rfl
private theorem chunk33 : checkRange 2112 64 = true := rfl
private theorem chunk34 : checkRange 2176 64 = true := rfl
private theorem chunk35 : checkRange 2240 64 = true := rfl
private theorem chunk36 : checkRange 2304 64 = true := rfl
private theorem chunk37 : checkRange 2368 64 = true := rfl
private theorem chunk38 : checkRange 2432 64 = true := rfl
private theorem chunk39 : checkRange 2496 64 = true := rfl

end Certificates

private theorem verified_chunk (i : ℕ) (hi : i ≤ 39) : checkRange (64 * i) 64 = true := by
  interval_cases i
  · exact chunk00
  · exact chunk01
  · exact chunk02
  · exact chunk03
  · exact chunk04
  · exact chunk05
  · exact chunk06
  · exact chunk07
  · exact chunk08
  · exact chunk09
  · exact chunk10
  · exact chunk11
  · exact chunk12
  · exact chunk13
  · exact chunk14
  · exact chunk15
  · exact chunk16
  · exact chunk17
  · exact chunk18
  · exact chunk19
  · exact chunk20
  · exact chunk21
  · exact chunk22
  · exact chunk23
  · exact chunk24
  · exact chunk25
  · exact chunk26
  · exact chunk27
  · exact chunk28
  · exact chunk29
  · exact chunk30
  · exact chunk31
  · exact chunk32
  · exact chunk33
  · exact chunk34
  · exact chunk35
  · exact chunk36
  · exact chunk37
  · exact chunk38
  · exact chunk39

theorem lemoine_odd_shard1_ok : LemoineOddShard1Spec := by
  intro n hn h5001 hodd
  let j := (n - 7) / 2
  have hnj : 2 * j + 7 = n := by dsimp [j]; omega
  have hbound : j / 64 ≤ 39 := by dsimp [j]; omega
  have hv := lookup (verified_chunk (j / 64) hbound) (j := j) (by omega) (by omega)
  rw [hnj, List.any_eq_true] at hv
  obtain ⟨p, hp, hb⟩ := hv
  obtain ⟨hpn, hf⟩ := Bool.and_eq_true_iff.mp hb
  obtain ⟨hpp, hpodd⟩ := candidates_prime p hp
  have hpn' : p ≤ n := of_decide_eq_true hpn
  exact ⟨p, (n - p) / 2, hpp, primeFlag_sound hf (by omega), by omega⟩

#print axioms lemoine_odd_shard1_ok

end LemoineConjectureDag.LemoineOddShard1
