import FortunePrimorialDag.Specs
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime

open scoped Classical

namespace FortunePrimorialDag.FortunatePrimesPrefixShard13

private theorem primorial2 : Specs.primorialUpTo 2 = 2 := by
  unfold Specs.primorialUpTo
  have H : (Finset.Icc 1 2).filter Nat.Prime = ({2} : Finset ℕ) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
    by_cases hl : 1 ≤ n
    · by_cases hu : n ≤ 2
      · interval_cases n <;> norm_num
      · omega
    · omega
  rw [H]
  decide

private theorem offset2 (m : ℕ) (hm : 1 < m) (hp : Nat.Prime (Specs.primorialUpTo 2 + m))
    (hmin : ∀ k : ℕ, 1 < k → k < m → ¬ Nat.Prime (Specs.primorialUpTo 2 + k)) :
    Nat.Prime m := by
  have hu : m ≤ 3 := by
    by_contra h
    apply hmin 3 (by decide) (by omega)
    rw [primorial2]
    norm_num
  rw [primorial2] at hp
  interval_cases m <;> norm_num at hp
  norm_num

private theorem primorial3 : Specs.primorialUpTo 3 = 6 := by
  unfold Specs.primorialUpTo
  have H : (Finset.Icc 1 3).filter Nat.Prime = ({2,3} : Finset ℕ) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
    by_cases hl : 1 ≤ n
    · by_cases hu : n ≤ 3
      · interval_cases n <;> norm_num
      · omega
    · omega
  rw [H]
  decide

private theorem offset3 (m : ℕ) (hm : 1 < m) (hp : Nat.Prime (Specs.primorialUpTo 3 + m))
    (hmin : ∀ k : ℕ, 1 < k → k < m → ¬ Nat.Prime (Specs.primorialUpTo 3 + k)) :
    Nat.Prime m := by
  have hu : m ≤ 5 := by
    by_contra h
    apply hmin 5 (by decide) (by omega)
    rw [primorial3]
    norm_num
  rw [primorial3] at hp
  interval_cases m <;> norm_num at hp
  norm_num

private theorem primorial5 : Specs.primorialUpTo 5 = 30 := by
  unfold Specs.primorialUpTo
  have H : (Finset.Icc 1 5).filter Nat.Prime = ({2,3,5} : Finset ℕ) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
    by_cases hl : 1 ≤ n
    · by_cases hu : n ≤ 5
      · interval_cases n <;> norm_num
      · omega
    · omega
  rw [H]
  decide

private theorem offset5 (m : ℕ) (hm : 1 < m) (hp : Nat.Prime (Specs.primorialUpTo 5 + m))
    (hmin : ∀ k : ℕ, 1 < k → k < m → ¬ Nat.Prime (Specs.primorialUpTo 5 + k)) :
    Nat.Prime m := by
  have hu : m ≤ 7 := by
    by_contra h
    apply hmin 7 (by decide) (by omega)
    rw [primorial5]
    norm_num
  rw [primorial5] at hp
  interval_cases m <;> norm_num at hp
  norm_num

private theorem primorial7 : Specs.primorialUpTo 7 = 210 := by
  unfold Specs.primorialUpTo
  have H : (Finset.Icc 1 7).filter Nat.Prime = ({2,3,5,7} : Finset ℕ) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
    by_cases hl : 1 ≤ n
    · by_cases hu : n ≤ 7
      · interval_cases n <;> norm_num
      · omega
    · omega
  rw [H]
  decide

private theorem offset7 (m : ℕ) (hm : 1 < m) (hp : Nat.Prime (Specs.primorialUpTo 7 + m))
    (hmin : ∀ k : ℕ, 1 < k → k < m → ¬ Nat.Prime (Specs.primorialUpTo 7 + k)) :
    Nat.Prime m := by
  have hu : m ≤ 13 := by
    by_contra h
    apply hmin 13 (by decide) (by omega)
    rw [primorial7]
    norm_num
  rw [primorial7] at hp
  interval_cases m <;> norm_num at hp
  norm_num

private theorem primorial11 : Specs.primorialUpTo 11 = 2310 := by
  unfold Specs.primorialUpTo
  have H : (Finset.Icc 1 11).filter Nat.Prime = ({2,3,5,7,11} : Finset ℕ) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
    by_cases hl : 1 ≤ n
    · by_cases hu : n ≤ 11
      · interval_cases n <;> norm_num
      · omega
    · omega
  rw [H]
  decide

private theorem offset11 (m : ℕ) (hm : 1 < m) (hp : Nat.Prime (Specs.primorialUpTo 11 + m))
    (hmin : ∀ k : ℕ, 1 < k → k < m → ¬ Nat.Prime (Specs.primorialUpTo 11 + k)) :
    Nat.Prime m := by
  have hu : m ≤ 23 := by
    by_contra h
    apply hmin 23 (by decide) (by omega)
    rw [primorial11]
    norm_num
  rw [primorial11] at hp
  interval_cases m <;> norm_num at hp
  norm_num

private theorem primorial13 : Specs.primorialUpTo 13 = 30030 := by
  unfold Specs.primorialUpTo
  have H : (Finset.Icc 1 13).filter Nat.Prime = ({2,3,5,7,11,13} : Finset ℕ) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
    by_cases hl : 1 ≤ n
    · by_cases hu : n ≤ 13
      · interval_cases n <;> norm_num
      · omega
    · omega
  rw [H]
  decide

private theorem offset13 (m : ℕ) (hm : 1 < m) (hp : Nat.Prime (Specs.primorialUpTo 13 + m))
    (hmin : ∀ k : ℕ, 1 < k → k < m → ¬ Nat.Prime (Specs.primorialUpTo 13 + k)) :
    Nat.Prime m := by
  have hu : m ≤ 17 := by
    by_contra h
    apply hmin 17 (by decide) (by omega)
    rw [primorial13]
    norm_num
  rw [primorial13] at hp
  interval_cases m <;> norm_num at hp
  norm_num


theorem fortunate_prefix_13_ok : FortunePrimorialDag.Specs.FortunatePrimesPrefixShard13Spec := by
  intro p m hp h13 hm hprime hmin
  have h2 := hp.two_le
  interval_cases p
  · exact offset2 m hm hprime hmin
  · exact offset3 m hm hprime hmin
  · norm_num at hp
  · exact offset5 m hm hprime hmin
  · norm_num at hp
  · exact offset7 m hm hprime hmin
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact offset11 m hm hprime hmin
  · norm_num at hp
  · exact offset13 m hm hprime hmin

end FortunePrimorialDag.FortunatePrimesPrefixShard13
