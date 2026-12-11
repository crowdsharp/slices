import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Exact prime count `π(1000) ≥ C` (exact `168`). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let N : ℕ := 1000
  C ≤ (((Finset.Icc 1 N).filter Nat.Prime).card : ℝ)

end SharpBounds

namespace SharpBounds

private def primeGroup0 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89]

private theorem group0Prime (p : ℕ) (hp : p ∈ primeGroup0) :
    p ∈ (Finset.Icc 1 1000).filter Nat.Prime := by
  simp only [primeGroup0,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact Finset.mem_filter.mpr ⟨by norm_num [Finset.mem_Icc],by norm_num⟩


private def primeGroup1 : List ℕ := [97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223]

private theorem group1Prime (p : ℕ) (hp : p ∈ primeGroup1) :
    p ∈ (Finset.Icc 1 1000).filter Nat.Prime := by
  simp only [primeGroup1,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact Finset.mem_filter.mpr ⟨by norm_num [Finset.mem_Icc],by norm_num⟩


private def primeGroup2 : List ℕ := [227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359]

private theorem group2Prime (p : ℕ) (hp : p ∈ primeGroup2) :
    p ∈ (Finset.Icc 1 1000).filter Nat.Prime := by
  simp only [primeGroup2,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact Finset.mem_filter.mpr ⟨by norm_num [Finset.mem_Icc],by norm_num⟩


private def primeGroup3 : List ℕ := [367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503]

private theorem group3Prime (p : ℕ) (hp : p ∈ primeGroup3) :
    p ∈ (Finset.Icc 1 1000).filter Nat.Prime := by
  simp only [primeGroup3,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact Finset.mem_filter.mpr ⟨by norm_num [Finset.mem_Icc],by norm_num⟩


private def primeGroup4 : List ℕ := [509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659]

private theorem group4Prime (p : ℕ) (hp : p ∈ primeGroup4) :
    p ∈ (Finset.Icc 1 1000).filter Nat.Prime := by
  simp only [primeGroup4,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact Finset.mem_filter.mpr ⟨by norm_num [Finset.mem_Icc],by norm_num⟩


private def primeGroup5 : List ℕ := [661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827]

private theorem group5Prime (p : ℕ) (hp : p ∈ primeGroup5) :
    p ∈ (Finset.Icc 1 1000).filter Nat.Prime := by
  simp only [primeGroup5,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact Finset.mem_filter.mpr ⟨by norm_num [Finset.mem_Icc],by norm_num⟩


private def primeGroup6 : List ℕ := [829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997]

private theorem group6Prime (p : ℕ) (hp : p ∈ primeGroup6) :
    p ∈ (Finset.Icc 1 1000).filter Nat.Prime := by
  simp only [primeGroup6,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact Finset.mem_filter.mpr ⟨by norm_num [Finset.mem_Icc],by norm_num⟩


private def witnesses : List ℕ := [primeGroup0, primeGroup1, primeGroup2, primeGroup3, primeGroup4, primeGroup5, primeGroup6].flatten

private theorem witnesses_prime (p : ℕ) (hp : p ∈ witnesses) :
    p ∈ (Finset.Icc 1 1000).filter Nat.Prime := by
  simp only [witnesses,List.flatten_cons,List.flatten_nil,List.mem_append,List.not_mem_nil,
    or_false] at hp
  rcases hp with hp | hp | hp | hp | hp | hp | hp
  · exact group0Prime p hp
  · exact group1Prime p hp
  · exact group2Prime p hp
  · exact group3Prime p hp
  · exact group4Prime p hp
  · exact group5Prime p hp
  · exact group6Prime p hp

set_option maxRecDepth 4000 in
theorem target_bound : target_pred (168) := by
  have hn : witnesses.Nodup := by decide
  have hcard : witnesses.toFinset.card = 168 := List.toFinset_card_of_nodup hn
  have hs : witnesses.toFinset ⊆ (Finset.Icc 1 1000).filter Nat.Prime :=
    fun p hp => witnesses_prime p (List.mem_toFinset.mp hp)
  have h := Finset.card_le_card hs
  rw [hcard] at h
  change (168:ℝ) ≤ (((Finset.Icc 1 1000).filter Nat.Prime).card:ℝ)
  exact_mod_cast h

end SharpBounds

#print axioms SharpBounds.target_bound
