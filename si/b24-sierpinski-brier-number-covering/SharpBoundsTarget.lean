import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace SharpBounds

/-- Airtight Mathlib-bound spec: existence of a Brier number — an odd positive integer `k`
    such that BOTH `k * 2^n + 1` and `k * 2^n - 1` are composite for every `n ≥ 1` (`C = 1`). -/
def B24SierpinskiBrierNumberCoveringBound (C : ℝ) : Prop :=
  C = 1 ∧ ∃ k : ℕ, Odd k ∧ 0 < k ∧
    ∀ n : ℕ, 1 ≤ n → ¬ (k * 2 ^ n + 1).Prime ∧ ¬ (k * 2 ^ n - 1).Prime

end SharpBounds

namespace SharpBounds
private theorem periodReduce (n t p : ℕ) (h : 2^t ≡ 1 [MOD p]) :
    2^n ≡ 2^(n%t) [MOD p] := by
  calc
    2^n = 2^(n%t) * (2^t)^(n/t) := by rw [← pow_mul,← pow_add,Nat.mod_add_div]
    _ ≡ 2^(n%t) * 1^(n/t) [MOD p] := (h.pow (n/t)).mul_left _
    _ = _ := by simp
private def primesPlus : Finset ℕ := {3,5,13,17,97,241,673}
private def pickPlus (i : ℕ) : ℕ := (#[17, 3, 5, 3, 13, 3, 5, 3, 17, 3, 5, 3, 673, 3, 5, 3, 13, 3, 5, 3, 241, 3, 5, 3, 17, 3, 5, 3, 13, 3, 5, 3, 17, 3, 5, 3, 97, 3, 5, 3, 13, 3, 5, 3, 241, 3, 5, 3] : Array ℕ)[i]?.getD 0
set_option maxRecDepth 4096 in
private theorem residuesPlus : ∀ i : Fin 48, let p := pickPlus i;
    p ∈ primesPlus ∧ (2^48 ≡ 1 [MOD p]) ∧ (3316923598096294713661*2^i.val + 1 ≡ 0 [MOD p]) := by
  intro i
  fin_cases i <;> decide
private theorem coveringPlus (n : ℕ) : ∃ p ∈ primesPlus, p ∣ (3316923598096294713661*2^n+1) := by
  let i : Fin 48 := ⟨n%48,Nat.mod_lt _ (by decide)⟩
  obtain ⟨mem,per,val⟩ := residuesPlus i
  have e := (periodReduce n 48 _ per).mul_left 3316923598096294713661
  refine ⟨pickPlus i,mem,?_⟩
  exact Nat.modEq_zero_iff_dvd.mp ((e.add_right 1).trans val)
private theorem compositePlus (n : ℕ) : ¬ Nat.Prime (3316923598096294713661*2^n+1) := by
  obtain ⟨p,hm,hd⟩ := coveringPlus n
  have limits : ∀ p ∈ primesPlus, 2 ≤ p ∧ p ≤ 673 := by
    intro p h
    simp only [primesPlus,Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  obtain ⟨hl,hu⟩ := limits p hm
  have powpos : 0 < (2:ℕ)^n := pow_pos (by decide) _
  intro hp
  rcases hp.eq_one_or_self_of_dvd _ hd with he | he <;> omega
private def primesMinus : Finset ℕ := {3,7,11,19,31,37,41,73,109,151,331,1321}
private def pickMinus (i : ℕ) : ℕ := (#[3, 31, 3, 7, 3, 109, 3, 41, 3, 7, 3, 19, 3, 151, 3, 7, 3, 73, 3, 11, 3, 7, 3, 37, 3, 331, 3, 7, 3, 11, 3, 31, 3, 7, 3, 73, 3, 1321, 3, 7, 3, 31, 3, 151, 3, 7, 3, 19, 3, 11, 3, 7, 3, 73, 3, 331, 3, 7, 3, 11, 3, 31, 3, 7, 3, 19, 3, 41, 3, 7, 3, 31, 3, 151, 3, 7, 3, 109, 3, 11, 3, 7, 3, 19, 3, 331, 3, 7, 3, 11, 3, 31, 3, 7, 3, 37, 3, 1321, 3, 7, 3, 19, 3, 151, 3, 7, 3, 41, 3, 11, 3, 7, 3, 109, 3, 331, 3, 7, 3, 11, 3, 31, 3, 7, 3, 73, 3, 41, 3, 7, 3, 31, 3, 151, 3, 7, 3, 19, 3, 11, 3, 7, 3, 73, 3, 331, 3, 7, 3, 11, 3, 31, 3, 7, 3, 19, 3, 1321, 3, 7, 3, 31, 3, 151, 3, 7, 3, 37, 3, 11, 3, 7, 3, 19, 3, 331, 3, 7, 3, 11] : Array ℕ)[i]?.getD 0
set_option maxRecDepth 4096 in
private theorem residuesMinus : ∀ i : Fin 180, let p := pickMinus i;
    p ∈ primesMinus ∧ (2^180 ≡ 1 [MOD p]) ∧ (3316923598096294713661*2^i.val ≡ 1 [MOD p]) := by
  intro i
  fin_cases i <;> decide
private theorem coveringMinus (n : ℕ) : ∃ p ∈ primesMinus, p ∣ (3316923598096294713661*2^n-1) := by
  let i : Fin 180 := ⟨n%180,Nat.mod_lt _ (by decide)⟩
  obtain ⟨mem,per,val⟩ := residuesMinus i
  have e := (periodReduce n 180 _ per).mul_left 3316923598096294713661
  refine ⟨pickMinus i,mem,?_⟩
  exact (e.trans val).symm.dvd'
private theorem compositeMinus (n : ℕ) : ¬ Nat.Prime (3316923598096294713661*2^n-1) := by
  obtain ⟨p,hm,hd⟩ := coveringMinus n
  have limits : ∀ p ∈ primesMinus, 2 ≤ p ∧ p ≤ 1321 := by
    intro p h
    simp only [primesMinus,Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  obtain ⟨hl,hu⟩ := limits p hm
  have powpos : 0 < (2:ℕ)^n := pow_pos (by decide) _
  intro hp
  rcases hp.eq_one_or_self_of_dvd _ hd with he | he <;> omega
theorem target_bound : B24SierpinskiBrierNumberCoveringBound (1) := by
  exact ⟨rfl,3316923598096294713661,by decide,by decide,fun n _ => ⟨compositePlus n,compositeMinus n⟩⟩
end SharpBounds

#print axioms SharpBounds.target_bound
