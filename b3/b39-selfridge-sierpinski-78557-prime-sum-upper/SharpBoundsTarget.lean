import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace SharpBounds

/-- Minimum Prime-Set Sum ∑_{p∈P} p ≤ C Covering Selfridge's Sierpiński Number k = 78557 (mod 36) (`exists P subseteq Primes, (forall p in P, p | (2^36 - 1)) and (forall n in [1, 36], exists p in P, p | (78557 * 2^n + 1)) and sum_{p in P} p <= C  (157)`). -/
def target_pred (C : ℝ) : Prop :=
  ∃ P : Finset ℕ, (∀ p ∈ P, Nat.Prime p ∧ p ∣ (2 ^ 36 - 1)) ∧ (∀ n ∈ Finset.Icc 1 36, ∃ p ∈ P, p ∣ (78557 * 2 ^ n + 1)) ∧ ((P.sum id : ℕ) : ℝ) ≤ C

end SharpBounds

namespace SharpBounds
private theorem periodReduce (n t p : ℕ) (h : 2^t ≡ 1 [MOD p]) :
    2^n ≡ 2^(n%t) [MOD p] := by
  calc
    2^n = 2^(n%t) * (2^t)^(n/t) := by rw [← pow_mul,← pow_add,Nat.mod_add_div]
    _ ≡ 2^(n%t) * 1^(n/t) [MOD p] := (h.pow (n/t)).mul_left _
    _ = _ := by simp
private def primesS : Finset ℕ := {3,5,7,13,19,37,73}
private def pickS (i : ℕ) : ℕ := (#[3, 5, 3, 73, 3, 5, 3, 7, 3, 5, 3, 13, 3, 5, 3, 19, 3, 5, 3, 7, 3, 5, 3, 13, 3, 5, 3, 37, 3, 5, 3, 7, 3, 5, 3, 13] : Array ℕ)[i]?.getD 0
set_option maxRecDepth 4096 in
private theorem residuesS : ∀ i : Fin 36, let p := pickS i;
    p ∈ primesS ∧ (2^36 ≡ 1 [MOD p]) ∧ (78557*2^i.val + 1 ≡ 0 [MOD p]) := by
  intro i
  fin_cases i <;> decide
private theorem coveringS (n : ℕ) : ∃ p ∈ primesS, p ∣ (78557*2^n+1) := by
  let i : Fin 36 := ⟨n%36,Nat.mod_lt _ (by decide)⟩
  obtain ⟨mem,per,val⟩ := residuesS i
  have e := (periodReduce n 36 _ per).mul_left 78557
  refine ⟨pickS i,mem,?_⟩
  exact Nat.modEq_zero_iff_dvd.mp ((e.add_right 1).trans val)
theorem target_bound : target_pred (157) := by
  refine ⟨primesS,?_,fun n _ => coveringS n,?_⟩
  · intro p hp
    simp only [primesS,Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by norm_num,by decide⟩
  · exact_mod_cast (show primesS.sum id ≤ 157 by decide)
end SharpBounds

#print axioms SharpBounds.target_bound
