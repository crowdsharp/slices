import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fin.VecNotation
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

namespace SharpBounds

/-- Smallest 4-prime squarefree weak Giuga number `n ≤ C` (`C = 858 = 2·3·11·13` exact). -/
def target_pred (C : ℝ) : Prop :=
  ∃ n : ℕ, 2 ≤ n ∧ Squarefree n ∧ n.primeFactors.card = 4 ∧ (n : ℝ) ≤ C ∧
    ∀ p : ℕ, Nat.Prime p → p ∣ n → p ∣ (n / p - 1)

end SharpBounds

namespace SharpBounds

theorem target_bound : target_pred (858 : ℝ) := by
  have hfac : (858:ℕ).primeFactors = {2,3,11,13} := by
    change (2*(3*(11*13)):ℕ).primeFactors = _
    simp [Nat.primeFactors_mul (by decide : 2 ≠ 0) (by decide : 3*(11*13) ≠ 0),
      Nat.primeFactors_mul (by decide : 3 ≠ 0) (by decide : 11*13 ≠ 0),
      Nat.primeFactors_mul (by decide : 11 ≠ 0) (by decide : 13 ≠ 0),
      Nat.Prime.primeFactors Nat.prime_two, Nat.Prime.primeFactors Nat.prime_three,
      Nat.Prime.primeFactors (by norm_num : Nat.Prime 11), Nat.Prime.primeFactors (by norm_num : Nat.Prime 13)] <;> decide
  have hsq : Squarefree (858:ℕ) := by
    have hs := Nat.squarefree_prod_primeFactors 858
    rw [hfac] at hs
    norm_num [Finset.prod_insert,Finset.mem_insert,Finset.mem_singleton] at hs
    exact hs
  refine ⟨858,by decide,hsq,?_,le_rfl,?_⟩
  · rw [hfac]
    decide +kernel
  · intro p hp hpD
    have hm : p ∈ (858:ℕ).primeFactors := Nat.mem_primeFactors.mpr ⟨hp,hpD,by decide⟩
    rw [hfac] at hm
    simp only [Finset.mem_insert,Finset.mem_singleton] at hm
    rcases hm with rfl|rfl|rfl|rfl <;> decide

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
