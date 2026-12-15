import DerangementDag.Specs
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
namespace DerangementDag.DerangementFirstOrderWitness
open DerangementDag.Specs
theorem derangement_first_order_ok : DerangementFirstOrderWitnessSpec := by
  intro n hn
  cases n with
  | zero => omega
  | succ n =>
    induction n with
    | zero => norm_num [derangZ]
    | succ n ih =>
      have recurrence := ih (Nat.succ_pos n)
      simp only [Nat.succ_sub_one, Nat.cast_succ] at recurrence ⊢
      rw [show derangZ (n + 1 + 1) = ((n + 1 : ℕ) : ℤ) *
        (derangZ (n + 1) + derangZ n) from rfl, pow_succ]
      simp only [Nat.cast_add, Nat.cast_one]
      linear_combination -recurrence
#print axioms derangement_first_order_ok
end DerangementDag.DerangementFirstOrderWitness
