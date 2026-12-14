import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Exact character-sum bound `|∑_{n ∈ (M, M+N]} χ₋₃(n)| ≤ C` (`C = 1` exact). -/
def chi3Val (n : ℕ) : ℤ := if n % 3 = 1 then 1 else if n % 3 = 2 then -1 else 0

def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ M N : ℕ, (|(∑ n ∈ Finset.Ioc M (M + N), chi3Val n)| : ℝ) ≤ C

private def partialCharacter (n : ℕ) : ℤ := if n % 3 = 1 then 1 else 0

private theorem character_step (n : ℕ) :
    chi3Val (n + 1) = partialCharacter (n + 1) - partialCharacter n := by
  have hr : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hr with h | h | h <;> norm_num [chi3Val, partialCharacter, Nat.add_mod, h]

private theorem sum_character (M N : ℕ) :
    (∑ n ∈ Finset.Ioc M (M + N), chi3Val n) = partialCharacter (M + N) - partialCharacter M := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.add_succ, Finset.sum_Ioc_succ_top (Nat.le_add_right M N), ih, character_step]
    change partialCharacter (M + N) - partialCharacter M +
      (partialCharacter (M + N + 1) - partialCharacter (M + N)) =
      partialCharacter (M + N + 1) - partialCharacter M
    omega

theorem target_bound : target_pred 1 := by
  refine ⟨by norm_num, ?_⟩
  intro M N
  have h : |(∑ n ∈ Finset.Ioc M (M + N), chi3Val n)| ≤ (1 : ℤ) := by
    rw [sum_character]
    unfold partialCharacter
    split_ifs <;> decide
  rw [← Int.cast_sum, ← Int.cast_abs]
  exact_mod_cast h

#print axioms target_bound

end SharpBounds
