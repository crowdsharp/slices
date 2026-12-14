import Hadamard4kMatricesDag.Specs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

open scoped Classical

namespace Hadamard4kMatricesDag.SmallOrdersUpToTwelveWitness


/- Walsh and Paley matrices adapted from CrowdSharp Gold module #9301. -/
private def IsHadamard {n : ℕ} (H : Fin n → Fin n → ℤ) : Prop :=
  (∀ i j, H i j = 1 ∨ H i j = -1) ∧
  ∀ i j, (∑ k : Fin n, H i k * H j k) = if i = j then (n : ℤ) else 0
private def walsh (n : ℕ) : Fin n → Fin n → ℤ := fun i j =>
  if ((i.val % 2) * (j.val % 2) + ((i.val/2) % 2) * ((j.val/2) % 2) +
      ((i.val/4) % 2) * ((j.val/4) % 2)) % 2 = 0 then 1 else -1

private theorem walsh4_ok : IsHadamard (walsh 4) := by
  constructor
  · intro i j
    rw [walsh]
    split <;> simp
  · intro i j
    fin_cases i <;> fin_cases j <;> decide

private theorem walsh8_ok : IsHadamard (walsh 8) := by
  constructor
  · intro i j
    rw [walsh]
    split <;> simp
  · intro i j
    fin_cases i <;> fin_cases j <;> decide

private def paley : Fin 12 → Fin 12 → ℤ := fun i j =>
  if i = 0 ∨ j = 0 then 1
  else if i = j then -1
  else if (j.val + 11 - i.val) % 11 ∈ ({1,3,4,5,9} : Finset ℕ) then 1 else -1

private lemma paley_dot_0 (j : Fin 12) :
    (∑ k : Fin 12, paley 0 k * paley j k) = if (0 : Fin 12) = j then (12 : ℤ) else 0 := by
  fin_cases j <;> decide

private lemma paley_dot_1 (j : Fin 12) :
    (∑ k : Fin 12, paley 1 k * paley j k) = if (1 : Fin 12) = j then (12 : ℤ) else 0 := by
  fin_cases j <;> decide

private lemma paley_dot_2 (j : Fin 12) :
    (∑ k : Fin 12, paley 2 k * paley j k) = if (2 : Fin 12) = j then (12 : ℤ) else 0 := by
  fin_cases j <;> decide

private lemma paley_dot_3 (j : Fin 12) :
    (∑ k : Fin 12, paley 3 k * paley j k) = if (3 : Fin 12) = j then (12 : ℤ) else 0 := by
  fin_cases j <;> decide

private lemma paley_dot_4 (j : Fin 12) :
    (∑ k : Fin 12, paley 4 k * paley j k) = if (4 : Fin 12) = j then (12 : ℤ) else 0 := by
  fin_cases j <;> decide

private lemma paley_dot_5 (j : Fin 12) :
    (∑ k : Fin 12, paley 5 k * paley j k) = if (5 : Fin 12) = j then (12 : ℤ) else 0 := by
  fin_cases j <;> decide

private lemma paley_dot_6 (j : Fin 12) :
    (∑ k : Fin 12, paley 6 k * paley j k) = if (6 : Fin 12) = j then (12 : ℤ) else 0 := by
  fin_cases j <;> decide

private lemma paley_dot_7 (j : Fin 12) :
    (∑ k : Fin 12, paley 7 k * paley j k) = if (7 : Fin 12) = j then (12 : ℤ) else 0 := by
  fin_cases j <;> decide

private lemma paley_dot_8 (j : Fin 12) :
    (∑ k : Fin 12, paley 8 k * paley j k) = if (8 : Fin 12) = j then (12 : ℤ) else 0 := by
  fin_cases j <;> decide

private lemma paley_dot_9 (j : Fin 12) :
    (∑ k : Fin 12, paley 9 k * paley j k) = if (9 : Fin 12) = j then (12 : ℤ) else 0 := by
  fin_cases j <;> decide

private lemma paley_dot_10 (j : Fin 12) :
    (∑ k : Fin 12, paley 10 k * paley j k) = if (10 : Fin 12) = j then (12 : ℤ) else 0 := by
  fin_cases j <;> decide

private lemma paley_dot_11 (j : Fin 12) :
    (∑ k : Fin 12, paley 11 k * paley j k) = if (11 : Fin 12) = j then (12 : ℤ) else 0 := by
  fin_cases j <;> decide

private theorem paley_ok : IsHadamard paley := by
  constructor
  · intro i j
    rw [paley]
    split
    · exact Or.inl rfl
    · split
      · exact Or.inr rfl
      · split <;> simp
  · intro i j
    fin_cases i
    · exact paley_dot_0 j
    · exact paley_dot_1 j
    · exact paley_dot_2 j
    · exact paley_dot_3 j
    · exact paley_dot_4 j
    · exact paley_dot_5 j
    · exact paley_dot_6 j
    · exact paley_dot_7 j
    · exact paley_dot_8 j
    · exact paley_dot_9 j
    · exact paley_dot_10 j
    · exact paley_dot_11 j

theorem small_orders_twelve_hadamard_ok : Specs.SmallOrdersUpToTwelveWitnessSpec := by

  intro k hk hkl
  interval_cases k
  · exact ⟨walsh 4, walsh4_ok⟩
  · exact ⟨walsh 8, walsh8_ok⟩
  · exact ⟨paley, paley_ok⟩


end Hadamard4kMatricesDag.SmallOrdersUpToTwelveWitness
