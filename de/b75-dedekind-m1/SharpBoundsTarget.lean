import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- First Dedekind number `M(1) = 3`: count of monotone functions `Bool → Bool`. -/
def target_pred (C : ℝ) : Prop :=
  ∀ S : Finset (Bool → Bool),
    (∀ f, f ∈ S ↔ (f false = true → f true = true)) → C ≤ (S.card : ℝ)

end SharpBounds

namespace SharpBounds

private def candidates : Finset (Bool → Bool) := {fun _ => false, id, fun _ => true}

theorem target_bound : target_pred (3 : ℝ) := by
  intro S hS
  have hc : candidates.card = 3 := by decide +kernel
  have hsub : candidates ⊆ S := by
    intro f hf
    apply (hS f).mpr
    simp only [candidates, Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl|rfl|rfl <;> decide
  have h := Finset.card_le_card hsub
  rw [hc] at h
  exact_mod_cast h

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
