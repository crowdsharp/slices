import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.NormNum

open Classical

namespace SharpBounds

/-- Knaster–Tarski fixed-point lower bound on `Bool`: every monotone `f` has `≥ C` fixed points (`C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ f : Bool → Bool, (f false = true → f true = true) →
    C ≤ ((Finset.univ.filter (fun x : Bool => f x = x)).card : ℝ)

end SharpBounds

namespace SharpBounds

theorem target_bound : target_pred (1) := by
  intro f hf
  have h : ∃ b, f b = b := by
    cases h : f false with
    | false => exact ⟨false,h⟩
    | true => exact ⟨true,hf h⟩
  obtain ⟨b,hb⟩ := h
  have hcard : 1 ≤ (Finset.univ.filter (fun b : Bool => f b=b)).card :=
    Finset.card_pos.mpr ⟨b,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb⟩⟩
  exact_mod_cast hcard

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
