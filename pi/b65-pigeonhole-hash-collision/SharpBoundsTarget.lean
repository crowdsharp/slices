import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.NormNum

open Classical

namespace SharpBounds

/-- Pigeonhole hash collision theorem: every `h : Fin (N + 1) → Fin N` has `≥ C` distinct colliding pairs `(x, y)` (`C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ (N : ℕ) (h : Fin (N + 1) → Fin N), 1 ≤ N →
    C ≤ (((Finset.univ.product Finset.univ).filter (fun p : Fin (N + 1) × Fin (N + 1) => p.1 < p.2 ∧ h p.1 = h p.2)).card : ℝ)

end SharpBounds

namespace SharpBounds

theorem target_bound : target_pred (1 : ℝ) := by
  intro N h _
  have hnot : ¬ Function.Injective h :=
    Fintype.not_injective_of_card_lt h (by simp)
  obtain ⟨a,b,hab,hn⟩ := Function.not_injective_iff.mp hnot
  have hw : ∃ x y, x < y ∧ h x = h y := by
    rcases lt_or_gt_of_ne hn with hlt | hlt
    · exact ⟨a,b,hlt,hab⟩
    · exact ⟨b,a,hlt,hab.symm⟩
  obtain ⟨x,y,hxy,he⟩ := hw
  have hn1 : (0 : ℕ) < ((Finset.univ.product Finset.univ).filter
      (fun p : Fin (N+1) × Fin (N+1) => p.1 < p.2 ∧ h p.1 = h p.2)).card :=
    Finset.card_pos.mpr ⟨(x,y),Finset.mem_filter.mpr ⟨by simp,hxy,he⟩⟩
  exact_mod_cast hn1

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
