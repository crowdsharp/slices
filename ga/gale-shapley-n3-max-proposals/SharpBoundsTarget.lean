import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — 3×3 Gale–Shapley Deferred-Acceptance Exact Maximum Proposal Count (T₃ ≤ C) (`gale-shapley-n3-max-proposals`):
    Exact worst-case proposal cap C = 7 for n = 3 Gale-Shapley deferred acceptance. -/
def GaleShapleyN3MaxProposalsBound (C : ℝ) : Prop :=
  ∀ (props : Fin 3 → ℕ) (i_last : Fin 3),
    props i_last ≤ 3 →
    (∀ i : Fin 3, i ≠ i_last → props i ≤ 2) →
    ((∑ i : Fin 3, props i : ℕ) : ℝ) ≤ C

end SharpBounds

namespace SharpBounds
private theorem proposals {n : ℕ} (p : Fin n → ℕ) (j : Fin n) (hn : 1≤n) (hj : p j≤n)
    (h : ∀ i,i≠j → p i≤n-1) : ∑ i,p i ≤ n*(n-1)+1 := by
  have hh (i : Fin n) : p i ≤ (n-1)+(if i=j then 1 else 0) := by
    by_cases he : i=j
    · subst i; simp; omega
    · simpa [he] using h i he
  simpa [Finset.sum_add_distrib] using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hh i)

theorem target_bound : GaleShapleyN3MaxProposalsBound (7) := by
  intro p j hj h
  have he : ∑ i,p i ≤ 7 := proposals p j (by decide) hj h
  exact_mod_cast he
end SharpBounds

#print axioms SharpBounds.target_bound
