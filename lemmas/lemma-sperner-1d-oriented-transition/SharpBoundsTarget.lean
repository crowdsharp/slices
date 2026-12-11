import Mathlib.Data.Fin.Basic

open scoped Classical

namespace CrowdSharp.Lemmas

/-- 1D Sperner Oriented (false → true) Panchromatic Edge Existence (`lemma-sperner-1d-oriented-transition`): Locates a positively oriented (false, true) transition edge in any 1D Sperner coloring, enabling discrete sign-change bracketing. -/
def lemma_sperner_1d_oriented_transition_spec : Prop :=
  ∀ (N : ℕ) (c : Fin (N + 2) → Bool),
    c 0 = false → c (Fin.last (N + 1)) = true →
    ∃ k : Fin (N + 1), c k.castSucc = false ∧ c k.succ = true

theorem target_lemma : lemma_sperner_1d_oriented_transition_spec := by
  intro N c h0 h1
  by_contra! h
  have all (i : Fin (N+2)) : c i=false := by
    induction i using Fin.induction with
    | zero => exact h0
    | succ i ih =>
      have hn := h i ih
      cases e : c i.succ <;> simp_all
  simpa [h1] using all (Fin.last (N+1))

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
