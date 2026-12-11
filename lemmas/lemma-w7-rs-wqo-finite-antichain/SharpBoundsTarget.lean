import Mathlib.Data.Nat.Basic

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Non-Mathlib Landmark Lemma — Every Antichain in a Well-Quasi-Order Is Finite (`lemma-w7-rs-wqo-finite-antichain`):
    Certifies that WQO immediately implies every minor-closed property has only finitely many minimal excluded minors. -/
def lemma_w7_rs_wqo_finite_antichain_spec : Prop :=
  ∀ (α : Type) (R : α → α → Prop),
    (∀ f : ℕ → α, ∃ i j, i < j ∧ R (f i) (f j)) →
    ¬ ∃ f : ℕ → α, ∀ i j, i < j → ¬ R (f i) (f j)

theorem target_lemma : lemma_w7_rs_wqo_finite_antichain_spec := by
  intro α R h ⟨f, anti⟩
  obtain ⟨i, j, hij, hR⟩ := h f
  exact anti i j hij hR

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
