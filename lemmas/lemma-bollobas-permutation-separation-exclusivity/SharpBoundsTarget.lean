/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_bollobas_permutation_separation_exclusivity/ -/

import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Group.End
import Mathlib.Data.Fin.Basic
import Mathlib.Order.Fin.Basic

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Bollobás Permutation Separation Event Disjointness (A_i < B_i and A_j < B_j Cannot Co-Occur for i ≠ j) (`lemma-bollobas-permutation-separation-exclusivity`): If x ∈ A_i ∩ B_j and y ∈ A_j ∩ B_i, then 'every element of A_i precedes every element of B_i' gives π(x) < π(y), contradicting π(y) < π(x) from pair j! -/
def lemma_bollobas_permutation_separation_exclusivity_spec : Prop :=
  ∀ (N : ℕ) (A₁ B₁ A₂ B₂ : Finset (Fin N)) (π : Equiv.Perm (Fin N)),
    (A₁ ∩ B₂).Nonempty → (A₂ ∩ B₁).Nonempty →
    ¬ ((∀ a ∈ A₁, ∀ b ∈ B₁, π a < π b) ∧ (∀ a ∈ A₂, ∀ b ∈ B₂, π a < π b))

theorem target_lemma : lemma_bollobas_permutation_separation_exclusivity_spec := by
  intro N A B C D π h₁ h₂ h
  obtain ⟨x, hx⟩ := h₁
  obtain ⟨y, hy⟩ := h₂
  have hx' := Finset.mem_inter.1 hx
  have hy' := Finset.mem_inter.1 hy
  exact lt_asymm (h.1 x hx'.1 y hy'.2) (h.2 y hy'.1 x hx'.2)

#print axioms target_lemma

end CrowdSharp.Lemmas
