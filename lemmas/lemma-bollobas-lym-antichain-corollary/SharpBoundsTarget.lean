/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_bollobas_lym_antichain_corollary/ -/

import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Fintype.Basic

open scoped Classical

namespace CrowdSharp.Lemmas

/-- LYM Antichain Inequality ∑_{A ∈ F} C(N, |A|)^{-1} ≤ 1 Derived from Bollobás Set-Pairs (`lemma-bollobas-lym-antichain-corollary`): Setting B_i = Finset.univ \ A_i turns any Sperner antichain {A_i} into a Bollobás cross-intersecting set-pair system with |A_i| + |B_i| = N, immediately yielding LYM! -/
def lemma_bollobas_lym_antichain_corollary_spec : Prop :=
  ∀ (N m : ℕ) (A : Fin m → Finset (Fin N)),
    (∀ i j : Fin m, i ≠ j → ¬ (A i ⊆ A j)) →
    (∀ i : Fin m, Disjoint (A i) (Finset.univ \ A i)) ∧
    (∀ i j : Fin m, i ≠ j → ((A i) ∩ (Finset.univ \ A j)).Nonempty)

theorem target_lemma : lemma_bollobas_lym_antichain_corollary_spec := by
  intro N m A h
  refine ⟨fun i => Finset.disjoint_left.2 (fun _ hp hq => (Finset.mem_sdiff.1 hq).2 hp), ?_⟩
  intro i j hij
  by_contra he
  apply h i j hij
  intro x hx
  by_contra hy
  exact he ⟨x, Finset.mem_inter.2 ⟨hx, Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hy⟩⟩⟩

#print axioms target_lemma

end CrowdSharp.Lemmas
