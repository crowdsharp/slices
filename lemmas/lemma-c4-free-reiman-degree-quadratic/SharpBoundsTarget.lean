/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_c4_free_reiman_degree_quadratic/ -/

import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.Ring.Nat

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Reiman C₄-Free Cherry-Counting Inequality (∑_u C(deg(u), 2) ≤ C(n, 2) on C₄-Free Graphs) (`lemma-c4-free-reiman-degree-quadratic`): Woodall proved no thrackle contains C₄! In any C₄-free graph, every pair of distinct vertices has at most 1 common neighbor, so counting 2-paths (cherries) proves ∑_u C(deg(u), 2) ≤ C(n, 2). -/
def lemma_c4_free_reiman_degree_quadratic_spec : Prop :=
  ∀ (n : ℕ) (adj : Fin n → Fin n → Bool),
    (∀ u : Fin n, adj u u = false) →
    (∀ u v : Fin n, adj u v = adj v u) →
    (∀ a c : Fin n, a ≠ c →
      ((Finset.univ.filter (fun b : Fin n => adj a b = true ∧ adj b c = true)).card) ≤ 1) →
    (∑ b : Fin n,
      let d := (Finset.univ.filter (fun u : Fin n => adj b u = true)).card
      d * (d - 1)) ≤ n * (n - 1)

theorem target_lemma : lemma_c4_free_reiman_degree_quadratic_spec := by
  intro n adj _ hsym hcommon
  let N (b : Fin n) := Finset.univ.filter (fun a => adj b a = true)
  let S : Finset (Σ _b : Fin n, Fin n × Fin n) := Finset.univ.sigma fun b => (N b).offDiag
  let T := (Finset.univ : Finset (Fin n)).offDiag
  have hmap : Set.MapsTo (fun p : Σ _b : Fin n, Fin n × Fin n => p.2) (↑S) (↑T) := by
    rintro ⟨b, a, c⟩ hp
    have hp' := (Finset.mem_offDiag.mp (Finset.mem_sigma.mp hp).2).2.2
    exact Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, hp'⟩
  have hinj : Set.InjOn (fun p : Σ _b : Fin n, Fin n × Fin n => p.2) (↑S) := by
    rintro ⟨b, a, c⟩ hp ⟨b', a', c'⟩ hp' he
    change (a,c) = (a',c') at he
    injection he with ha hc
    subst a'
    subst c'
    obtain ⟨ha, hc, hne⟩ := Finset.mem_offDiag.mp (Finset.mem_sigma.mp hp).2
    obtain ⟨ha', hc', _⟩ := Finset.mem_offDiag.mp (Finset.mem_sigma.mp hp').2
    have hmem (i : Fin n) (hi : a ∈ N i) (hj : c ∈ N i) :
        i ∈ Finset.univ.filter (fun v : Fin n => adj a v = true ∧ adj v c = true) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, (Finset.mem_filter.mp hj).2⟩
      rw [hsym a i]
      exact (Finset.mem_filter.mp hi).2
    have hb := Finset.card_le_one_iff.mp (hcommon a c hne) (hmem b ha hc) (hmem b' ha' hc')
    cases hb
    rfl
  have hcard := Finset.card_le_card_of_injOn _ hmap hinj
  simpa [S, T, N, Finset.card_sigma, Finset.offDiag_card, Nat.mul_sub_one] using hcard

#print axioms target_lemma

end CrowdSharp.Lemmas
