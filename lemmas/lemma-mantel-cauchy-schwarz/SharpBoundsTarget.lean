/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/lemma_mantel_cauchy_schwarz/ -/

import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan

namespace CrowdSharp.Lemmas

/-- Mantel's Triangle-Free Bound via Cauchy–Schwarz: e(G) ≤ n²/4 -/
noncomputable def lemma_mantel_cauchy_schwarz_spec : Prop :=
  ∀ (n : ℕ) (adj : Fin n → Fin n → Bool),
    (∀ u : Fin n, adj u u = false) →
    (∀ u v : Fin n, adj u v = adj v u) →
    (∀ a b c : Fin n, ¬ (adj a b = true ∧ adj b c = true ∧ adj c a = true)) →
    2 * (Finset.univ.filter (fun p : Fin n × Fin n => adj p.1 p.2 = true)).card ≤ n * n

private abbrev graphOfBool {n : ℕ} (adj : Fin n → Fin n → Bool)
    (loop : ∀ u, adj u u = false) (symm : ∀ u v, adj u v = adj v u) : SimpleGraph (Fin n) where
  Adj u v := adj u v = true
  symm := ⟨fun u v h => (symm u v).symm.trans h⟩
  loopless := ⟨fun u h => Bool.false_ne_true ((loop u).symm.trans h)⟩

private theorem ordered_card {n : ℕ} (adj : Fin n → Fin n → Bool)
    (loop : ∀ u, adj u u = false) (symm : ∀ u v, adj u v = adj v u) :
    (Finset.univ.filter (fun p : Fin n × Fin n => adj p.1 p.2 = true)).card =
      2 * (graphOfBool adj loop symm).edgeFinset.card := by
  classical
  let G := graphOfBool adj loop symm
  change _ = 2 * G.edgeFinset.card
  rw [← G.sum_degrees_eq_twice_card_edges, ← Finset.univ_product_univ, Finset.card_filter,
    Finset.sum_product]
  apply Finset.sum_congr rfl
  intro v _
  rw [SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter, Finset.card_filter]

theorem target_lemma : lemma_mantel_cauchy_schwarz_spec := by
  intro n adj loop symm triangle
  let G := graphOfBool adj loop symm
  have hfree : G.CliqueFree (2 + 1) := by
    intro s hs
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hs.card_eq
    apply triangle a b c
    exact ⟨hs.isClique (by simp) (by simp) hab, hs.isClique (by simp) (by simp) hbc,
      hs.isClique (by simp) (by simp) hac.symm⟩
  have h := hfree.card_edgeFinset_le
  rw [Fintype.card_fin, SimpleGraph.turanNumber_two] at h
  rw [ordered_card adj loop symm]
  change 2 * (2 * G.edgeFinset.card) ≤ n * n
  rw [pow_two] at h
  omega

#print axioms target_lemma

end CrowdSharp.Lemmas
