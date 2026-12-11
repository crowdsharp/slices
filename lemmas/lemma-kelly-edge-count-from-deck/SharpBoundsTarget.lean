import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Prod

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_kelly_edge_count_from_deck/ -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Kelly's Edge-Count Reconstruction Lemma ((n − 2) · |E(G)| = ∑_{v ∈ V} |E(G − v)| for All n ≥ 3) (`lemma-kelly-edge-count-from-deck`): Every edge e = {a, b} appears in exactly n − 2 vertex-deleted subgraphs G − v (for v ≠ a, b); since n − 2 ≥ 1 for n ≥ 3, |E(G)| (and hence every vertex degree deg_G(v) = |E(G)| − |E(G − v)|, so all regular graphs!) is uniquely determined by the deck! -/
def lemma_kelly_edge_count_from_deck_spec : Prop :=
  ∀ (n : ℕ) (G : Fin n → Fin n → Bool),
    3 ≤ n →
    (∀ x : Fin n, G x x = false) →
    (∀ x y : Fin n, G x y = G y x) →
    let edges := (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ G p.1 p.2 = true)).card
    let cardEdges := fun v : Fin n =>
      (Finset.univ.filter (fun p : Fin n × Fin n =>
        p.1 < p.2 ∧ p.1 ≠ v ∧ p.2 ≠ v ∧ G p.1 p.2 = true)).card
    (n - 2) * edges = ∑ v : Fin n, cardEdges v

theorem target_lemma : lemma_kelly_edge_count_from_deck_spec := by
  intro n G _ _ _ edges cardEdges
  let E := Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ G p.1 p.2 = true)
  let keep (v : Fin n) (e : Fin n × Fin n) := e.1 ≠ v ∧ e.2 ≠ v
  have hs (v : Fin n) : cardEdges v = ∑ e ∈ E, if keep v e then (1 : ℕ) else 0 := by
    have hsets : E.filter (keep v) = Finset.univ.filter (fun p : Fin n × Fin n =>
        p.1 < p.2 ∧ p.1 ≠ v ∧ p.2 ≠ v ∧ G p.1 p.2 = true) := by
      ext p
      simp only [E, keep, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨⟨h, hg⟩, h₁, h₂⟩ => ⟨h, h₁, h₂, hg⟩,
        fun ⟨h, h₁, h₂, hg⟩ => ⟨⟨h, hg⟩, h₁, h₂⟩⟩
    simp only [Finset.sum_boole, Nat.cast_id, hsets, cardEdges]
  have hp (e : Fin n × Fin n) (he : e ∈ E) :
      (∑ v : Fin n, if keep v e then (1 : ℕ) else 0) = n - 2 := by
    have hne : e.1 ≠ e.2 := ((Finset.mem_filter.mp he).2.1).ne
    have hsets : Finset.univ.filter (fun v => keep v e) =
        (Finset.univ.erase e.1).erase e.2 := by
      ext v
      simp only [keep, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, and_true]
      exact ⟨fun ⟨h₁, h₂⟩ => ⟨h₂.symm, h₁.symm⟩, fun ⟨h₂, h₁⟩ => ⟨h₁.symm, h₂.symm⟩⟩
    simp only [Finset.sum_boole, Nat.cast_id, hsets]
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin, Nat.sub_sub]
  simp only [hs]
  rw [Finset.sum_comm]
  calc
    (n - 2) * edges = ∑ _e ∈ E, (n - 2) := by
      rw [Finset.sum_const_nat (fun _ _ => rfl), Nat.mul_comm]
    _ = _ := Finset.sum_congr rfl fun e he => (hp e he).symm

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
