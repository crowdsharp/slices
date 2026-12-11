import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Fin

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Seymour Conjecture Low-Outdegree Lemma (δ⁺(D) = 0 or δ⁺(D) = 1 Automatically Gives a Seymour Vertex) (`lemma-seymour-sink-or-outdeg-one-vertex`): Proves unconditionally that any finite oriented simple graph with minimum out-degree δ⁺(D) ≤ 1 has a minimum-outdegree vertex v satisfying |N⁺⁺(v)| ≥ |N⁺(v)|. -/
def lemma_seymour_sink_or_outdeg_one_vertex_spec : Prop :=
  ∀ {n : ℕ} (A : Fin n → Fin n → Bool) (v u : Fin n),
    (∀ x, A x x = false) →
    (∀ x y, A x y = true → A y x = false) →
    (Finset.univ.filter (fun x => A v x = true) = {u}) →
    1 ≤ (Finset.univ.filter (fun w => A u w = true)).card →
    1 ≤ (Finset.univ.filter (fun w => w ≠ v ∧ A v w = false ∧ A u w = true)).card

theorem target_lemma : lemma_seymour_sink_or_outdeg_one_vertex_spec := by
  intro n A v u loop oriented outV outU
  obtain ⟨w, hw⟩ := Finset.card_pos.mp outU
  have huw : A u w = true := (Finset.mem_filter.mp hw).2
  have hmu : u ∈ Finset.univ.filter (fun x => A v x = true) := by rw [outV]; simp
  have hvu : A v u = true := (Finset.mem_filter.mp hmu).2
  have hwv : w ≠ v := by
    intro h
    subst w
    rw [oriented v u hvu] at huw
    contradiction
  have hvw : A v w = false := by
    cases h : A v w with
    | false => rfl
    | true =>
      have hm : w ∈ Finset.univ.filter (fun x => A v x = true) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ w, h⟩
      rw [outV] at hm
      have he := Finset.mem_singleton.mp hm
      rw [he, loop] at huw
      contradiction
  exact Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwv, hvw, huw⟩⟩

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
