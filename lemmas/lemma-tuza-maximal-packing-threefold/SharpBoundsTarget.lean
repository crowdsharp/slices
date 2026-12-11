import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_tuza_maximal_packing_threefold/ -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Tuza Maximal Edge-Disjoint Triangle Packing 3-Approximation & LP Weak Duality (`lemma-tuza-maximal-packing-threefold`): Proves both sides of the classical sandwich ν_△(G) ≤ τ_△(G) ≤ 3 ν_△(G): any edge cover hits at least one distinct edge per packed triangle, and taking all 3 edges of a maximal edge-disjoint triangle packing hits every triangle. -/
def lemma_tuza_maximal_packing_threefold_spec : Prop :=
  ∀ (n : ℕ) (adj : Fin n → Fin n → Bool) (P : Finset (Fin n × Fin n × Fin n)),
    (∀ t ∈ P, t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ adj t.1 t.2.1 = true ∧ adj t.2.1 t.2.2 = true ∧ adj t.1 t.2.2 = true) →
    (∀ a b c : Fin n, a < b → b < c → adj a b = true → adj b c = true → adj a c = true →
      ∃ t ∈ P, 2 ≤ (({a, b, c} : Finset (Fin n)) ∩ ({t.1, t.2.1, t.2.2} : Finset (Fin n))).card) →
    ∃ E : Finset (Fin n × Fin n),
      E.card ≤ 3 * P.card ∧
      ∀ a b c : Fin n, a < b → b < c → adj a b = true → adj b c = true → adj a c = true →
        (a, b) ∈ E ∨ (b, c) ∈ E ∨ (a, c) ∈ E

private def vertices {n : ℕ} (t : Fin n × Fin n × Fin n) : Finset (Fin n) :=
  {t.1, t.2.1, t.2.2}

private def edges {n : ℕ} (t : Fin n × Fin n × Fin n) : Finset (Fin n × Fin n) :=
  {(t.1, t.2.1), (t.2.1, t.2.2), (t.1, t.2.2)}

private lemma pair_in_edges {n : ℕ} {a b c x y : Fin n}
    (hab : a < b) (hbc : b < c) (hx : x ∈ vertices (a, b, c))
    (hy : y ∈ vertices (a, b, c)) (hxy : x < y) : (x, y) ∈ edges (a, b, c) := by
  simp only [vertices, Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    simp only [edges, Finset.mem_insert, Finset.mem_singleton, true_or, or_true] <;> omega

private lemma tuzaCover {n : ℕ} (P : Finset (Fin n × Fin n × Fin n))
    (hP : ∀ t ∈ P, t.1 < t.2.1 ∧ t.2.1 < t.2.2) :
    ∃ E : Finset (Fin n × Fin n), E.card ≤ 3 * P.card ∧
      ∀ a b c : Fin n, a < b → b < c →
        (∃ t ∈ P, 2 ≤ (vertices (a, b, c) ∩ vertices t).card) →
        (a, b) ∈ E ∨ (b, c) ∈ E ∨ (a, c) ∈ E := by
  classical
  refine ⟨P.biUnion edges, ?_, ?_⟩
  · calc
      _ ≤ ∑ t ∈ P, (edges t).card := Finset.card_biUnion_le
      _ ≤ ∑ _t ∈ P, 3 := Finset.sum_le_sum (fun _ _ => Finset.card_le_three)
      _ = _ := by simp only [Finset.sum_const, Nat.nsmul_eq_mul, Nat.mul_comm P.card]
  · intro a b c hab hbc hmeet
    obtain ⟨t, ht, hcard⟩ := hmeet
    obtain ⟨x, y, hx, hy, hne⟩ := Finset.one_lt_card_iff.mp hcard
    have usePair (x y : Fin n) (hx : x ∈ vertices (a, b, c) ∩ vertices t)
        (hy : y ∈ vertices (a, b, c) ∩ vertices t) (hxy : x < y) :
        (a, b) ∈ P.biUnion edges ∨ (b, c) ∈ P.biUnion edges ∨ (a, c) ∈ P.biUnion edges := by
      obtain ⟨hx1, hx2⟩ := Finset.mem_inter.mp hx
      obtain ⟨hy1, hy2⟩ := Finset.mem_inter.mp hy
      have hp1 := pair_in_edges hab hbc hx1 hy1 hxy
      have hp2 := pair_in_edges (hP t ht).1 (hP t ht).2 hx2 hy2 hxy
      have he : (x, y) ∈ P.biUnion edges := Finset.mem_biUnion.mpr ⟨t, ht, hp2⟩
      simp only [edges, Finset.mem_insert, Finset.mem_singleton] at hp1
      rcases hp1 with h | h | h
      · exact Or.inl (by rwa [h] at he)
      · exact Or.inr (Or.inl (by rwa [h] at he))
      · exact Or.inr (Or.inr (by rwa [h] at he))
    exact (lt_or_gt_of_ne hne).elim (usePair x y hx hy) (usePair y x hy hx)

theorem target_lemma : lemma_tuza_maximal_packing_threefold_spec := by
  intro n adj P hP hhit
  obtain ⟨E, hcard, hcover⟩ := tuzaCover P (fun t ht => ⟨(hP t ht).1, (hP t ht).2.1⟩)
  exact ⟨E, hcard, fun a b c hab hbc h₁ h₂ h₃ =>
    hcover a b c hab hbc (hhit a b c hab hbc h₁ h₂ h₃)⟩

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
