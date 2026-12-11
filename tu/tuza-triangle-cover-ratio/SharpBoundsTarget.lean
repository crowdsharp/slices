import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Prod

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.TuzaTriangleCoverRatioBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : TuzaTriangleCoverRatioBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/tu/tuza-triangle-cover-ratio/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Open-Problem Frontier Constant — Tuza Triangle Edge-Cover to Packing Ratio (tau_3 / nu_3 <= C) (`tuza-triangle-cover-ratio`):
    Universal constant C such that if every pairwise edge-disjoint triangle packing in G has size <= nu, then some edge set of size <= C * nu hits every triangle in G. -/
def TuzaTriangleCoverRatioBound (C : ℝ) : Prop :=
  ∀ (n ν : ℕ) (adj : Fin n → Fin n → Bool),
    (∀ u : Fin n, adj u u = false) →
    (∀ u v : Fin n, adj u v = adj v u) →
    (∀ P : Finset (Fin n × Fin n × Fin n),
      (∀ t ∈ P, t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ adj t.1 t.2.1 = true ∧ adj t.2.1 t.2.2 = true ∧ adj t.1 t.2.2 = true) →
      (∀ t₁ ∈ P, ∀ t₂ ∈ P, t₁ ≠ t₂ →
        (({t₁.1, t₁.2.1, t₁.2.2} : Finset (Fin n)) ∩ ({t₂.1, t₂.2.1, t₂.2.2} : Finset (Fin n))).card ≤ 1) →
      P.card ≤ ν) →
    ∃ E : Finset (Fin n × Fin n),
      (E.card : ℝ) ≤ C * (ν : ℝ) ∧
      ∀ a b c : Fin n, a < b → b < c →
        adj a b = true → adj b c = true → adj a c = true →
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

theorem target_bound : TuzaTriangleCoverRatioBound (3) := by
  classical
  intro n ν adj _ _ hν
  let IsTriangle (t : Fin n × Fin n × Fin n) : Prop :=
    t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ adj t.1 t.2.1 = true ∧ adj t.2.1 t.2.2 = true ∧
      adj t.1 t.2.2 = true
  let IsPacking (P : Finset (Fin n × Fin n × Fin n)) : Prop :=
    (∀ t ∈ P, IsTriangle t) ∧
    ∀ t ∈ P, ∀ s ∈ P, t ≠ s → (vertices t ∩ vertices s).card ≤ 1
  let choices := Finset.univ.powerset.filter IsPacking
  have hempty : (∅ : Finset (Fin n × Fin n × Fin n)) ∈ choices := by
    simp only [choices, Finset.mem_filter, Finset.mem_powerset, Finset.empty_subset, IsPacking,
      Finset.notMem_empty, false_implies, implies_true, and_self]
  obtain ⟨P, hP, hmax⟩ := Finset.exists_max_image choices Finset.card ⟨∅, hempty⟩
  obtain ⟨htri, hpack⟩ := (Finset.mem_filter.mp hP).2
  have hhit (a b c : Fin n) (ht : IsTriangle (a, b, c)) :
      ∃ t ∈ P, 2 ≤ (vertices (a, b, c) ∩ vertices t).card := by
    let q := (a, b, c)
    by_contra! hmiss
    have hsep (t : Fin n × Fin n × Fin n) (ht : t ∈ P) :
        (vertices q ∩ vertices t).card ≤ 1 := Nat.le_of_lt_succ (hmiss t ht)
    have hn : q ∉ P := by
      intro hin
      have hb := hsep q hin
      rw [Finset.inter_self] at hb
      have hc : 1 < (vertices q).card :=
        Finset.one_lt_card_iff.mpr ⟨a, b, by simp [vertices, q], by simp [vertices, q], ht.1.ne⟩
      omega
    have hInsert : insert q P ∈ choices := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩
      refine ⟨?_, ?_⟩
      · intro t ht'
        rcases Finset.mem_insert.mp ht' with rfl | h
        · exact ht
        · exact htri _ h
      · intro t ht' s hs hne
        rcases Finset.mem_insert.mp ht' with rfl | htP <;> rcases Finset.mem_insert.mp hs with rfl | hsP
        · exact (hne rfl).elim
        · exact hsep s hsP
        · simpa only [Finset.inter_comm] using hsep t htP
        · exact hpack t htP s hsP hne
    have hcontradict := hmax (insert q P) hInsert
    rw [Finset.card_insert_of_notMem hn] at hcontradict
    omega
  have hPcard : P.card ≤ ν := hν P htri hpack
  obtain ⟨E, hEc, hcov⟩ := tuzaCover P (fun t ht => ⟨(htri t ht).1, (htri t ht).2.1⟩)
  refine ⟨E, ?_, fun a b c hab hbc h₁ h₂ h₃ => hcov a b c hab hbc (hhit a b c ⟨hab, hbc, h₁, h₂, h₃⟩)⟩
  exact_mod_cast hEc.trans (Nat.mul_le_mul_left 3 hPcard)

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
