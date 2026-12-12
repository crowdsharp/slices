import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Finset.Card

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_vizing_matching_degree_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_vizing_matching_degree_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-vizing-matching-degree`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-vizing-matching-degree/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Maximum Matching Lower Bound in Regular Bipartite Graphs (Hall Corollary) -/
noncomputable def lemma_vizing_matching_degree_spec : Prop :=
  ∀ (n d : ℕ) (adj : Fin n → Fin n → Bool) (S : Finset (Fin n)),
    1 ≤ d →
    (∀ x, (Finset.univ.filter (fun y : Fin n => adj x y = true)).card = d) →
    (∀ y, (Finset.univ.filter (fun x : Fin n => adj x y = true)).card = d) →
    S.card ≤ (Finset.univ.filter (fun y : Fin n => ∃ x ∈ S, adj x y = true)).card

theorem target_lemma : lemma_vizing_matching_degree_spec := by
  classical
  intro n d adj S hd hrow hcol
  let T := Finset.univ.filter (fun y : Fin n => ∃ x ∈ S, adj x y = true)
  let edge (x y : Fin n) : ℕ := if adj x y = true then 1 else 0
  have hR (x : Fin n) (hx : x ∈ S) : ∑ y ∈ T, edge x y = d := by
    have he : T.filter (fun y => adj x y = true) =
        Finset.univ.filter (fun y => adj x y = true) := by
      ext y
      simp only [T, Finset.mem_filter,Finset.mem_univ,true_and]
      exact ⟨And.right,fun hy => ⟨⟨x,hx,hy⟩,hy⟩⟩
    simp only [edge, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,Nat.cast_id, mul_one, he, hrow]
  have hC (y : Fin n) : ∑ x ∈ S, edge x y ≤ d := by
    have hsub : S.filter (fun x => adj x y = true) ⊆
        Finset.univ.filter (fun x => adj x y = true) := Finset.filter_subset_filter _ (Finset.subset_univ _)
    simpa only [edge, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,Nat.cast_id, mul_one, hcol]
      using Finset.card_le_card hsub
  have heq : (∑ x ∈ S, ∑ y ∈ T, edge x y) = S.card*d := by
    rw [show (∑ x ∈ S, ∑ y ∈ T, edge x y) = ∑ _x ∈ S, d from Finset.sum_congr rfl hR]
    simp only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id]
  have hh : S.card*d ≤ T.card*d := by
    rw [← heq,Finset.sum_comm]
    have H := Finset.sum_le_sum (s := T) (fun y _ => hC y)
    simpa only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id] using H
  exact Nat.le_of_mul_le_mul_right hh (by omega)

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
