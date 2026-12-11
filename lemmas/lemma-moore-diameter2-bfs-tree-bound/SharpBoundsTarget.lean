/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_moore_diameter2_bfs_tree_bound/ -/

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Diameter-2 Max-Degree-d Moore Vertex Bound (n ≤ 1 + d + d(d − 1) = d² + 1) (`lemma-moore-diameter2-bfs-tree-bound`): Fixing root r₀ ∈ V, there is 1 vertex at distance 0, at most d neighbors at distance 1, and each neighbor v ∈ N(r₀) has at most d − 1 non-r₀ neighbors at distance 2, totaling ≤ 1 + d + d(d−1) = d² + 1. -/
def lemma_moore_diameter2_bfs_tree_bound_spec : Prop :=
  ∀ (n d : ℕ) (adj : Fin n → Fin n → Bool),
    1 ≤ n →
    (∀ u : Fin n, adj u u = false) →
    (∀ u v : Fin n, adj u v = adj v u) →
    (∀ u : Fin n, (Finset.univ.filter (fun v => adj u v = true)).card ≤ d) →
    (∀ u v : Fin n, u = v ∨ adj u v = true ∨ ∃ w : Fin n, adj u w = true ∧ adj w v = true) →
    n ≤ d ^ 2 + 1

private theorem moore_order (n d : ℕ) (adj : Fin n → Fin n → Bool)
    (hn : 1 ≤ n)
    (hs : ∀ u v : Fin n, adj u v = adj v u)
    (hdeg : ∀ u : Fin n, (Finset.univ.filter (fun v => adj u v = true)).card ≤ d)
    (hdiam : ∀ u v : Fin n, u = v ∨ adj u v = true ∨
      ∃ w : Fin n, adj u w = true ∧ adj w v = true) :
    n ≤ d ^ 2 + 1 := by
  let r : Fin n := ⟨0, hn⟩
  let S (u : Fin n) := Finset.univ.filter (fun v => adj u v = true)
  let B := (S r).biUnion (fun w => (S w).erase r)
  have hmem (u v : Fin n) : v ∈ S u ↔ adj u v = true := by simp [S]
  have hB : B.card ≤ (S r).card * (d - 1) := by
    apply Finset.card_biUnion_le_card_mul
    intro w hw
    rw [Finset.card_erase_of_mem ((hmem w r).2 ((hs w r).trans ((hmem r w).1 hw)))]
    exact Nat.sub_le_sub_right (hdeg w) 1
  have hcover : (Finset.univ : Finset (Fin n)) ⊆ insert r (S r ∪ B) := by
    intro v _
    rcases hdiam r v with hv | hv | ⟨w, hw, hz⟩
    · rw [← hv]
      exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ ((hmem r v).2 hv))
    · by_cases hvr : v = r
      · rw [hvr]
        exact Finset.mem_insert_self _ _
      · apply Finset.mem_insert_of_mem
        apply Finset.mem_union_right
        exact Finset.mem_biUnion.2 ⟨w, (hmem r w).2 hw, Finset.mem_erase.2 ⟨hvr, (hmem w v).2 hz⟩⟩
  calc
    n = (Finset.univ : Finset (Fin n)).card := by simp
    _ ≤ (insert r (S r ∪ B)).card := Finset.card_le_card hcover
    _ ≤ (S r).card + B.card + 1 :=
      (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    _ ≤ d + d * (d - 1) + 1 :=
      Nat.add_le_add_right (Nat.add_le_add (hdeg r) (hB.trans (Nat.mul_le_mul_right _ (hdeg r)))) _
    _ = d ^ 2 + 1 := by
      cases d with
      | zero => decide
      | succ d => simp [pow_two, Nat.mul_succ, Nat.add_comm]

theorem target_lemma : lemma_moore_diameter2_bfs_tree_bound_spec := by
  intro n d adj hn _ hs hdeg hdiam
  exact moore_order n d adj hn hs hdeg hdiam

#print axioms target_lemma

end CrowdSharp.Lemmas
