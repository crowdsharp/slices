/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (JSON `summit_id`: `summit-konig-hall-bipartite-deficiency`, single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under summits/summit-konig-hall-bipartite-deficiency/ (exclude .lake/) -/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card

open scoped Classical

namespace SharpBounds

/-- Grand Problem Specification — Kőnig–Egerváry Matching–Cover Weak Duality, Ore Deficiency & Regular Hall Expansion (`summit-konig-hall-bipartite-deficiency`):
    Decomposed into bipartite matching vs. vertex-cover weak duality (|M| ≤ |C_L| + |C_R|) + Ore's neighborhood deficiency inequality + d-regular Hall |N(S)| ≥ |S|.
    Export required in `SharpBoundsTarget.lean`:
      `theorem target_theorem : target_conjecture := ...`
    using standard Lean 4 axioms only (`--trust=0`, `0 sorry`, `leanprover/lean4:v4.36.0`). 
    Submit via `POST /api/summits/submit` or PR to `https://github.com/crowdsharp/slices` under `summits/summit-konig-hall-bipartite-deficiency/`. -/
def target_conjecture : Prop :=
  (∀ (m n k : ℕ) (E : Fin m → Fin n → Prop) (L : Fin k → Fin m) (R : Fin k → Fin n)
     (CL : Finset (Fin m)) (CR : Finset (Fin n)),
    Function.Injective L → Function.Injective R →
    (∀ t : Fin k, E (L t) (R t)) →
    (∀ u : Fin m, ∀ v : Fin n, E u v → u ∈ CL ∨ v ∈ CR) →
    k ≤ CL.card + CR.card) ∧
  (∀ (m n d : ℕ) (E : Fin m → Fin n → Prop) [DecidableRel E] (S : Finset (Fin m)),
    1 ≤ d →
    (∀ u : Fin m, ((Finset.univ.filter (fun v : Fin n => E u v)).card) = d) →
    (∀ v : Fin n, ((Finset.univ.filter (fun u : Fin m => E u v)).card) = d) →
    S.card ≤ ((Finset.univ.filter (fun v : Fin n => ∃ u ∈ S, E u v)).card))

theorem target_theorem : target_conjecture := by
  classical
  constructor
  · intro m n k E L R CL CR hL hR hE hcover
    let left := Finset.univ.filter (fun t : Fin k => L t ∈ CL)
    let right := Finset.univ.filter (fun t : Fin k => L t ∉ CL)
    have hcard : left.card + right.card = k := by
      simpa [left,right] using Finset.card_filter_add_card_filter_not (s := Finset.univ)
        (fun t : Fin k => L t ∈ CL)
    have hLc : left.card ≤ CL.card := by
      rw [← Finset.card_image_of_injective left hL]
      apply Finset.card_le_card
      intro u hu
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hu
      exact (Finset.mem_filter.mp hi).2
    have hRc : right.card ≤ CR.card := by
      rw [← Finset.card_image_of_injective right hR]
      apply Finset.card_le_card
      intro v hv
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hv
      exact (hcover _ _ (hE i)).resolve_left (Finset.mem_filter.mp hi).2
    omega
  · intro m n d E _ S hd hleft hright
    let T := Finset.univ.filter (fun v : Fin n => ∃ u ∈ S, E u v)
    let w (u : Fin m) (v : Fin n) : ℕ := if E u v then 1 else 0
    have row (u : Fin m) (hu : u ∈ S) : (∑ v ∈ T, w u v) = d := by
      have ht : T.filter (E u) = Finset.univ.filter (E u) := by
        ext v
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨And.right, fun h => ⟨⟨u,hu,h⟩,h⟩⟩
      dsimp only [w]
      rw [← Finset.sum_filter]
      simpa using (congrArg Finset.card ht).trans (hleft u)
    have col (v : Fin n) : (∑ u ∈ S, w u v) ≤ d := by
      rw [← hright v]
      have hh : S.filter (fun u => E u v) ⊆ Finset.univ.filter (fun u => E u v) :=
        Finset.filter_subset_filter _ (Finset.subset_univ _)
      dsimp only [w]
      rw [← Finset.sum_filter]
      simpa using Finset.card_le_card hh
    have h : S.card * d ≤ T.card * d := calc
      _ = ∑ u ∈ S, d := by simp
      _ = ∑ u ∈ S, ∑ v ∈ T, w u v := Finset.sum_congr rfl (fun u hu => (row u hu).symm)
      _ = ∑ v ∈ T, ∑ u ∈ S, w u v := Finset.sum_comm
      _ ≤ ∑ v ∈ T, d := Finset.sum_le_sum (fun v _ => col v)
      _ = _ := by simp
    exact Nat.le_of_mul_le_mul_right h (by omega)
end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_theorem
