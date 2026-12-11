/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.HallRegularBipartiteNeighborhoodRatioBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : HallRegularBipartiteNeighborhoodRatioBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ha/hall-regular-bipartite-neighborhood-ratio/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — d-Regular Bipartite Hall Neighborhood Expansion Ratio (|N(S)| ≥ C · |S|) (`hall-regular-bipartite-neighborhood-ratio`):
    Exact sharp constant C = 1 in Hall's neighborhood expansion inequality for d-regular bipartite graphs. -/
def HallRegularBipartiteNeighborhoodRatioBound (C : ℝ) : Prop :=
  ∀ (m n d : ℕ) (E : Fin m → Fin n → Prop) [DecidableRel E] (S : Finset (Fin m)),
    1 ≤ d →
    (∀ u : Fin m, ((Finset.univ.filter (fun v : Fin n => E u v)).card) = d) →
    (∀ v : Fin n, ((Finset.univ.filter (fun u : Fin m => E u v)).card) = d) →
    C * (S.card : ℝ) ≤ (((Finset.univ.filter (fun v : Fin n => ∃ u ∈ S, E u v)).card : ℕ) : ℝ)

theorem target_bound : HallRegularBipartiteNeighborhoodRatioBound 1 := by
  intro m n d E _ S hd hrow hcol
  let N := (Finset.univ : Finset (Fin n)).filter (fun v => ∃ u ∈ S, E u v)
  have hr (u : Fin m) (hu : u ∈ S) : ((N.filter (E u)).card) = d := by
    have he : N.filter (E u) = Finset.univ.filter (E u) := by
      ext v
      simp only [N, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨And.right, fun h => ⟨⟨u, hu, h⟩, h⟩⟩
    rw [he, hrow]
  have hc (v : Fin n) : (S.filter (fun u => E u v)).card ≤ d := by
    rw [← hcol v]
    exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ S))
  have hcount : S.card * d ≤ N.card * d := by
    calc
      _ = ∑ u ∈ S, ((N.filter (E u)).card) := by
        have he : (∑ u ∈ S, ((N.filter (E u)).card)) = ∑ _u ∈ S, d :=
          Finset.sum_congr rfl hr
        rw [he]
        simp
      _ = ∑ v ∈ N, ((S.filter (fun u => E u v)).card) := by
        simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
        exact Finset.sum_comm
      _ ≤ ∑ _v ∈ N, d := Finset.sum_le_sum (fun v _ => hc v)
      _ = _ := by simp
  have hh : S.card ≤ N.card := Nat.le_of_mul_le_mul_right hcount (by omega)
  simpa only [one_mul] using (by exact_mod_cast hh : (S.card : ℝ) ≤ (N.card : ℝ))

theorem coefficient_ceiling (C : ℝ) (h : HallRegularBipartiteNeighborhoodRatioBound C) : C ≤ 1 := by
  have hi : DecidableRel (fun (_ : Fin 1) (_ : Fin 1) => True) := fun _ _ => isTrue trivial
  have hh := h 1 1 1 (fun _ _ => True) (S := (Finset.univ : Finset (Fin 1)))
    (by norm_num) (by simp) (by simp)
  simpa using hh

#print axioms coefficient_ceiling

#print axioms target_bound

end SharpBounds
