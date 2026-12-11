import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.MooreDiameter2VertexExcessCapBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : MooreDiameter2VertexExcessCapBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/mo/moore-diameter2-vertex-excess-cap/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Diameter-2 Max-Degree-d Moore Additive Vertex Excess Ceiling (|V| − d² ≤ C = 1) (`moore-diameter2-vertex-excess-cap`):
    Exact sharp Moore excess constant C = 1 in |V(G)| <= d^2 + C for diameter-2 graphs. -/
def MooreDiameter2VertexExcessCapBound (C : ℝ) : Prop :=
  ∀ (n d : ℕ) (adj : Fin n → Fin n → Bool),
    1 ≤ n →
    (∀ u : Fin n, adj u u = false) →
    (∀ u v : Fin n, adj u v = adj v u) →
    (∀ u : Fin n, (Finset.univ.filter (fun v => adj u v = true)).card ≤ d) →
    (∀ u v : Fin n, u = v ∨ adj u v = true ∨ ∃ w : Fin n, adj u w = true ∧ adj w v = true) →
    (n : ℝ) - ((d : ℝ) ^ 2) ≤ C

private theorem moore_bound (n d : ℕ) (adj : Fin n → Fin n → Bool) (hn : 1 ≤ n)
    (hSym : ∀ u v, adj u v = adj v u)
    (hdeg : ∀ u : Fin n, (Finset.univ.filter (fun v => adj u v = true)).card ≤ d)
    (hdist : ∀ u v : Fin n, u = v ∨ adj u v = true ∨ ∃ w, adj u w = true ∧ adj w v = true) :
    n ≤ d ^ 2 + 1 := by
  classical
  let r : Fin n := ⟨0, hn⟩
  let N (u : Fin n) := Finset.univ.filter (fun v => adj u v = true)
  let D := (N r).biUnion (fun u => (N u).erase r)
  have hcover : (Finset.univ : Finset (Fin n)) ⊆ ({r} ∪ N r) ∪ D := by
    intro v _
    rcases hdist r v with h | h | ⟨u, hu, huv⟩
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl (Finset.mem_singleton.mpr h.symm))))
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))))
    · by_cases hv : v = r
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl (Finset.mem_singleton.mpr hv))))
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr
          ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩,
            Finset.mem_erase.mpr ⟨hv, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩⟩⟩))
  have hD : D.card ≤ (N r).card * (d - 1) := by
    apply Finset.card_biUnion_le.trans
    calc
      _ ≤ ∑ _u ∈ N r, (d - 1) := by
        apply Finset.sum_le_sum
        intro u hu
        have hu' : adj r u = true := (Finset.mem_filter.mp hu).2
        have hr : r ∈ N u := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hSym u r).trans hu'⟩
        rw [Finset.card_erase_of_mem hr]
        exact Nat.sub_le_sub_right (hdeg u) 1
      _ = _ := Finset.sum_const_nat (fun _ _ => rfl)
  have hD' := hD.trans (Nat.mul_le_mul_right (d - 1) (hdeg r))
  have hC := Finset.card_le_card hcover
  have hU₁ := Finset.card_union_le ({r} : Finset (Fin n)) (N r)
  have hU₂ := Finset.card_union_le (({r} : Finset (Fin n)) ∪ N r) D
  have hNr : (N r).card ≤ d := hdeg r
  rw [Finset.card_univ, Fintype.card_fin] at hC
  rw [Finset.card_singleton] at hU₁
  have he : d + d*(d-1) = d^2 := by
    cases d with
    | zero => rfl
    | succ d => simp only [Nat.succ_sub_one, Nat.succ_eq_add_one]; ring
  omega

theorem target_bound : MooreDiameter2VertexExcessCapBound (1) := by
  intro n d adj hn _ hSym hdeg hdist
  have h := moore_bound n d adj hn hSym hdeg hdist
  have hr : (n : ℝ) ≤ (d : ℝ)^2 + 1 := by exact_mod_cast h
  linarith only [hr]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
