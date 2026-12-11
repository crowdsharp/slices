import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.Linarith.Frontend

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.BorsukDim4PartitionPiecesCapBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : BorsukDim4PartitionPiecesCapBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/bo/borsuk-dim4-partition-pieces-cap/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Open-Problem Frontier Constant — 4-Dimensional Borsuk Diameter-Partition Upper Bound (Every Diameter-1 Set in ℝ⁴ Splits into ≤ C Pieces of Diameter < 1) (`borsuk-dim4-partition-pieces-cap`):
    Certified upper bound C on Borsuk's partition number b(4) in four dimensions. -/
def BorsukDim4PartitionPiecesCapBound (C : ℝ) : Prop :=
  5 ≤ C ∧
  ∃ K : ℕ, 5 ≤ K ∧ (K : ℝ) ≤ C ∧
    ∀ X : Set (Fin 4 → ℝ),
      (∀ x ∈ X, ∀ y ∈ X, (∑ j : Fin 4, ((x j - y j) ^ 2)) ≤ 1) →
      ∃ (r : ℝ) (part : (Fin 4 → ℝ) → Fin K),
        r < 1 ∧
        ∀ x ∈ X, ∀ y ∈ X, part x = part y →
          (∑ j : Fin 4, ((x j - y j) ^ 2)) ≤ (r ^ 2)

private noncomputable def borsukBin2 (a x : ℝ) : Fin 2 :=
  if x ≤ a+1/2 then 0 else 1

private noncomputable def borsukBin3 (a x : ℝ) : Fin 3 :=
  if x ≤ a+1/3 then 0 else if x ≤ a+2/3 then 1 else 2

private theorem borsukBin2_bound {a x y : ℝ}
    (hx : a ≤ x ∧ x ≤ a+1) (hy : a ≤ y ∧ y ≤ a+1)
    (h : borsukBin2 a x = borsukBin2 a y) : (x-y)^2 ≤ (1/2)^2 := by
  unfold borsukBin2 at h
  split_ifs at h <;> try contradiction
  all_goals exact sq_le_sq' (by linarith [hx.1,hx.2,hy.1,hy.2]) (by linarith [hx.1,hx.2,hy.1,hy.2])

private theorem borsukBin3_bound {a x y : ℝ}
    (hx : a ≤ x ∧ x ≤ a+1) (hy : a ≤ y ∧ y ≤ a+1)
    (h : borsukBin3 a x = borsukBin3 a y) : (x-y)^2 ≤ (1/3)^2 := by
  unfold borsukBin3 at h
  split_ifs at h <;> try contradiction
  all_goals exact sq_le_sq' (by linarith [hx.1,hx.2,hy.1,hy.2]) (by linarith [hx.1,hx.2,hy.1,hy.2])

theorem target_bound : BorsukDim4PartitionPiecesCapBound (24) := by
  refine ⟨by norm_num, 24, by decide, by norm_num, ?_⟩
  intro X hdiam
  classical
  by_cases hne : X.Nonempty
  · obtain ⟨z,hz⟩ := hne
    have hcoord (x) (hx : x ∈ X) (y) (hy : y ∈ X) (j : Fin 4) : x j - 1 ≤ y j := by
      have hsq : (x j - y j)^2 ≤ 1 :=
        (Finset.single_le_sum (f := fun k => (x k-y k)^2)
          (fun k _ => sq_nonneg (x k-y k)) (Finset.mem_univ j)).trans (hdiam x hx y hy)
      have habs : |x j-y j| ≤ |(1:ℝ)| := sq_le_sq.mp (hsq.trans_eq (one_pow 2).symm)
      rw [abs_one] at habs
      linarith [(abs_le.mp habs).2]
    let T (j : Fin 4) : Set ℝ := (fun x : Fin 4 → ℝ => x j) '' X
    let a (j : Fin 4) := sInf (T j)
    have hTne (j) : (T j).Nonempty := ⟨z j, ⟨z,hz,rfl⟩⟩
    have hTbelow (j) : BddBelow (T j) := by
      refine ⟨z j-1, ?_⟩
      rintro _ ⟨x,hx,rfl⟩
      exact hcoord z hz x hx j
    have hbox (x) (hx : x ∈ X) (j : Fin 4) : a j ≤ x j ∧ x j ≤ a j + 1 := by
      refine ⟨csInf_le (hTbelow j) ⟨x,hx,rfl⟩, ?_⟩
      have hLow : x j - 1 ≤ a j := by
        apply le_csInf (hTne j)
        rintro _ ⟨y,hy,rfl⟩
        exact hcoord x hx y hy j
      linarith
    let Box := Fin 2 × Fin 2 × Fin 2 × Fin 3
    let box (x : Fin 4 → ℝ) : Box :=
      (borsukBin2 (a 0) (x 0), borsukBin2 (a 1) (x 1), borsukBin2 (a 2) (x 2), borsukBin3 (a 3) (x 3))
    let e : Box ≃ Fin 24 := Fintype.equivFinOfCardEq (by
      norm_num [Box, Fintype.card_prod, Fintype.card_fin])
    refine ⟨15/16, e ∘ box, by norm_num, ?_⟩
    intro x hx y hy he
    have heq := e.injective he
    have h0 := borsukBin2_bound (hbox x hx 0) (hbox y hy 0) (congrArg Prod.fst heq)
    have h1 := borsukBin2_bound (hbox x hx 1) (hbox y hy 1) (congrArg (fun t : Box => t.2.1) heq)
    have h2 := borsukBin2_bound (hbox x hx 2) (hbox y hy 2) (congrArg (fun t : Box => t.2.2.1) heq)
    have h3 := borsukBin3_bound (hbox x hx 3) (hbox y hy 3) (congrArg (fun t : Box => t.2.2.2) heq)
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    change (x 0-y 0)^2 + ((x 1-y 1)^2 + ((x 2-y 2)^2 + (x 3-y 3)^2)) ≤ (15/16:ℝ)^2
    linarith only [h0,h1,h2,h3]
  · refine ⟨0, fun _ => 0, by norm_num, ?_⟩
    intro x hx
    exact (hne ⟨x,hx⟩).elim

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
