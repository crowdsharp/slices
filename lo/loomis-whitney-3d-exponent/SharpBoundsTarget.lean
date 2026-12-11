/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.LoomisWhitney3dExponentBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : LoomisWhitney3dExponentBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lo/loomis-whitney-3d-exponent/ (exclude .lake/) -/

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — 3D Loomis–Whitney Volume-to-Projection Exponent |S|^C ≤ |π₁₂||π₂₃||π₁₃| (`loomis-whitney-3d-exponent`):
    Sharp scaling exponent C = 2 in the 3D discrete Loomis–Whitney projection inequality. -/
def LoomisWhitney3dExponentBound (C : ℝ) : Prop :=
  ∀ (n₁ n₂ n₃ : ℕ) (T : Finset (Fin n₁ × Fin n₂ × Fin n₃)),
    T.Nonempty →
    ((T.card : ℝ) ^ C) ≤
      ((T.image (fun p => (p.1, p.2.1))).card : ℝ) *
      ((T.image (fun p => (p.2.1, p.2.2))).card : ℝ) *
      ((T.image (fun p => (p.1, p.2.2))).card : ℝ)

private theorem projections_bound (n₁ n₂ n₃ : ℕ)
    (T : Finset (Fin n₁ × Fin n₂ × Fin n₃)) :
    T.card ^ 2 ≤
      (T.image (fun p => (p.1, p.2.1))).card *
      (T.image (fun p => (p.2.1, p.2.2))).card *
      (T.image (fun p => (p.1, p.2.2))).card := by
  let p₁₂ (p : Fin n₁ × Fin n₂ × Fin n₃) := (p.1,p.2.1)
  let p₂₃ (p : Fin n₁ × Fin n₂ × Fin n₃) := (p.2.1,p.2.2)
  let p₁₃ (p : Fin n₁ × Fin n₂ × Fin n₃) := (p.1,p.2.2)
  let X := T.image p₁₂
  let Y := T.image p₂₃
  let Z := T.image p₁₃
  let F (q : Fin n₁ × Fin n₂) := T.filter (fun t => p₁₂ t = q)
  let A (i : Fin n₁) := Z.filter (fun t => t.1 = i)
  let B (j : Fin n₂) := Y.filter (fun t => t.1 = j)
  have hA (q : Fin n₁ × Fin n₂) : (F q).card ≤ (A q.1).card := by
    apply Finset.card_le_card_of_injOn p₁₃
    · intro p hp
      obtain ⟨hpT,hp'⟩ := Finset.mem_filter.mp (show p ∈ F q from hp)
      exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hpT, congrArg Prod.fst hp'⟩
    · intro p hp t ht heq
      have ht' := (Finset.mem_filter.mp (show t ∈ F q from ht)).2
      have hp' := (Finset.mem_filter.mp (show p ∈ F q from hp)).2
      have h := hp'.trans ht'.symm
      have h₁ := congrArg (Prod.fst : Fin n₁ × Fin n₂ → Fin n₁) h
      have h₂ := congrArg (Prod.snd : Fin n₁ × Fin n₂ → Fin n₂) h
      have h₃ := congrArg (Prod.snd : Fin n₁ × Fin n₃ → Fin n₃) heq
      exact Prod.ext h₁ (Prod.ext h₂ h₃)
  have hB (q : Fin n₁ × Fin n₂) : (F q).card ≤ (B q.2).card := by
    apply Finset.card_le_card_of_injOn p₂₃
    · intro p hp
      obtain ⟨hpT,hp'⟩ := Finset.mem_filter.mp (show p ∈ F q from hp)
      exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hpT, congrArg Prod.snd hp'⟩
    · intro p hp t ht heq
      have ht' := (Finset.mem_filter.mp (show t ∈ F q from ht)).2
      have hp' := (Finset.mem_filter.mp (show p ∈ F q from hp)).2
      have h₁ := congrArg (Prod.fst : Fin n₁ × Fin n₂ → Fin n₁) (hp'.trans ht'.symm)
      exact Prod.ext h₁ heq
  have hpart : T.card = ∑ q ∈ X, (F q).card := Finset.card_eq_sum_card_image _ _
  have ha : Z.card = ∑ i, (A i).card :=
    Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
  have hb : Y.card = ∑ j, (B j).card :=
    Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
  have hp : (∑ q : Fin n₁ × Fin n₂, (A q.1).card * (B q.2).card) = Z.card * Y.card := by
    rw [ha,hb, ← Finset.univ_product_univ, Finset.sum_product]
    simp only [← Finset.mul_sum, ← Finset.sum_mul]
  have hsq : (∑ q ∈ X, (F q).card ^ 2) ≤ Z.card * Y.card := by
    rw [← hp]
    calc
      _ ≤ ∑ q ∈ X, (A q.1).card * (B q.2).card :=
        Finset.sum_le_sum (fun q _ => by rw [pow_two]; exact Nat.mul_le_mul (hA q) (hB q))
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ X)
        (fun _ _ _ => Nat.zero_le _)
  have hC := Finset.sum_mul_sq_le_sq_mul_sq (R := ℕ) X (fun _ => 1) (fun q => (F q).card)
  have hC' : T.card ^ 2 ≤ X.card * (∑ q ∈ X, (F q).card ^ 2) := by
    simpa [hpart] using hC
  calc
    T.card ^ 2 ≤ X.card * (∑ q ∈ X, (F q).card ^ 2) := hC'
    _ ≤ X.card * (Z.card * Y.card) := Nat.mul_le_mul_left _ hsq
    _ = _ := by change X.card * (Z.card * Y.card) = X.card * Y.card * Z.card; ac_rfl

theorem target_bound : LoomisWhitney3dExponentBound 2 := by
  intro n₁ n₂ n₃ T _
  rw [Real.rpow_two]
  exact_mod_cast projections_bound n₁ n₂ n₃ T

private theorem fullCube_projections :
    let T : Finset (Fin 2 × Fin 2 × Fin 2) := Finset.univ
    T.card = 8 ∧
      (T.image (fun p => (p.1,p.2.1))).card = 4 ∧
      (T.image (fun p => (p.2.1,p.2.2))).card = 4 ∧
      (T.image (fun p => (p.1,p.2.2))).card = 4 := by
  decide +kernel

theorem coefficient_ceiling (C : ℝ) (h : LoomisWhitney3dExponentBound C) : C ≤ 2 := by
  let T : Finset (Fin 2 × Fin 2 × Fin 2) := Finset.univ
  have hT : T.Nonempty := ⟨(0,0,0), Finset.mem_univ _⟩
  have h' := h 2 2 2 T hT
  obtain ⟨h0,h1,h2,h3⟩ := fullCube_projections
  change T.card = 8 at h0
  change (T.image (fun p => (p.1,p.2.1))).card = 4 at h1
  change (T.image (fun p => (p.2.1,p.2.2))).card = 4 at h2
  change (T.image (fun p => (p.1,p.2.2))).card = 4 at h3
  rw [h0,h1,h2,h3] at h'
  apply (Real.rpow_le_rpow_left_iff (by norm_num : (1:ℝ) < 8)).1
  rw [Real.rpow_two]
  norm_num at h' ⊢
  exact h'

#print axioms coefficient_ceiling

#print axioms target_bound

end SharpBounds
