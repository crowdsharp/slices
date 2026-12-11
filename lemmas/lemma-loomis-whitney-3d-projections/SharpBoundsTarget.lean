/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_loomis_whitney_3d_projections/ -/

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.NormNum

open scoped Classical

namespace CrowdSharp.Lemmas

/-- 3D Discrete Loomis–Whitney Projection Inequality |S|² ≤ |π₁₂||π₂₃||π₁₃| (`lemma-loomis-whitney-3d-projections`): Complete 3D discrete Loomis–Whitney inequality bounding 3-way relational join sizes (Atserias–Grohe–Marx triangle bound). -/
def lemma_loomis_whitney_3d_projections_spec : Prop :=
  ∀ (n₁ n₂ n₃ : ℕ) (T : Finset (Fin n₁ × Fin n₂ × Fin n₃)),
    T.card ^ 2 ≤
      (T.image (fun p => (p.1, p.2.1))).card *
      (T.image (fun p => (p.2.1, p.2.2))).card *
      (T.image (fun p => (p.1, p.2.2))).card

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

theorem target_lemma : lemma_loomis_whitney_3d_projections_spec := projections_bound

#print axioms target_lemma

end CrowdSharp.Lemmas
