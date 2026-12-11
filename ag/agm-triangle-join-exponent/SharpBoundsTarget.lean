/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.AgmTriangleJoinExponentBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : AgmTriangleJoinExponentBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ag/agm-triangle-join-exponent/ (exclude .lake/) -/

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Atserias–Grohe–Marx 3-Way Triangle Join Exponent |R₁₂ ⋈ R₂₃ ⋈ R₁₃| ≤ M^C (`agm-triangle-join-exponent`):
    Sharp worst-case optimal triangle-join exponent 3/2 (Atserias–Grohe–Marx bound). -/
def AgmTriangleJoinExponentBound (C : ℝ) : Prop :=
  ∀ (n M : ℕ) (R₁₂ R₂₃ R₁₃ : Finset (Fin n × Fin n)),
    1 ≤ M → R₁₂.card ≤ M → R₂₃.card ≤ M → R₁₃.card ≤ M →
    ((((Finset.univ : Finset (Fin n × Fin n × Fin n)).filter
      (fun p => (p.1, p.2.1) ∈ R₁₂ ∧ (p.2.1, p.2.2) ∈ R₂₃ ∧ (p.1, p.2.2) ∈ R₁₃)).card : ℝ)) ≤
      ((M : ℝ) ^ C)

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

theorem target_bound : AgmTriangleJoinExponentBound (3/2) := by
  intro n M R₁₂ R₂₃ R₁₃ hM h₁₂ h₂₃ h₁₃
  let T := (Finset.univ : Finset (Fin n × Fin n × Fin n)).filter
    (fun p => (p.1,p.2.1) ∈ R₁₂ ∧ (p.2.1,p.2.2) ∈ R₂₃ ∧ (p.1,p.2.2) ∈ R₁₃)
  change (T.card:ℝ) ≤ _
  have a : (T.image (fun p => (p.1,p.2.1))).card ≤ M :=
    (Finset.card_le_card (fun _ h => by
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp h
      exact (Finset.mem_filter.mp hp).2.1)).trans h₁₂
  have b : (T.image (fun p => (p.2.1,p.2.2))).card ≤ M :=
    (Finset.card_le_card (fun _ h => by
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp h
      exact (Finset.mem_filter.mp hp).2.2.1)).trans h₂₃
  have c : (T.image (fun p => (p.1,p.2.2))).card ≤ M :=
    (Finset.card_le_card (fun _ h => by
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp h
      exact (Finset.mem_filter.mp hp).2.2.2)).trans h₁₃
  have hN : T.card ^ 2 ≤ M ^ 3 :=
    (projections_bound n n n T).trans (by
      simpa only [pow_succ, pow_zero, one_mul] using Nat.mul_le_mul (Nat.mul_le_mul a b) c)
  have hR : (T.card:ℝ)^2 ≤ (M:ℝ)^3 := by exact_mod_cast hN
  have eqPow : ((M:ℝ)^((3:ℝ)/2))^2 = (M:ℝ)^3 := by
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg M)]
    norm_num [Real.rpow_natCast]
  rw [← eqPow] at hR
  exact le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (by positivity) hR

theorem coefficient_floor (C : ℝ) (h : AgmTriangleJoinExponentBound C) : (3/2:ℝ) ≤ C := by
  let R : Finset (Fin 2 × Fin 2) := Finset.univ
  have hR : R.card ≤ 4 := by decide +kernel
  have h' := h 2 4 R R R (by decide) hR hR hR
  have hT : ((Finset.univ : Finset (Fin 2 × Fin 2 × Fin 2)).filter
      (fun p => (p.1,p.2.1) ∈ R ∧ (p.2.1,p.2.2) ∈ R ∧ (p.1,p.2.2) ∈ R)).card = 8 := by
    decide +kernel
  rw [hT] at h'
  have he : (4:ℝ)^((3:ℝ)/2) = 8 := by
    rw [show (4:ℝ) = (2:ℝ)^(2:ℝ) by norm_num [Real.rpow_two],
      ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
    norm_num [← Real.rpow_natCast]
  apply (Real.rpow_le_rpow_left_iff (by norm_num : (1:ℝ) < 4)).1
  rw [he]
  exact_mod_cast h'

#print axioms coefficient_floor

#print axioms target_bound

end SharpBounds
