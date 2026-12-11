/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.YaoUnstructuredSearchQueryFractionBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : YaoUnstructuredSearchQueryFractionBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ya/yao-unstructured-search-query-fraction/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Randomized Unstructured Point-Search Expected Query Lower Fraction ((n + 1)/(2n) > 1/2) (`yao-unstructured-search-query-fraction`):
    Exact constant C = 1/2 in worst-case expected query complexity >= C * (n + 1) of randomized unstructured search. -/
def YaoUnstructuredSearchQueryFractionBound (C : ℝ) : Prop :=
  ∀ (A n : ℕ) (pos : Fin A → Fin n → Fin n) (p : Fin A → ℝ),
    1 ≤ A → 1 ≤ n →
    (∀ a : Fin A, Function.Bijective (pos a)) →
    (∀ a : Fin A, 0 ≤ p a) → (∑ a : Fin A, p a = 1) →
    ∃ x : Fin n, C * ((n : ℝ) + 1) ≤ ∑ a : Fin A, p a * (((pos a x).val : ℝ) + 1)

private theorem positionTotal (n : ℕ) :
    (∑ x : Fin n, ((x.val : ℝ) + 1)) = (n : ℝ) * ((n : ℝ) + 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.cast_succ]
    rw [ih]
    ring

theorem target_bound : YaoUnstructuredSearchQueryFractionBound (1 / 2) := by
  intro A n pos p _ hn hbij _ hp
  let v (x : Fin n) := ∑ a, p a * (((pos a x).val : ℝ) + 1)
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨x, _, hx⟩ := Finset.exists_max_image Finset.univ v hne
  have hpos : ∀ a, (∑ y, (((pos a y).val : ℝ) + 1)) = (n : ℝ) * ((n : ℝ) + 1) / 2 := by
    intro a
    rw [← positionTotal]
    exact Fintype.sum_equiv (Equiv.ofBijective (pos a) (hbij a))
      (fun y => ((pos a y).val : ℝ) + 1) (fun y => (y.val : ℝ) + 1) (fun _ => rfl)
  have havg : (∑ y, v y) = (n : ℝ) * ((n : ℝ) + 1) / 2 := by
    dsimp only [v]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hpos]
    rw [← Finset.sum_mul, hp, one_mul]
  have h := Finset.sum_le_sum (s := Finset.univ) (fun y _ => hx y (Finset.mem_univ y))
  rw [havg] at h
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  refine ⟨x, ?_⟩
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  apply le_of_mul_le_mul_left _ hn'
  linarith only [h]

theorem coefficient_ceiling (C : ℝ) (h : YaoUnstructuredSearchQueryFractionBound C) : C ≤ 1 / 2 := by
  obtain ⟨x, hx⟩ := h 1 1 (fun _ y => y) (fun _ => 1) le_rfl le_rfl (fun _ => Function.bijective_id)
    (fun _ => zero_le_one) (by simp)
  have hx₀ : x.val = 0 := by omega
  norm_num [hx₀] at hx
  linarith

#print axioms coefficient_ceiling

#print axioms target_bound

end SharpBounds
