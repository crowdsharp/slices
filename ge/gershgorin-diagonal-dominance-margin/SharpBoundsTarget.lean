/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.GershgorinDiagonalDominanceMarginBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : GershgorinDiagonalDominanceMarginBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ge/gershgorin-diagonal-dominance-margin/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Levy–Desplanques Strict Diagonal Dominance Nonsingularity Threshold (`gershgorin-diagonal-dominance-margin`):
    Sharp diagonal-dominance nonsingularity threshold C = 1 (Levy–Desplanques theorem). -/
def GershgorinDiagonalDominanceMarginBound (C : ℝ) : Prop :=
  ∀ (n : ℕ) (A : Fin n → Fin n → ℝ) (v : Fin n → ℝ),
    (∀ i : Fin n, C * (∑ j ∈ Finset.univ.erase i, |A i j|) < |A i i|) →
    (∀ i : Fin n, ∑ j : Fin n, A i j * v j = 0) →
    ∀ i : Fin n, v i = 0

private theorem disk {n : ℕ} (A : Fin n → Fin n → ℝ) (v : Fin n → ℝ) (lam : ℝ)
    (hn : ∃ i, v i ≠ 0) (he : ∀ i, (∑ j : Fin n, A i j * v j) = lam * v i) :
    ∃ i : Fin n, |lam - A i i| ≤ ∑ j ∈ Finset.univ.erase i, |A i j| := by
  obtain ⟨j, hj⟩ := hn
  have hnonempty : (Finset.univ : Finset (Fin n)).Nonempty := ⟨j, Finset.mem_univ _⟩
  obtain ⟨i, hi, hm⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin n)) (fun k => |v k|) hnonempty
  have hv : 0 < |v i| := (abs_pos.mpr hj).trans_le (hm j (Finset.mem_univ _))
  have hs (k : Fin n) : |v k| ≤ |v i| := hm k (Finset.mem_univ _)
  have heq : (lam - A i i) * v i = ∑ k ∈ Finset.univ.erase i, A i k * v k := by
    rw [sub_mul, ← he i]
    have h := Finset.sum_erase_add (s := (Finset.univ : Finset (Fin n))) (f := fun k => A i k * v k) hi
    linarith
  refine ⟨i, le_of_mul_le_mul_right ?_ hv⟩
  calc
    |lam - A i i| * |v i| = |∑ k ∈ Finset.univ.erase i, A i k * v k| := by rw [← abs_mul, heq]
    _ ≤ ∑ k ∈ Finset.univ.erase i, |A i k * v k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.univ.erase i, |A i k| * |v i| := by
      apply Finset.sum_le_sum
      intro k hk
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hs k) (abs_nonneg _)
    _ = _ := by rw [Finset.sum_mul]

theorem target_bound : GershgorinDiagonalDominanceMarginBound 1 := by
  intro n A v hd hz i
  by_contra h
  obtain ⟨k, hk⟩ := disk A v 0 ⟨i, h⟩ (by intro j; simpa using hz j)
  simp only [zero_sub, abs_neg] at hk
  exact (not_lt_of_ge hk) (by simpa using hd k)

theorem coefficient_floor (C : ℝ) (h : GershgorinDiagonalDominanceMarginBound C) : 1 ≤ C := by
  by_contra! hc
  have hu (i : Fin 2) : C * (∑ j ∈ Finset.univ.erase i, |(1 : ℝ)|) < |(1 : ℝ)| := by
    simp only [abs_one, Finset.sum_const, nsmul_eq_mul, mul_one,
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    norm_num
    exact hc
  let v : Fin 2 → ℝ := fun i => if i = 0 then 1 else -1
  have hz (i : Fin 2) : (∑ j : Fin 2, (1 : ℝ) * v j) = 0 := by norm_num [Fin.sum_univ_two, v]
  have hv := h 2 (fun _ _ => 1) v hu hz 0
  norm_num [v] at hv

#print axioms coefficient_floor

#print axioms target_bound

end SharpBounds
