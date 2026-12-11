/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.Degree1BoundedPolyInfluenceExpBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : Degree1BoundedPolyInfluenceExpBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/de/degree1-bounded-poly-influence-exp/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Fin

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Degree-1 Bounded Hypercube Linear Form Dimension-Free Influence Factor (max a_i² ≥ C · (∑ a_i²)²) (`degree1-bounded-poly-influence-exp`):
    Exact sharp dimension-free constant C = 1 in max_i a_i^2 >= C * (sum_i a_i^2)^2 for bounded linear forms on the Boolean cube. -/
def Degree1BoundedPolyInfluenceExpBound (C : ℝ) : Prop :=
  ∀ (n : ℕ) (a : Fin n → ℝ),
    1 ≤ n →
    (∀ x : Fin n → Bool, |∑ i : Fin n, a i * (if x i then (1 : ℝ) else -1)| ≤ 1) →
    ∃ i : Fin n, C * ((∑ j : Fin n, (a j) ^ 2) ^ 2) ≤ (a i) ^ 2

private theorem linearInfluence (n : ℕ) (a : Fin n → ℝ) (hn : 1 ≤ n)
    (hbound : ∀ x : Fin n → Bool, |∑ i, a i*(if x i then (1:ℝ) else -1)| ≤ 1) :
    ∃ i : Fin n, ((∑ j, (a j)^2)^2) ≤ (a i)^2 := by
  let x (i : Fin n) : Bool := decide (0 ≤ a i)
  have hval (i : Fin n) : a i*(if x i then (1:ℝ) else -1) = |a i| := by
    by_cases hi : 0 ≤ a i
    · simp [x, hi, abs_of_nonneg hi]
    · simp [x, hi, abs_of_neg (lt_of_not_ge hi)]
  have hsum := hbound x
  simp_rw [hval] at hsum
  rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)] at hsum
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun j => |a j|) hne
  have hpt (j : Fin n) : (a j)^2 ≤ |a i| * |a j| := by
    calc
      _ = |a j| * |a j| := by rw [← pow_two, sq_abs]
      _ ≤ _ := mul_le_mul_of_nonneg_right (hi j (Finset.mem_univ j)) (abs_nonneg _)
  have hb : (∑ j, (a j)^2) ≤ |a i| := by
    calc
      _ ≤ ∑ j, |a i| * |a j| := Finset.sum_le_sum (fun j _ => hpt j)
      _ = |a i| * ∑ j, |a j| := (Finset.mul_sum _ _ _).symm
      _ ≤ _ := mul_le_of_le_one_right (abs_nonneg _) hsum
  exact ⟨i, (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => sq_nonneg _) hb 2).trans_eq (sq_abs _)⟩

theorem target_bound : Degree1BoundedPolyInfluenceExpBound 1 := by
  intro n a hn h
  simpa only [one_mul] using linearInfluence n a hn h

theorem coefficient_ceiling (C : ℝ) (h : Degree1BoundedPolyInfluenceExpBound C) : C ≤ 1 := by
  obtain ⟨i, hi⟩ := h 1 (fun _ => 1) (by decide) (by
    intro x
    simp only [Fin.sum_univ_one, one_mul]
    split <;> norm_num)
  simpa [Fin.sum_univ_one] using hi

#print axioms coefficient_ceiling

#print axioms target_bound

end SharpBounds
