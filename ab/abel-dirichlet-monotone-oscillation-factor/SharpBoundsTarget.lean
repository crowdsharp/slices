/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_prop (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_prop (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under ab/abel-dirichlet-monotone-oscillation-factor/ (exclude .lake/) -/

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped Classical

namespace SharpBounds

/-- Classical ∀n Capstone Constant — Sharp Abel–Dirichlet Bounded Partial-Sum Factor (|∑_{k=0}^n a_k b_k| ≤ C · M · b₀, Exact C = 1) (`abel-dirichlet-monotone-oscillation-factor`):
    Sharp prefactor C = 1 in Abel's bounded-partial-sum inequality for nonnegative nonincreasing weights. -/
def target_prop (C : ℝ) : Prop :=
  ∀ (n : ℕ) (A b : ℕ → ℝ) (M : ℝ),
    0 ≤ M → (∀ k ≤ n, |A k| ≤ M) → (∀ k < n, b (k + 1) ≤ b k) → 0 ≤ b n →
    |A n * b n + ∑ k ∈ Finset.range n, A k * (b k - b (k + 1))| ≤ C * M * b 0

private theorem abel_weight_bound
    (n : ℕ) (A b : ℕ → ℝ) (M : ℝ) (_ : 0 ≤ M) (hA : ∀ k ≤ n, |A k| ≤ M)
    (hb : ∀ k < n, b (k+1) ≤ b k) (hbn : 0 ≤ b n) :
    |A n*b n + ∑ k ∈ Finset.range n, A k*(b k-b (k+1))| ≤ M*b 0 := by
  have hsum (j : ℕ) : (∑ k ∈ Finset.range j, (b k-b (k+1))) = b 0-b j := by
    induction j with
    | zero => simp
    | succ j ih => rw [Finset.sum_range_succ, ih]; ring
  have hlast : |A n*b n| ≤ M*b n := by
    rw [abs_mul, abs_of_nonneg hbn]
    exact mul_le_mul_of_nonneg_right (hA n le_rfl) hbn
  have hterm (k : ℕ) (hk : k ∈ Finset.range n) :
      |A k*(b k-b (k+1))| ≤ M*(b k-b (k+1)) := by
    have hn := Finset.mem_range.mp hk
    have hpos := sub_nonneg.mpr (hb k hn)
    rw [abs_mul, abs_of_nonneg hpos]
    exact mul_le_mul_of_nonneg_right (hA k hn.le) hpos
  calc
    _ ≤ |A n*b n| + |∑ k ∈ Finset.range n, A k*(b k-b (k+1))| := abs_add_le _ _
    _ ≤ M*b n + ∑ k ∈ Finset.range n, |A k*(b k-b (k+1))| :=
      add_le_add hlast (Finset.abs_sum_le_sum_abs _ _)
    _ ≤ M*b n + ∑ k ∈ Finset.range n, M*(b k-b (k+1)) :=
      add_le_add le_rfl (Finset.sum_le_sum hterm)
    _ = _ := by rw [← Finset.mul_sum, hsum]; ring

theorem target_bound : target_prop 1 := by
  intro n A b M hM hA hb hbn
  simpa only [one_mul] using abel_weight_bound n A b M hM hA hb hbn

end SharpBounds



#print axioms SharpBounds.target_bound
