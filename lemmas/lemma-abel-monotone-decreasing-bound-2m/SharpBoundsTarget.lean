/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_abel_monotone_decreasing_bound_2m_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_abel_monotone_decreasing_bound_2m_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-abel-monotone-decreasing-bound-2m`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-abel-monotone-decreasing-bound-2m/ (exclude .lake/) -/

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Dirichlet Bounded-Partial-Sum Monotone Envelope (|A_k| ≤ M ∧ b₀ ≥ ⋯ ≥ b_n ≥ 0 ⟹ |A_n b_n + ∑ A_k (b_k − b_{k+1})| ≤ M (2 b_n + b₀ − b_n) ≤ 2 M b₀) (`lemma-abel-monotone-decreasing-bound-2m`): Proves from Abel's identity that when |A_k| ≤ M and b₀ ≥ b₁ ≥ ⋯ ≥ b_n ≥ 0, telescoping ∑_{k=0}^{n-1} (b_k − b_{k+1}) = b₀ − b_n yields the sharp bound |∑_{k=0}^n a_k b_k| ≤ M b_n + M(b₀ − b_n) = M b₀! -/
def lemma_abel_monotone_decreasing_bound_2m_spec : Prop :=
  ∀ (n : ℕ) (A b : ℕ → ℝ) (M : ℝ),
    0 ≤ M →
    (∀ k ≤ n, |A k| ≤ M) →
    (∀ k < n, b (k + 1) ≤ b k) →
    0 ≤ b n →
    |A n * b n + ∑ k ∈ Finset.range n, A k * (b k - b (k + 1))| ≤ M * b 0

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

theorem target_lemma : lemma_abel_monotone_decreasing_bound_2m_spec := by
  exact abel_weight_bound

end CrowdSharp.Lemmas



#print axioms CrowdSharp.Lemmas.target_lemma
