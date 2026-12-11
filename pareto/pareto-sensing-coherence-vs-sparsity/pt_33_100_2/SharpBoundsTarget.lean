import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ...
   Submit Proof:     POST /api/pareto/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/pareto/pareto-sensing-coherence-vs-sparsity/ -/



open scoped Classical

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification — Compressed-Sensing Dictionary Coherence μ vs. Guaranteed Uniquely Recoverable Sparsity s (`pareto-sensing-coherence-vs-sparsity`):
    2D pairwise coherence μ vs. uniquely identifiable sparsity s Pareto frontier over all unit-column dictionaries. -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  0 < x ∧ x < 1 ∧ 1 ≤ y ∧
  ∃ s : ℕ, 1 ≤ s ∧ (s : ℝ) ≤ y ∧
    ∀ (m p : ℕ) (D : Fin m → Fin p → ℝ) (u v : Fin p → ℝ),
      (∀ j : Fin p, ∑ i : Fin m, (D i j) ^ 2 = 1) →
      (∀ j k : Fin p, j ≠ k → |∑ i : Fin m, D i j * D i k| ≤ x) →
      ((Finset.univ.filter (fun j : Fin p => u j ≠ 0)).card ≤ s) →
      ((Finset.univ.filter (fun j : Fin p => v j ≠ 0)).card ≤ s) →
      (∀ i : Fin m, (∑ j : Fin p, D i j * u j) = (∑ j : Fin p, D i j * v j)) →
      u = v

private theorem coherenceSplit (m N s : ℕ) (μ : ℝ) (Φ : Fin m → Fin N → ℝ)
    (h : Fin N → ℝ) (S : Finset (Fin N))
    (hμ : 0 ≤ μ) (hsmall : (2 * (s : ℝ) - 1) * μ < 1) (hcard : S.card ≤ s)
    (hunit : ∀ j : Fin N, ∑ r : Fin m, (Φ r j) ^ 2 = 1)
    (hcoh : ∀ j k : Fin N, j ≠ k → |∑ r : Fin m, Φ r j * Φ r k| ≤ μ)
    (hzero : ∀ r : Fin m, ∑ j : Fin N, Φ r j * h j = 0)
    (hnonzero : ∃ j : Fin N, h j ≠ 0) :
    (∑ j ∈ S, |h j|) < ∑ j ∈ Finset.univ \ S, |h j| := by
  classical
  let G (j k : Fin N) := ∑ r : Fin m, Φ r j * Φ r k
  let T := ∑ k : Fin N, |h k|
  have hT : 0 < T := by
    obtain ⟨k, hk⟩ := hnonzero
    exact Finset.sum_pos' (fun _ _ => abs_nonneg _) ⟨k, Finset.mem_univ _, abs_pos.mpr hk⟩
  have hzeroG (j : Fin N) : ∑ k : Fin N, G j k * h k = 0 := by
    simp only [G, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro r _
    simp only [mul_assoc, ← Finset.mul_sum, hzero, mul_zero]
  have hpoint (j : Fin N) : (1 + μ) * |h j| ≤ μ * T := by
    let U := (Finset.univ : Finset (Fin N)).erase j
    have hd : G j j = 1 := by simpa only [G, pow_two] using hunit j
    have hs := Finset.sum_erase_add Finset.univ (fun k : Fin N => G j k * h k) (Finset.mem_univ j)
    rw [hd, one_mul, hzeroG] at hs
    have habs : |h j| = |∑ k ∈ U, G j k * h k| := by
      have hv : h j = -(∑ k ∈ U, G j k * h k) := by
        change (∑ k ∈ U, G j k * h k) + h j = 0 at hs
        linarith only [hs]
      rw [hv, abs_neg]
    have hoff : (∑ k ∈ U, |h k|) = T - |h j| := eq_sub_of_add_eq
      (Finset.sum_erase_add Finset.univ (fun k : Fin N => |h k|) (Finset.mem_univ j))
    have hbound : |h j| ≤ μ * (T - |h j|) := calc
      _ = |∑ k ∈ U, G j k * h k| := habs
      _ ≤ ∑ k ∈ U, |G j k * h k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ U, μ * |h k| := by
        apply Finset.sum_le_sum
        intro k hk
        rw [abs_mul]
        have hne : k ≠ j := (Finset.mem_erase.mp hk).1
        exact mul_le_mul_of_nonneg_right (hcoh j k hne.symm) (abs_nonneg _)
      _ = _ := by rw [← Finset.mul_sum, hoff]
    linarith only [hbound]
  have hS : (1 + μ) * (∑ j ∈ S, |h j|) ≤ (s : ℝ) * (μ * T) := calc
    _ = ∑ j ∈ S, (1 + μ) * |h j| := Finset.mul_sum _ _ _
    _ ≤ ∑ _j ∈ S, μ * T := Finset.sum_le_sum (fun j _ => hpoint j)
    _ = (S.card : ℝ) * (μ * T) := by simp only [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (mul_nonneg hμ hT.le)
  have hden : 0 < 1 + μ := by linarith only [hμ]
  have hstrict : (2 * (s : ℝ) * μ) * T < (1 + μ) * T :=
    mul_lt_mul_of_pos_right (by linarith only [hsmall]) hT
  have hh : 2 * (∑ j ∈ S, |h j|) < T := by
    apply (mul_lt_mul_iff_of_pos_left hden).mp
    linarith only [hstrict, hS]
  have hsum := Finset.sum_sdiff (f := fun j => |h j|) (Finset.subset_univ S)
  change (∑ j ∈ Finset.univ \ S, |h j|) + (∑ j ∈ S, |h j|) = T at hsum
  linarith only [hsum, hh]

private theorem strictL1 (N : ℕ) (x h : Fin N → ℝ) (S : Finset (Fin N))
    (hsupp : ∀ j : Fin N, j ∉ S → x j = 0)
    (hnull : (∑ j ∈ S, |h j|) < ∑ j ∈ Finset.univ \ S, |h j|) :
    (∑ j : Fin N, |x j|) < ∑ j : Fin N, |x j + h j| := by
  classical
  let U := (Finset.univ : Finset (Fin N)) \ S
  have hzero : (∑ j ∈ U, |x j|) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    rw [hsupp j (Finset.mem_sdiff.mp hj).2, abs_zero]
  have hrest : (∑ j ∈ U, |x j + h j|) = ∑ j ∈ U, |h j| := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [hsupp j (Finset.mem_sdiff.mp hj).2, zero_add]
  have hlocal : (∑ j ∈ S, |x j|) ≤ (∑ j ∈ S, |x j + h j|) + ∑ j ∈ S, |h j| := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro j _
    calc
      |x j| = |x j + h j - h j| := by rw [add_sub_cancel_right]
      _ ≤ |x j + h j| + |h j| := abs_sub _ _
  have hsX := Finset.sum_sdiff (f := fun j => |x j|) (Finset.subset_univ S)
  have hsC := Finset.sum_sdiff (f := fun j => |x j + h j|) (Finset.subset_univ S)
  change (∑ j ∈ U, |x j|) + (∑ j ∈ S, |x j|) = ∑ j : Fin N, |x j| at hsX
  change (∑ j ∈ U, |x j + h j|) + (∑ j ∈ S, |x j + h j|) = ∑ j : Fin N, |x j + h j| at hsC
  change (∑ j ∈ S, |h j|) < ∑ j ∈ U, |h j| at hnull
  rw [hzero] at hsX
  rw [hrest] at hsC
  linarith only [hnull, hlocal, hsX, hsC]

private theorem coherentStrictRecovery (m N s : ℕ) (μ : ℝ) (Φ : Fin m → Fin N → ℝ)
    (x y : Fin N → ℝ) (hμ : 0 ≤ μ) (hsmall : (2 * (s : ℝ) - 1) * μ < 1)
    (hunit : ∀ j : Fin N, ∑ r : Fin m, (Φ r j) ^ 2 = 1)
    (hcoh : ∀ j k : Fin N, j ≠ k → |∑ r : Fin m, Φ r j * Φ r k| ≤ μ)
    (hcard : (Finset.univ.filter (fun j : Fin N => x j ≠ 0)).card ≤ s)
    (heq : ∀ r : Fin m, (∑ j : Fin N, Φ r j * y j) = ∑ j : Fin N, Φ r j * x j)
    (hdiff : ∃ j : Fin N, y j ≠ x j) :
    (∑ j : Fin N, |x j|) < ∑ j : Fin N, |y j| := by
  classical
  let S := Finset.univ.filter (fun j : Fin N => x j ≠ 0)
  let h (j : Fin N) := y j - x j
  have hzero (r : Fin m) : ∑ j : Fin N, Φ r j * h j = 0 := by
    simp only [h, mul_sub, Finset.sum_sub_distrib, heq, sub_self]
  have hnonzero : ∃ j : Fin N, h j ≠ 0 := by
    obtain ⟨j, hj⟩ := hdiff
    exact ⟨j, sub_ne_zero.mpr hj⟩
  have hsupp (j : Fin N) (hj : j ∉ S) : x j = 0 := by
    by_contra hx
    exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)
  have hs := coherenceSplit m N s μ Φ h S hμ hsmall hcard hunit hcoh hzero hnonzero
  have hv := strictL1 N x h S hsupp hs
  have hrepl (j : Fin N) : x j + h j = y j := by
    simp only [h]
    ring
  simpa only [hrepl] using hv

theorem target_point : pareto_pred (33/100) (2) := by
  refine ⟨by norm_num, by norm_num, by norm_num, 2, by norm_num, by norm_num, ?_⟩
  intro m p D u v hunit hcoh hcu hcv heq
  by_contra huv
  have hd : ∃ j : Fin p, u j ≠ v j := by
    by_contra h
    apply huv
    funext j
    by_contra hj
    exact h ⟨j, hj⟩
  have hd' : ∃ j : Fin p, v j ≠ u j := by
    obtain ⟨j, hj⟩ := hd
    exact ⟨j, Ne.symm hj⟩
  have hμ : (0 : ℝ) ≤ 33 / 100 := by norm_num
  have hsmall : (2 * (2 : ℝ) - 1) * ((33 : ℝ) / 100) < 1 := by norm_num
  have h₁ := coherentStrictRecovery m p 2 (33 / 100) D u v hμ hsmall hunit hcoh hcu
    (fun i => (heq i).symm) hd'
  have h₂ := coherentStrictRecovery m p 2 (33 / 100) D v u hμ hsmall hunit hcoh hcv heq hd
  exact (not_lt_of_ge h₁.le) h₂

end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point
