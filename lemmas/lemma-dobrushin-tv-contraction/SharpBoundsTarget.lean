/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_dobrushin_tv_contraction/ -/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Dobrushin Signed-Measure Total-Variation Contraction Lemma (`lemma-dobrushin-tv-contraction`): Standalone Dobrushin contraction theorem for arbitrary finite-state time-inhomogeneous Markov transitions. -/
def lemma_dobrushin_tv_contraction_spec : Prop :=
  ∀ (n : ℕ) (P : Fin n → Fin n → ℝ) (μ ν : Fin n → ℝ) (α : ℝ),
    1 ≤ n → 0 ≤ α →
    (∀ i k : Fin n, ((1 / 2 : ℝ) * ∑ j : Fin n, |P i j - P k j|) ≤ α) →
    (∑ i : Fin n, μ i = ∑ i : Fin n, ν i) →
    ((1 / 2 : ℝ) * ∑ j : Fin n, |(∑ i : Fin n, μ i * P i j) - (∑ i : Fin n, ν i * P i j)|) ≤
      α * ((1 / 2 : ℝ) * ∑ i : Fin n, |μ i - ν i|)

theorem target_lemma : lemma_dobrushin_tv_contraction_spec := by
  intro n P μ ν α _ hα hp hm
  let d (i : Fin n) := μ i - ν i
  let a (i : Fin n) := max (d i) 0
  let b (i : Fin n) := max (-d i) 0
  let w : ℝ := ∑ i : Fin n, a i
  have ha (i : Fin n) : 0 ≤ a i := le_max_right _ _
  have hb (i : Fin n) : 0 ≤ b i := le_max_right _ _
  have hd (i : Fin n) : d i = a i - b i := by
    dsimp [a,b]
    by_cases h : 0 ≤ d i
    · rw [max_eq_left h, max_eq_right (by linarith : -d i ≤ 0), sub_zero]
    · rw [max_eq_right (by linarith : d i ≤ 0), max_eq_left (by linarith : 0 ≤ -d i)]
      ring
  have hadd (i : Fin n) : |d i| = a i + b i := by
    dsimp [a,b]
    by_cases h : 0 ≤ d i
    · rw [max_eq_left h, max_eq_right (by linarith : -d i ≤ 0), add_zero, abs_of_nonneg h]
    · have hh : d i ≤ 0 := by linarith
      rw [max_eq_right hh, max_eq_left (by linarith : 0 ≤ -d i), zero_add, abs_of_nonpos hh]
  have hzero : (∑ i : Fin n, d i) = 0 := by
    simp only [d, Finset.sum_sub_distrib, hm, sub_self]
  have hwb : (∑ i : Fin n, b i) = w := by
    have h : (∑ i : Fin n, d i) = (∑ i : Fin n, a i) - (∑ i : Fin n, b i) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun i _ => hd i)
    rw [hzero] at h
    change (0 : ℝ) = w - (∑ i : Fin n, b i) at h
    linarith
  have hw : 0 ≤ w := Finset.sum_nonneg (fun i _ => ha i)
  have habs : (∑ i : Fin n, |d i|) = 2 * w := by
    simp only [hadd, Finset.sum_add_distrib, hwb]
    change w + w = 2 * w
    ring
  simp only [← Finset.sum_sub_distrib, ← sub_mul]
  change (1 / 2 : ℝ) * (∑ j : Fin n, |∑ i : Fin n, d i * P i j|) ≤
    α * ((1/2 : ℝ) * (∑ i : Fin n, |d i|))
  rw [habs]
  by_cases hz : w = 0
  · have hai (i : Fin n) : a i = 0 :=
      le_antisymm ((Finset.single_le_sum (fun j _ => ha j) (Finset.mem_univ i)).trans_eq hz) (ha i)
    have hbi (i : Fin n) : b i = 0 :=
      le_antisymm ((Finset.single_le_sum (fun j _ => hb j) (Finset.mem_univ i)).trans_eq (hwb.trans hz)) (hb i)
    have hdi (i : Fin n) : d i = 0 := by rw [hd, hai, hbi, sub_self]
    simp [hdi, hz]
  · have hwp : 0 < w := lt_of_le_of_ne hw (Ne.symm hz)
    have hpairs (j : Fin n) :
        (∑ i : Fin n, ∑ k : Fin n, (a i * b k) * (P i j - P k j)) =
          w * (∑ i : Fin n, d i * P i j) := by
      have h₁ : (∑ i : Fin n, ∑ k : Fin n, (a i * b k) * P i j) =
          w * (∑ i : Fin n, a i * P i j) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        have ht : (∑ k : Fin n, (a i * b k) * P i j) = (a i * P i j) * (∑ k : Fin n, b k) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun k _ => by ring)
        rw [ht, hwb, mul_comm]
      have h₂ : (∑ i : Fin n, ∑ k : Fin n, (a i * b k) * P k j) =
          w * (∑ k : Fin n, b k * P k j) := by
        rw [Finset.sum_comm, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k hk
        change (∑ i : Fin n, (a i * b k) * P k j) =
          (∑ i : Fin n, a i) * (b k * P k j)
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl (fun i _ => by ring)
      simp only [mul_sub, Finset.sum_sub_distrib, h₁, h₂, hd, sub_mul]
    have hpoint (j : Fin n) :
        w * |∑ i : Fin n, d i * P i j| ≤
          ∑ i : Fin n, ∑ k : Fin n, (a i * b k) * |P i j - P k j| := by
      calc
        _ = |∑ i : Fin n, ∑ k : Fin n, (a i * b k) * (P i j - P k j)| := by
          rw [hpairs, abs_mul, abs_of_nonneg hw]
        _ ≤ ∑ i : Fin n, |∑ k : Fin n, (a i * b k) * (P i j - P k j)| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ _ := by
          apply Finset.sum_le_sum
          intro i hi
          simpa only [abs_mul, abs_of_nonneg (mul_nonneg (ha i) (hb _))] using
            (Finset.abs_sum_le_sum_abs (fun k : Fin n => (a i * b k) * (P i j - P k j)) Finset.univ)
    have hc : w * (∑ j : Fin n, |∑ i : Fin n, d i * P i j|) ≤
        w * ((2 * α) * w) := by
      calc
        _ = ∑ j : Fin n, w * |∑ i : Fin n, d i * P i j| := Finset.mul_sum _ _ _
        _ ≤ ∑ j : Fin n, ∑ i : Fin n, ∑ k : Fin n, (a i * b k) * |P i j - P k j| :=
          Finset.sum_le_sum (fun j _ => hpoint j)
        _ = ∑ i : Fin n, ∑ k : Fin n, (a i * b k) * (∑ j : Fin n, |P i j - P k j|) := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro i hi
          rw [Finset.sum_comm]
          simp only [Finset.mul_sum]
        _ ≤ ∑ i : Fin n, ∑ k : Fin n, (a i * b k) * (2 * α) := by
          apply Finset.sum_le_sum
          intro i hi
          apply Finset.sum_le_sum
          intro k hk
          exact mul_le_mul_of_nonneg_left (by linarith only [hp i k]) (mul_nonneg (ha i) (hb k))
        _ = _ := by
          simp only [← mul_assoc, ← Finset.sum_mul, ← Finset.mul_sum, hwb]
          change w * w * 2 * α = _
          ring
    have hfinal := le_of_mul_le_mul_left hc hwp
    linarith only [hfinal]

#print axioms target_lemma

end CrowdSharp.Lemmas
