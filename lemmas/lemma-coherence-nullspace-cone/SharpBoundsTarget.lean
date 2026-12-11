import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_coherence_nullspace_cone/ -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Donoho–Elad Nullspace Property from Mutual Coherence ((2s − 1)μ < 1) (`lemma-coherence-nullspace-cone`): Standalone strict L₁ nullspace-property lemma certifying every nonzero kernel vector is strictly concentrated outside S. -/
def lemma_coherence_nullspace_cone_spec : Prop :=
  ∀ (m N s : ℕ) (μ : ℝ) (Φ : Fin m → Fin N → ℝ) (h : Fin N → ℝ) (S : Finset (Fin N)),
    1 ≤ s → 0 ≤ μ → (2 * (s : ℝ) - 1) * μ < 1 → S.card ≤ s →
    (∀ j : Fin N, ∑ r : Fin m, (Φ r j) ^ 2 = 1) →
    (∀ j k : Fin N, j ≠ k → |∑ r : Fin m, Φ r j * Φ r k| ≤ μ) →
    (∀ r : Fin m, ∑ j : Fin N, Φ r j * h j = 0) →
    (∃ j : Fin N, h j ≠ 0) →
    (∑ j ∈ S, |h j|) < (∑ j ∈ Finset.univ \ S, |h j|)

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

theorem target_lemma : lemma_coherence_nullspace_cone_spec := by
  intro m N s μ Φ h S _ hμ hsmall hcard hunit hcoh hzero hnonzero
  exact coherenceSplit m N s μ Φ h S hμ hsmall hcard hunit hcoh hzero hnonzero

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
