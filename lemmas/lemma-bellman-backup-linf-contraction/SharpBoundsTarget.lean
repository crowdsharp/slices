/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_bellman_backup_linf_contraction/ -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Bellman Optimality Backup γ-Contraction in Supremum Norm (`lemma-bellman-backup-linf-contraction`): Combines stochastic expectation nonexpansiveness with subadditivity of finite maxima to prove ‖TU − TW‖_∞ ≤ γ ‖U − W‖_∞. -/
def lemma_bellman_backup_linf_contraction_spec : Prop :=
  ∀ (S A : ℕ) (γ D : ℝ) (R : Fin S → Fin A → ℝ) (P : Fin S → Fin A → Fin S → ℝ)
    (U W TU TW : Fin S → ℝ),
    1 ≤ S → 1 ≤ A → 0 ≤ γ → 0 ≤ D →
    (∀ s a, (∀ s', 0 ≤ P s a s') ∧ (∑ s', P s a s' = 1)) →
    (∀ s', |U s' - W s'| ≤ D) →
    (∀ s, (∀ a, R s a + γ * (∑ s', P s a s' * U s') ≤ TU s) ∧ (∃ a, TU s = R s a + γ * (∑ s', P s a s' * U s'))) →
    (∀ s, (∀ a, R s a + γ * (∑ s', P s a s' * W s') ≤ TW s) ∧ (∃ a, TW s = R s a + γ * (∑ s', P s a s' * W s'))) →
    ∀ s : Fin S, |TU s - TW s| ≤ γ * D

private theorem maxLip {A : ℕ} (f g : Fin A → ℝ) (mf mg D : ℝ)
    (hDiff : ∀ a, |f a - g a| ≤ D)
    (hf : ∀ a, f a ≤ mf) (hf' : ∃ a, mf = f a)
    (hg : ∀ a, g a ≤ mg) (hg' : ∃ a, mg = g a) : |mf-mg| ≤ D := by
  obtain ⟨a, ha⟩ := hf'
  obtain ⟨b, hb⟩ := hg'
  refine abs_le.mpr ⟨?_, ?_⟩
  · have h₀ := (abs_le.mp (hDiff b)).1
    linarith [hf b]
  · have h₁ := (abs_le.mp (hDiff a)).2
    linarith [hg a]

private theorem expectLip {S : ℕ} (p U W : Fin S → ℝ) (D : ℝ)
    (hp : ∀ s, 0 ≤ p s) (hs : ∑ s, p s = 1)
    (hD : ∀ s, |U s - W s| ≤ D) :
    |(∑ s, p s * U s) - (∑ s, p s * W s)| ≤ D := by
  rw [← Finset.sum_sub_distrib]
  simp_rw [← mul_sub]
  calc
    _ ≤ ∑ s, |p s * (U s-W s)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ s, p s * D := Finset.sum_le_sum (fun s _ => by
      rw [abs_mul, abs_of_nonneg (hp s)]
      exact mul_le_mul_of_nonneg_left (hD s) (hp s))
    _ = D := by rw [← Finset.sum_mul, hs, one_mul]

theorem target_lemma : lemma_bellman_backup_linf_contraction_spec := by
  intro S A γ D R P U W TU TW _ _ hγ _ hP hD hU hW s
  apply maxLip
    (fun a => R s a + γ * ∑ s', P s a s' * U s')
    (fun a => R s a + γ * ∑ s', P s a s' * W s') (TU s) (TW s) (γ*D)
  · intro a
    have h := expectLip (P s a) U W D (hP s a).1 (hP s a).2 hD
    have he : (R s a + γ * ∑ j, P s a j * U j) - (R s a + γ * ∑ j, P s a j * W j) =
        γ * ((∑ j, P s a j * U j) - (∑ j, P s a j * W j)) := by ring
    rw [he, abs_mul, abs_of_nonneg hγ]
    exact mul_le_mul_of_nonneg_left h hγ
  · exact (hU s).1
  · exact (hU s).2
  · exact (hW s).1
  · exact (hW s).2

#print axioms target_lemma

end CrowdSharp.Lemmas
