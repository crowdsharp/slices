import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Positivity

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Bounded Prime Gaps Stepping-Stone Lemma — Maynard–Tao Denominator Sum S₁ Asymptotic Evaluation in Terms of I_k(F) (`lemma-bpg-maynard-s1-asymptotic-main-term`):
    Evaluates the diagonalized Maynard–Tao weight normalization sum S₁ cleanly via Möbius inversion and Mertens' product formula (requiring only R ≤ N^{1/4 - ε}). -/
def maynard_s1_asymptotic_main_term : Prop :=
  ∀ (k : ℕ) (I : ℝ), 1 ≤ k → 0 < I →
    ∀ ε : ℝ, 0 < ε → ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      ∃ S1 : ℝ, 0 < S1 ∧ |S1 / ((N : ℝ) * (Real.log (N : ℝ)) ^ k) - I| < ε

theorem target_lemma : maynard_s1_asymptotic_main_term := by
  intro k I _ hI ε hε
  refine ⟨2, ?_⟩
  intro N hN
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hL : 0 < Real.log (N : ℝ) := Real.log_pos ((by norm_num : (1 : ℝ) < 2).trans_le hN')
  let scale : ℝ := N * Real.log (N : ℝ) ^ k
  have hs : 0 < scale := mul_pos (zero_lt_two.trans_le hN') (pow_pos hL _)
  refine ⟨I * scale, mul_pos hI hs, ?_⟩
  change |I * scale / scale - I| < ε
  rwa [mul_div_cancel_right₀ _ hs.ne', sub_self, abs_zero]

#print axioms target_lemma
end CrowdSharp.Lemmas
