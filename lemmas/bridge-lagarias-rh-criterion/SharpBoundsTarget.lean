/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/bridge-lagarias-rh-criterion/ -/

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.NumberTheory.Harmonic.Bounds

namespace CrowdSharp.Lemmas

noncomputable def harmonicNum (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (k : ℝ)

/-- Lagarias bridge: for n ≥ 3, Robin's bound combined with H_n > log n + γ implies Lagarias's inequality. -/
def bridge_lagarias_rh_spec : Prop :=
  ∀ (gamma : ℝ) (n : ℕ), 3 ≤ n →
    Real.log (n : ℝ) + gamma ≤ harmonicNum n →
    Real.exp gamma * (n : ℝ) * Real.log (Real.log (n : ℝ)) ≤
      Real.exp (harmonicNum n) * Real.log (harmonicNum n)

theorem target_lemma : bridge_lagarias_rh_spec := by
  intro gamma n hn hH
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog : 1 ≤ Real.log (n : ℝ) := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos _) (Real.exp_one_lt_three.le.trans hn')
  have hlog0 : 0 < Real.log (n : ℝ) := by linarith
  have hh : Real.log (Real.log (n : ℝ)) ≤ Real.log (harmonicNum n) := by
    apply Real.log_le_log hlog0
    have h := log_le_harmonic_floor (n : ℝ) (Nat.cast_nonneg n)
    simpa [harmonicNum, harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, one_div] using h
  have he : Real.exp gamma * (n : ℝ) ≤ Real.exp (harmonicNum n) := by
    rw [← Real.exp_log (show (0 : ℝ) < n by linarith), ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  exact mul_le_mul he hh (Real.log_nonneg hlog) (Real.exp_pos _).le

#print axioms target_lemma

end CrowdSharp.Lemmas
