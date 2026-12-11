/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/lemma-deligne-ramanujan-petersson/ -/

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Nat.Prime.Basic

namespace CrowdSharp.Lemmas

/-- Multiplicative Satake-parameter consequence: |a_p| ≤ 2 p^{(k-1)/2} implies |a_{p^m}| ≤ (m+1) p^{m(k-1)/2}. -/
def deligne_satake_power_spec : Prop :=
  ∀ (p k m : ℕ) (θ : ℝ),
    Nat.Prime p → 2 ≤ k →
    |((Real.sin ((m + 1 : ℕ) * θ)) / Real.sin θ)| ≤ (m + 1 : ℕ) →
    |((Real.sin ((m + 1 : ℕ) * θ)) / Real.sin θ) * ((p : ℝ) ^ (((m : ℝ) * ((k - 1 : ℕ) : ℝ)) / 2))| ≤
      ((m + 1 : ℕ) : ℝ) * ((p : ℝ) ^ (((m : ℝ) * ((k - 1 : ℕ) : ℝ)) / 2))

theorem target_lemma : deligne_satake_power_spec := by
  intro p k m θ hp _ h
  have hbase : 0 ≤ (p : ℝ) ^ (((m : ℝ) * ((k - 1 : ℕ) : ℝ)) / 2) :=
    Real.rpow_nonneg (Nat.cast_nonneg p) _
  rw [abs_mul, abs_of_nonneg hbase]
  exact mul_le_mul_of_nonneg_right h hbase

#print axioms target_lemma

end CrowdSharp.Lemmas
