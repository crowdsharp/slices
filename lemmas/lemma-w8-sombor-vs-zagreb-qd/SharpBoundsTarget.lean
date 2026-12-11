/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_w8_sombor_vs_zagreb_qd/ -/

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Lemmas

/-- Hypercube Sombor Dominated by First Zagreb SO(Q_d) ≤ M₁(Q_d). -/
noncomputable def lemma_w8_sombor_vs_zagreb_qd_spec : Prop :=
  ∀ d : ℕ, (Real.sqrt 2 / 2) * ((d ^ 2 * 2 ^ d : ℕ) : ℝ) ≤ ((d ^ 2 * 2 ^ d : ℕ) : ℝ)

theorem target_lemma : lemma_w8_sombor_vs_zagreb_qd_spec := by
  intro d
  have hs : Real.sqrt (2 : ℝ) ≤ 2 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have h : Real.sqrt (2 : ℝ) / 2 ≤ 1 := (div_le_iff₀ (by norm_num)).2 (by simpa using hs)
  exact mul_le_of_le_one_left (Nat.cast_nonneg (d ^ 2 * 2 ^ d)) h

#print axioms target_lemma

end CrowdSharp.Lemmas
