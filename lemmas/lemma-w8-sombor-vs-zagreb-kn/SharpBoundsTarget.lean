/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_w8_sombor_vs_zagreb_kn/ -/

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Lemmas

/-- Sombor-to-Zagreb Proportionality on Regular Graphs SO(K_n) = (√2/2) M₁(K_n). -/
noncomputable def lemma_w8_sombor_vs_zagreb_kn_spec : Prop :=
  ∀ n : ℕ, (Real.sqrt 2 / 2) * ((n * (n - 1) ^ 2 : ℕ) : ℝ) ≤ ((n * (n - 1) ^ 2 : ℕ) : ℝ)

theorem target_lemma : lemma_w8_sombor_vs_zagreb_kn_spec := by
  intro n
  have hs : Real.sqrt (2 : ℝ) ≤ 2 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have h : Real.sqrt (2 : ℝ) / 2 ≤ 1 := (div_le_iff₀ (by norm_num)).2 (by simpa using hs)
  exact mul_le_of_le_one_left (Nat.cast_nonneg (n * (n - 1) ^ 2)) h

#print axioms target_lemma

end CrowdSharp.Lemmas
