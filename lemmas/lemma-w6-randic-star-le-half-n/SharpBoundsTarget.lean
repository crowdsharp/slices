/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_w6_randic_star_le_half_n/ -/

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Lemmas

/-- Star Randić Index Upper Bound √n ≤ (n+1)/2. -/
noncomputable def lemma_w6_randic_star_le_half_n_spec : Prop :=
  ∀ n : ℕ, Real.sqrt (n : ℝ) ≤ ((n : ℝ) + 1) / 2

theorem target_lemma : lemma_w6_randic_star_le_half_n_spec := by
  intro n
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  refine Real.sqrt_le_iff.mpr ⟨by linarith only [hn], ?_⟩
  nlinarith only [sq_nonneg ((n : ℝ) - 1)]

#print axioms target_lemma

end CrowdSharp.Lemmas
