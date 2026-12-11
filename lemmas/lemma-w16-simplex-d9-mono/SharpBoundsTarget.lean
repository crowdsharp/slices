/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_w16_simplex_d9_mono/ -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.Choose.Basic

namespace CrowdSharp.Lemmas

/-- 9-Simplex Monotonicity -/
noncomputable def lemma_w16_simplex_d9_mono_spec : Prop :=
  ∀ n : ℕ, ((Nat.choose (n + 8) 9) : ℝ) ≤ ((Nat.choose ((n + 1) + 8) 9) : ℝ)

theorem target_lemma : lemma_w16_simplex_d9_mono_spec := by
  intro n
  exact_mod_cast (Nat.choose_le_choose 9 (show n + 8 ≤ (n + 1) + 8 by omega))

#print axioms target_lemma

end CrowdSharp.Lemmas
