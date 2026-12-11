/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_w16_simplex_d9_pos/ -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.Choose.Basic

namespace CrowdSharp.Lemmas

/-- 9-Simplex > 0 -/
noncomputable def lemma_w16_simplex_d9_pos_spec : Prop :=
  ∀ n : ℕ, 1 ≤ n → 0 < ((Nat.choose (n + 8) 9) : ℝ)

theorem target_lemma : lemma_w16_simplex_d9_pos_spec := by
  intro n hn
  exact_mod_cast (Nat.choose_pos (show 9 ≤ n + 8 by omega))

#print axioms target_lemma

end CrowdSharp.Lemmas
