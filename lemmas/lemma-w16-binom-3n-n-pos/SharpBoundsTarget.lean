/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_w16_binom_3n_n_pos/ -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.Choose.Basic

namespace CrowdSharp.Lemmas

/-- C(3n,n) > 0 -/
noncomputable def lemma_w16_binom_3n_n_pos_spec : Prop :=
  ∀ n : ℕ, 0 < ((Nat.choose (3 * n) n) : ℝ)

theorem target_lemma : lemma_w16_binom_3n_n_pos_spec := by
  intro n
  exact_mod_cast (Nat.choose_pos (show n ≤ 3 * n by omega))

#print axioms target_lemma

end CrowdSharp.Lemmas
