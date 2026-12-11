/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_w16_binom_4n_n_le_pow/ -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Bounds

namespace CrowdSharp.Lemmas

/-- C(4n,n) ≤ 2^4n -/
noncomputable def lemma_w16_binom_4n_n_le_pow_spec : Prop :=
  ∀ n : ℕ, ((Nat.choose (4 * n) n) : ℝ) ≤ (2 : ℝ) ^ (4 * n)

theorem target_lemma : lemma_w16_binom_4n_n_le_pow_spec := by
  intro n
  exact_mod_cast (Nat.choose_le_two_pow (4 * n) n)

#print axioms target_lemma

end CrowdSharp.Lemmas
