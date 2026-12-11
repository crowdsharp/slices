/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_w16_binom_3n_n_ge_1/ -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.Choose.Basic

namespace CrowdSharp.Lemmas

/-- C(3n,n) ≥ 1 -/
noncomputable def lemma_w16_binom_3n_n_ge_1_spec : Prop :=
  ∀ n : ℕ, 1 ≤ ((Nat.choose (3 * n) n) : ℝ)

theorem target_lemma : lemma_w16_binom_3n_n_ge_1_spec := by
  intro n
  have h := Nat.choose_pos (show n ≤ 3 * n by omega)
  exact_mod_cast (show 1 ≤ Nat.choose (3 * n) n by omega)

#print axioms target_lemma

end CrowdSharp.Lemmas
