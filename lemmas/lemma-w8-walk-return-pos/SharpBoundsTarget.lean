import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Positivity

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w8_walk_return_pos_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w8_walk_return_pos_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w8-walk-return-pos`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w8-walk-return-pos/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- 1D Walk Return Probability Positivity u_{2n} > 0. -/
noncomputable def lemma_w8_walk_return_pos_spec : Prop :=
  ∀ n : ℕ, 0 < ((Nat.choose (2 * n) n : ℕ) : ℝ) / ((4 ^ n : ℕ) : ℝ)

theorem target_lemma : lemma_w8_walk_return_pos_spec := by
  intro n
  have h : 0 < (2*n).choose n := Nat.choose_pos (by omega)
  exact div_pos (by exact_mod_cast h) (by positivity)

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
