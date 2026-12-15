import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w11_expected_coll_monotone_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w11_expected_coll_monotone_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w11-expected-coll-monotone`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w11-expected-coll-monotone/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Expected Hash Collisions Monotonicity in Keys k. -/
noncomputable def lemma_w11_expected_coll_monotone_spec : Prop :=
  ∀ k : ℕ, ((Nat.choose k 2 : ℕ) : ℝ) / 1000 ≤ ((Nat.choose (k + 1) 2 : ℕ) : ℝ) / 1000

theorem target_lemma : lemma_w11_expected_coll_monotone_spec := by
  intro k
  have h : (Nat.choose k 2 : ℝ) ≤ (Nat.choose (k+1) 2 : ℝ) := by
    exact_mod_cast Nat.choose_le_choose 2 (Nat.le_succ k)
  exact div_le_div_of_nonneg_right h (by norm_num)

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
