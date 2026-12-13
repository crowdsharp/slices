import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Positivity

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w11_expected_coll_nonneg_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w11_expected_coll_nonneg_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w11-expected-coll-nonneg`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w11-expected-coll-nonneg/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Expected Hash Collisions Non-Negativity. -/
noncomputable def lemma_w11_expected_coll_nonneg_spec : Prop :=
  ∀ k : ℕ, 0 ≤ ((Nat.choose k 2 : ℕ) : ℝ) / 1000

theorem target_lemma : lemma_w11_expected_coll_nonneg_spec := by
  intro k
  positivity

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
