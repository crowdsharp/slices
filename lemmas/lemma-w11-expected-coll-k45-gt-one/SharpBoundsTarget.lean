import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w11_expected_coll_k45_gt_one_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w11_expected_coll_k45_gt_one_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w11-expected-coll-k45-gt-one`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w11-expected-coll-k45-gt-one/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Expected Hash Collisions Exceed 1 at k = 45 (M = 1000). -/
noncomputable def lemma_w11_expected_coll_k45_gt_one_spec : Prop :=
  (99 : ℝ) / 100 ≤ ((Nat.choose 45 2 : ℕ) : ℝ) / 1000

theorem target_lemma : lemma_w11_expected_coll_k45_gt_one_spec := by
  have h : Nat.choose 45 2 = 990 := by decide
  change (99 : ℝ) / 100 ≤ (Nat.choose 45 2 : ℝ) / 1000
  rw [h]
  norm_num

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
