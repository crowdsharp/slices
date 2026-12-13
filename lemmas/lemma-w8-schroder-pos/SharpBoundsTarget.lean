import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w8_schroder_pos_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w8_schroder_pos_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w8-schroder-pos`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w8-schroder-pos/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Large Schröder Positivity S_n ≥ 1. -/
noncomputable def lemma_w8_schroder_pos_spec : Prop :=
  ∀ n : ℕ, 1 ≤ ∑ k ∈ Finset.range (n + 1), (Nat.choose (n + k) (2 * k) * Nat.choose (2 * k) k) / (k + 1)

theorem target_lemma : lemma_w8_schroder_pos_spec := by
  intro n
  have hz : 0 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.zero_lt_succ n)
  have hsum := Finset.single_le_sum
    (f := fun k => (Nat.choose (n + k) (2 * k) * Nat.choose (2 * k) k) / (k + 1))
    (fun k _ => Nat.zero_le _) hz
  simpa only [Nat.add_zero, Nat.mul_zero, Nat.choose_zero_right, one_mul, zero_add, Nat.div_one] using hsum

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
