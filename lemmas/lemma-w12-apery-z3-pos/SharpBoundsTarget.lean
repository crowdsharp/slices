import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w12_apery_z3_pos_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w12_apery_z3_pos_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w12-apery-z3-pos`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w12-apery-z3-pos/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Apéry ζ(3) Sequence Positivity A_n ≥ 1. -/
noncomputable def lemma_w12_apery_z3_pos_spec : Prop :=
  ∀ n : ℕ, 1 ≤ ∑ k ∈ Finset.range (n + 1), (Nat.choose n k) ^ 2 * (Nat.choose (n + k) k) ^ 2

theorem target_lemma : lemma_w12_apery_z3_pos_spec := by
  intro n
  have h := Finset.single_le_sum
    (s := Finset.range (n+1))
    (f := fun k => (Nat.choose n k)^2 * (Nat.choose (n+k) k)^2)
    (fun _ _ => Nat.zero_le _)
    (show 0 ∈ Finset.range (n+1) from Finset.mem_range.mpr (by omega))
  simpa only [Nat.choose_zero_right,one_pow,mul_one] using h

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
