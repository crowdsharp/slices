import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w6_jordan_j2_ge_totient_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w6_jordan_j2_ge_totient_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w6-jordan-j2-ge-totient`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w6-jordan-j2-ge-totient/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Jordan Second Totient Dominates Euler Totient J₂(p) ≥ φ(p). -/
noncomputable def lemma_w6_jordan_j2_ge_totient_spec : Prop :=
  ∀ p : ℕ, Nat.Prime p → p - 1 ≤ p ^ 2 - 1

theorem target_lemma : lemma_w6_jordan_j2_ge_totient_spec := by
  intro p hp
  have hp2 := hp.two_le
  have h : p ≤ p ^ 2 := by
    rw [pow_two]
    have hmul := Nat.mul_le_mul_left p (show 1 ≤ p by omega)
    simpa only [Nat.mul_one] using hmul
  exact Nat.sub_le_sub_right h 1

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
