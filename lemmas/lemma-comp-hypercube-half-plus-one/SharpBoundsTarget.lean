import Mathlib.Data.Nat.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_comp_hypercube_half_plus_one_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_comp_hypercube_half_plus_one_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-comp-hypercube-half-plus-one`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-comp-hypercube-half-plus-one/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Hypercube Majority Threshold 2^{n-1} + 1 ≤ 2^n for n ≥ 1. -/
noncomputable def lemma_comp_hypercube_half_plus_one_spec : Prop :=
  ∀ n : ℕ, 1 ≤ n → 2 ^ (n - 1) + 1 ≤ 2 ^ n

theorem target_lemma : lemma_comp_hypercube_half_plus_one_spec := by
  intro n hn
  have e : n = (n-1)+1 := by omega
  have hp : 1 ≤ (2:Nat)^(n-1) := Nat.one_le_pow _ _ (by decide)
  calc
    _ ≤ 2^(n-1)+2^(n-1) := Nat.add_le_add_left hp _
    _ = 2^((n-1)+1) := by rw [Nat.pow_succ,Nat.mul_two]
    _ = 2^n := congrArg (fun k : Nat => (2:Nat)^k) e.symm

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
