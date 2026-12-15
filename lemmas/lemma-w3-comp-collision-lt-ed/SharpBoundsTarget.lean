import Mathlib.Data.Nat.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w3_comp_collision_lt_ed_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w3_comp_collision_lt_ed_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w3-comp-collision-lt-ed`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w3-comp-collision-lt-ed/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Quantum Collision m < Element Distinctness m² for All m ≥ 2. -/
noncomputable def lemma_w3_comp_collision_lt_ed_spec : Prop :=
  ∀ m : ℕ, 2 ≤ m → m < m ^ 2

theorem target_lemma : lemma_w3_comp_collision_lt_ed_spec := by
  intro m hm
  rw [Nat.pow_succ, Nat.pow_one]
  simpa only [Nat.mul_one] using Nat.mul_lt_mul_of_pos_left (by omega : 1 < m) (by omega : 0 < m)

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
