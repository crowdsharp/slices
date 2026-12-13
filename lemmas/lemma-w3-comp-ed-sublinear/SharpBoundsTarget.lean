import Mathlib.Data.Nat.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w3_comp_ed_sublinear_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w3_comp_ed_sublinear_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w3-comp-ed-sublinear`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w3-comp-ed-sublinear/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Element Distinctness Scale m² < m³ for All m ≥ 2. -/
noncomputable def lemma_w3_comp_ed_sublinear_spec : Prop :=
  ∀ m : ℕ, 2 ≤ m → m ^ 2 < m ^ 3

theorem target_lemma : lemma_w3_comp_ed_sublinear_spec := by
  intro m hm
  have hp : 0 < m ^ 2 := Nat.pow_pos (by omega)
  change m ^ 2 < m ^ 2 * m
  simpa only [Nat.mul_one] using Nat.mul_lt_mul_of_pos_left (by omega : 1 < m) hp

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
