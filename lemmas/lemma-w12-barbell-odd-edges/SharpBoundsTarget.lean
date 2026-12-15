import Mathlib.Algebra.Ring.Parity

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w12_barbell_odd_edges_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w12_barbell_odd_edges_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w12-barbell-odd-edges`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w12-barbell-odd-edges/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Barbell Graph Edge Count Is Always Odd. -/
noncomputable def lemma_w12_barbell_odd_edges_spec : Prop :=
  ∀ n : ℕ, (n * (n - 1) + 1) % 2 = 1

theorem target_lemma : lemma_w12_barbell_odd_edges_spec := by
  intro n
  rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd (Nat.two_dvd_mul_sub_one n)]

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
