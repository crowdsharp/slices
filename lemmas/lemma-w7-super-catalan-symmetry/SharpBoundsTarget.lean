import Mathlib.Data.Nat.Factorial.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w7_super_catalan_symmetry_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w7_super_catalan_symmetry_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w7-super-catalan-symmetry`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w7-super-catalan-symmetry/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Super-Catalan Symmetry S(m, n) = S(n, m). -/
noncomputable def lemma_w7_super_catalan_symmetry_spec : Prop :=
  ∀ m n : ℕ, (Nat.factorial (2 * m) * Nat.factorial (2 * n)) / (Nat.factorial m * Nat.factorial n * Nat.factorial (m + n)) = (Nat.factorial (2 * n) * Nat.factorial (2 * m)) / (Nat.factorial n * Nat.factorial m * Nat.factorial (n + m))

theorem target_lemma : lemma_w7_super_catalan_symmetry_spec := by
  intro m n
  rw [Nat.mul_comm (Nat.factorial (2 * m)), Nat.mul_comm (Nat.factorial m), Nat.add_comm m n]

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
