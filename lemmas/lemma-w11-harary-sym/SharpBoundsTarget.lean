import Mathlib.Basic.Real.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w11_harary_sym_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w11_harary_sym_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w11-harary-sym`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w11-harary-sym/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Bipartite Harary Index Symmetry Har(K_{m,n}) = Har(K_{n,m}). -/
noncomputable def lemma_w11_harary_sym_spec : Prop :=
  ∀ m n : ℕ, ((m * n : ℕ) : ℝ) + ((m * (m - 1) + n * (n - 1) : ℕ) : ℝ) / 4 = ((n * m : ℕ) : ℝ) + ((n * (n - 1) + m * (m - 1) : ℕ) : ℝ) / 4

theorem target_lemma : lemma_w11_harary_sym_spec := by
  intro m n
  rw [Nat.mul_comm m n, Nat.add_comm (m * (m - 1)) (n * (n - 1))]

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
