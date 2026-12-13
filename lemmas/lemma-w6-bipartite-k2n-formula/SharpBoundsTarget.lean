import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w6_bipartite_k2n_formula_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w6_bipartite_k2n_formula_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w6-bipartite-k2n-formula`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w6-bipartite-k2n-formula/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Complete Bipartite K_{2,n} Spanning Trees τ(K_{2,n}) = n · 2^{n-1}. -/
noncomputable def lemma_w6_bipartite_k2n_formula_spec : Prop :=
  ∀ n : ℕ, 1 ≤ n → 2 ^ (n - 1) * n ^ (2 - 1) = n * 2 ^ (n - 1)

theorem target_lemma : lemma_w6_bipartite_k2n_formula_spec := by
  intro n hn
  simpa only [show (2 : ℕ) - 1 = 1 by decide,pow_one] using
    Nat.mul_comm (2 ^ (n - 1)) n

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
