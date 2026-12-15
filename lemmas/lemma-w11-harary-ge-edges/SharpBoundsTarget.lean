import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Positivity

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w11_harary_ge_edges_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w11_harary_ge_edges_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w11-harary-ge-edges`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w11-harary-ge-edges/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Bipartite Harary Dominates Edge Count Har(K_{m,n}) ≥ mn. -/
noncomputable def lemma_w11_harary_ge_edges_spec : Prop :=
  ∀ m n : ℕ, ((m * n : ℕ) : ℝ) ≤ ((m * n : ℕ) : ℝ) + ((m * (m - 1) + n * (n - 1) : ℕ) : ℝ) / 4

theorem target_lemma : lemma_w11_harary_ge_edges_spec := by
  intro m n
  exact le_add_of_nonneg_right (by positivity)

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
