import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.Linarith

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w12_sdd_ge_twice_edges_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w12_sdd_ge_twice_edges_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w12-sdd-ge-twice-edges`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w12-sdd-ge-twice-edges/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Bipartite SDD Dominates Twice Edge Count m² + n² ≥ 2mn. -/
noncomputable def lemma_w12_sdd_ge_twice_edges_spec : Prop :=
  ∀ m n : ℕ, 2 * (m * n) ≤ m ^ 2 + n ^ 2

theorem target_lemma : lemma_w12_sdd_ge_twice_edges_spec := by
  intro m n
  have h : 2 * ((m : ℤ) * (n : ℤ)) ≤ (m : ℤ)^2 + (n : ℤ)^2 := by
    nlinarith only [sq_nonneg ((m : ℤ) - (n : ℤ))]
  exact_mod_cast h

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
