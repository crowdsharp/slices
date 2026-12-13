import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w6_hypercube_edges_formula_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w6_hypercube_edges_formula_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w6-hypercube-edges-formula`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w6-hypercube-edges-formula/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Hypercube Q_d Edge Count |E(Q_d)| = d · 2^{d-1}. -/
noncomputable def lemma_w6_hypercube_edges_formula_spec : Prop :=
  ∀ d : ℕ, 1 ≤ d → d * 2 ^ d = 2 * (d * 2 ^ (d - 1))

theorem target_lemma : lemma_w6_hypercube_edges_formula_spec := by
  intro n hn
  have hs : (2 : ℕ)^n = 2^(n-1)*2 := calc
    _ = 2^((n-1)+1) := congrArg (fun k : ℕ => 2^k) (Nat.sub_add_cancel hn).symm
    _ = _ := pow_succ _ _
  rw [hs]
  ring

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
