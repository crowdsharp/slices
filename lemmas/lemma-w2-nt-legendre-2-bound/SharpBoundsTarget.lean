import Mathlib.Data.Nat.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w2_nt_legendre_2_bound_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w2_nt_legendre_2_bound_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w2-nt-legendre-2-bound`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w2-nt-legendre-2-bound/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- 2-Adic Valuation Upper Bound v₂(n!) < n for n ≥ 1. -/
noncomputable def lemma_w2_nt_legendre_2_bound_spec : Prop :=
  ∀ n : ℕ, 1 ≤ n → n / 2 + n / 4 < n

theorem target_lemma : lemma_w2_nt_legendre_2_bound_spec := by
  intro n hn
  omega

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
