import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith.Frontend

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_hellinger_factorization_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_hellinger_factorization_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-hellinger-factorization`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-hellinger-factorization/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Hellinger Pointwise Factorization: |p - q| = |√p - √q| · (√p + √q) -/
noncomputable def lemma_hellinger_factorization_spec : Prop :=
  ∀ p q : ℝ, 0 ≤ p → 0 ≤ q → |p - q| = |Real.sqrt p - Real.sqrt q| * (Real.sqrt p + Real.sqrt q)

theorem target_lemma : lemma_hellinger_factorization_spec := by
  intro p q hp hq
  have h : p - q = (Real.sqrt p - Real.sqrt q) * (Real.sqrt p + Real.sqrt q) := by
    nlinarith [Real.sq_sqrt hp, Real.sq_sqrt hq]
  rw [h, abs_mul, abs_of_nonneg (add_nonneg (Real.sqrt_nonneg p) (Real.sqrt_nonneg q))]

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
