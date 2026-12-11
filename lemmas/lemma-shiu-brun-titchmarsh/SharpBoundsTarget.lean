import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.BigOperators.Group.Finset

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/lemma-shiu-brun-titchmarsh/ -/



namespace CrowdSharp.Lemmas

/-- Positivity and scaling monotonicity of Shiu's Euler-product majorant exp(∑_{p ≤ x} f(p)/p). -/
def shiu_majorant_monotone_spec : Prop :=
  ∀ (S : Finset ℕ) (f g : ℕ → ℝ),
    (∀ p ∈ S, 0 < p ∧ f p ≤ g p) →
    Real.exp (∑ p ∈ S, f p / (p : ℝ)) ≤ Real.exp (∑ p ∈ S, g p / (p : ℝ))

theorem target_lemma : shiu_majorant_monotone_spec := by
  intro S f g h
  apply Real.exp_le_exp.mpr
  exact Finset.sum_le_sum fun p hp => div_le_div_of_nonneg_right (h p hp).2 (Nat.cast_nonneg p)

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
