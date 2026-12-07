/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit OR PR to https://github.com/crowdsharp/slices under slices/lemmas/lemma-totient-euler-product-lower/ -/

import Mathlib.Data.Nat.Totient
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Positivity

namespace CrowdSharp.Lemmas

/-- Exact Euler product identity for φ(n)/n over distinct prime factors of n ≥ 1. -/
def totient_euler_product_spec : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    ((Nat.totient n : ℝ) / (n : ℝ)) =
      ∏ p ∈ n.primeFactors, (1 - (1 : ℝ) / (p : ℝ))

theorem target_lemma : totient_euler_product_spec := by
  intro n hn
  have h := congrArg (fun z : ℚ => (z : ℝ)) (Nat.totient_eq_mul_prod_factors n)
  push_cast at h
  rw [div_eq_iff (by positivity : (n : ℝ) ≠ 0), mul_comm]
  simpa only [one_div] using h

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
