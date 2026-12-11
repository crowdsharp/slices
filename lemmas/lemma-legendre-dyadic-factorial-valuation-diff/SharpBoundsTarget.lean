/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_legendre_dyadic_factorial_valuation_diff_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_legendre_dyadic_factorial_valuation_diff_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-legendre-dyadic-factorial-valuation-diff`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-legendre-dyadic-factorial-valuation-diff/ (exclude .lake/) -/

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Basic.Real.Basic

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Legendre Dyadic Factorial Valuation Identity (v₂((2^m)!) = 2^m − 1 ⟹ v₂((2^{k+1})!) − 2 v₂((2^k)!) = 1) (`lemma-legendre-dyadic-factorial-valuation-diff`): Proves that since (2^m)! has 2-adic valuation 2^m − 1, the central binomial C(2^{k+1}, 2^k) = (2^{k+1})! / ((2^k)!)² has exact 2-adic valuation (2^{k+1} − 1) − 2(2^k − 1) = 1 for every k ∈ ℕ. -/
def lemma_legendre_dyadic_factorial_valuation_diff_spec : Prop :=
  ∀ k : ℕ, (2 ^ (k + 1) - 1) - 2 * (2 ^ k - 1) = 1

private theorem dyadic_difference (k : ℕ) : (2^(k+1)-1)-2*(2^k-1) = 1 := by
  have h : 0 < (2:ℕ)^k := Nat.pow_pos (by decide)
  rw [pow_succ]
  omega

theorem target_lemma : lemma_legendre_dyadic_factorial_valuation_diff_spec := by
  exact dyadic_difference

end CrowdSharp.Lemmas



#print axioms CrowdSharp.Lemmas.target_lemma
