/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_w13_omega_sum_nonneg/ -/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace CrowdSharp.Lemmas

/-- Σ ω(n) ≥ 0 -/
noncomputable def lemma_w13_omega_sum_nonneg_spec : Prop :=
  ∀ n : ℕ, 0 ≤ ∑ k ∈ Finset.Icc 1 n, ((k.primeFactors).card : ℝ)

theorem target_lemma : lemma_w13_omega_sum_nonneg_spec := by
  intro n
  exact Finset.sum_nonneg (fun k _ => by positivity)

#print axioms target_lemma

end CrowdSharp.Lemmas
