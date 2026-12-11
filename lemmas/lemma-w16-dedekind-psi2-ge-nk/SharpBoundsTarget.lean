/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_w16_dedekind_psi2_ge_nk/ -/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

namespace CrowdSharp.Lemmas

/-- ψ_2(n) ≥ n^2 -/
noncomputable def lemma_w16_dedekind_psi2_ge_nk_spec : Prop :=
  ∀ n : ℕ, 1 ≤ n → (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 * ∏ p ∈ n.primeFactors, (1 + (1 : ℝ) / ((p : ℝ) ^ 2))

private theorem psi_ge_power (n : ℕ) :
    (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 * ∏ p ∈ n.primeFactors, (1 + (1 : ℝ) / ((p : ℝ) ^ 2)) := by
  have hp : (1 : ℝ) ≤ ∏ p ∈ n.primeFactors, (1 + (1 : ℝ) / ((p : ℝ) ^ 2)) := by
    apply Finset.one_le_prod₀
    intro p _
    have h : (0 : ℝ) ≤ (1 : ℝ) / ((p : ℝ) ^ 2) := by positivity
    linarith
  simpa only [mul_one] using
    (mul_le_mul_of_nonneg_left hp (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 2))

theorem target_lemma : lemma_w16_dedekind_psi2_ge_nk_spec := by
  intro n _
  exact psi_ge_power n

#print axioms target_lemma

end CrowdSharp.Lemmas
