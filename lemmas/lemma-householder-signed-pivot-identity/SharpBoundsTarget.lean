/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_householder_signed_pivot_identity/ -/

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Fin

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Cancellation-Free Householder Pivot Identity (2 ⟨v, x⟩ = ‖v‖₂² ≥ 2 ‖x‖₂² for v = x + sgn(x₀) ‖x‖₂ e₀) (`lemma-householder-signed-pivot-identity`): Proves why numerical analysts choose v = x + sgn(x₀)‖x‖₂ e₀ rather than x − ‖x‖₂ e₀: ‖v‖₂² = 2‖x‖₂(‖x‖₂ + |x₀|) is bounded AWAY from zero by ≥ 2‖x‖₂² for ALL x ≠ 0, while 2⟨v, x⟩ = ‖v‖₂² holds identically so H_v(x) = x − v = −sgn(x₀)‖x‖₂ e₀. -/
def lemma_householder_signed_pivot_identity_spec : Prop :=
  ∀ (n : ℕ) (x : Fin (n + 1) → ℝ),
    let r : ℝ := Real.sqrt (∑ i : Fin (n + 1), (x i) ^ 2)
    let s : ℝ := if 0 ≤ x 0 then 1 else -1
    let v : Fin (n + 1) → ℝ := fun i => if i = 0 then x 0 + s * r else x i
    2 * (∑ i : Fin (n + 1), (x i) ^ 2) ≤ (∑ i : Fin (n + 1), (v i) ^ 2) ∧
    2 * (∑ i : Fin (n + 1), v i * x i) = (∑ i : Fin (n + 1), (v i) ^ 2)

private theorem pivot (n : ℕ) (x : Fin (n+1) → ℝ) :
    let r : ℝ := Real.sqrt (∑ i : Fin (n+1), (x i)^2)
    let s : ℝ := if 0 ≤ x 0 then 1 else -1
    let v : Fin (n+1) → ℝ := fun i => if i=0 then x 0+s*r else x i
    2 * (∑ i : Fin (n+1), (x i)^2) ≤ ∑ i : Fin (n+1), (v i)^2 ∧
    2 * (∑ i : Fin (n+1), v i*x i) = ∑ i : Fin (n+1), (v i)^2 := by
  let r := Real.sqrt (∑ i : Fin (n+1), (x i)^2)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hsq : r^2 = (∑ i : Fin (n+1), (x i)^2) := Real.sq_sqrt (by positivity)
  rw [Fin.sum_univ_succ] at hsq
  let s : ℝ := if 0 ≤ x 0 then 1 else -1
  change 2 * (∑ i : Fin (n+1), (x i)^2) ≤
    (∑ i : Fin (n+1), (if i=0 then x 0+s*r else x i)^2) ∧
    2 * (∑ i : Fin (n+1), (if i=0 then x 0+s*r else x i)*x i) =
      (∑ i : Fin (n+1), (if i=0 then x 0+s*r else x i)^2)
  simp only [Fin.sum_univ_succ,Fin.succ_ne_zero,ite_true,ite_false, ← pow_two]
  by_cases h : 0 ≤ x 0
  · simp only [s,ite_eq_left h,one_mul]
    constructor
    · nlinarith only [hsq,mul_nonneg h hr]
    · nlinarith only [hsq]
  · simp only [s,ite_eq_right h,neg_mul,one_mul]
    constructor
    · nlinarith only [hsq,mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) hr]
    · nlinarith only [hsq]

theorem target_lemma : lemma_householder_signed_pivot_identity_spec := pivot

#print axioms target_lemma

end CrowdSharp.Lemmas
