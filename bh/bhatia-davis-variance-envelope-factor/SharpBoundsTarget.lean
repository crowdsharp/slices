/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.BhatiaDavisVarianceEnvelopeFactorBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : BhatiaDavisVarianceEnvelopeFactorBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/bh/bhatia-davis-variance-envelope-factor/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Fin

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Bhatia–Davis Asymmetric Mean-Aware Variance Envelope Factor (Var(X) ≤ C · (M − μ)(μ − m), C = 1) (`bhatia-davis-variance-envelope-factor`):
    Exact sharp constant C = 1 in the Bhatia-Davis variance inequality Var(X) <= C * (M - mu)(mu - m). -/
def BhatiaDavisVarianceEnvelopeFactorBound (C : ℝ) : Prop :=
  ∀ (n : ℕ) (p X : Fin n → ℝ) (m M : ℝ),
    1 ≤ n → m < M →
    (∀ i : Fin n, 0 ≤ p i ∧ m ≤ X i ∧ X i ≤ M) →
    (∑ i : Fin n, p i = 1) →
    let μ := ∑ i : Fin n, p i * X i
    (∑ i : Fin n, p i * ((X i - μ) ^ 2)) ≤ C * (M - μ) * (μ - m)

private theorem variance_identity (n : ℕ) (p X : Fin n → ℝ) (m M : ℝ)
    (hp : ∑ i : Fin n, p i=1) :
    let μ := ∑ i : Fin n, p i*X i
    (M-μ)*(μ-m) - (∑ i : Fin n, p i*(X i-μ)^2) =
      ∑ i : Fin n, p i*(M-X i)*(X i-m) := by
  let μ := ∑ i : Fin n, p i*X i
  change (M-μ)*(μ-m) - (∑ i : Fin n, p i*(X i-μ)^2) = _
  have hzero : (∑ i : Fin n, (p i*X i-μ*p i))=0 := by
    rw [Finset.sum_sub_distrib,← Finset.mul_sum,hp,mul_one]
    exact sub_self μ
  have he :
      (∑ i : Fin n, (p i*(M-X i)*(X i-m) + p i*(X i-μ)^2)) = (M-μ)*(μ-m) := by
    calc
      _ = ∑ i : Fin n, (p i*((M-μ)*(μ-m)) + (M+m-2*μ)*(p i*X i-μ*p i)) :=
        Finset.sum_congr rfl (fun i _ => by ring)
      _ = _ := by
        rw [Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum,
          hp,hzero,mul_zero,one_mul,add_zero]
  rw [Finset.sum_add_distrib] at he
  linarith only [he]

theorem target_bound : BhatiaDavisVarianceEnvelopeFactorBound 1 := by
  intro n p X m M _ _ hi hp
  have he := variance_identity n p X m M hp
  have hnon : 0 ≤ ∑ i : Fin n, p i*(M-X i)*(X i-m) := by
    apply Finset.sum_nonneg
    intro i _
    obtain ⟨h₁,h₂,h₃⟩ := hi i
    exact mul_nonneg (mul_nonneg h₁ (sub_nonneg.mpr h₃)) (sub_nonneg.mpr h₂)
  dsimp only at he ⊢
  rw [one_mul]
  linarith only [he,hnon]

theorem coefficient_floor (C : ℝ) (h : BhatiaDavisVarianceEnvelopeFactorBound C) : 1 ≤ C := by
  let X (i : Fin 2) : ℝ := i.val
  have hh := h 2 (fun _ => 1/2) X 0 1 (by decide) (by norm_num)
    (fun i => by
      refine ⟨by norm_num,by positivity,?_⟩
      change (i.val:ℝ) ≤ 1
      exact_mod_cast (show i.val≤1 by have := i.isLt; omega)) (by norm_num [Fin.sum_univ_two])
  dsimp only at hh
  norm_num [Fin.sum_univ_two,X] at hh
  linarith only [hh]

#print axioms coefficient_floor

#print axioms target_bound

end SharpBounds
