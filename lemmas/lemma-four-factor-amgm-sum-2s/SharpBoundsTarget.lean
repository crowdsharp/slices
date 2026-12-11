/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_four_factor_amgm_sum_2s_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_four_factor_amgm_sum_2s_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-four-factor-amgm-sum-2s`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-four-factor-amgm-sum-2s/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Four-Factor Nonnegative AM–GM Product Bound (u₁, u₂, u₃, u₄ ≥ 0 ⟹ 256 u₁ u₂ u₃ u₄ ≤ (u₁ + u₂ + u₃ + u₄)⁴) (`lemma-four-factor-amgm-sum-2s`): Proves the dyadic 4-variable AM–GM inequality 256 u₁ u₂ u₃ u₄ ≤ (u₁ + u₂ + u₃ + u₄)⁴ by two nested applications of 4 x y ≤ (x + y)². -/
def lemma_four_factor_amgm_sum_2s_spec : Prop :=
  ∀ u1 u2 u3 u4 : ℝ,
    0 ≤ u1 → 0 ≤ u2 → 0 ≤ u3 → 0 ≤ u4 →
    256 * (u1 * u2 * u3 * u4) ≤ (u1 + u2 + u3 + u4) ^ 4

private theorem four_factor_amgm (a b c d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) :
    256 * (a*b*c*d) ≤ (a+b+c+d)^4 := by
  let p := (a+b)/2
  let q := (c+d)/2
  let r := (p+q)/2
  have hp : 0 ≤ p := by dsimp [p]; positivity
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hab : a*b ≤ p^2 := by dsimp [p]; nlinarith only [sq_nonneg (a-b)]
  have hcd : c*d ≤ q^2 := by dsimp [q]; nlinarith only [sq_nonneg (c-d)]
  have hpq : p*q ≤ r^2 := by dsimp [r]; nlinarith only [sq_nonneg (p-q)]
  have hprod : a*b*c*d ≤ (r^2)^2 := calc
    _ = (a*b)*(c*d) := by ring
    _ ≤ p^2*q^2 := mul_le_mul hab hcd (mul_nonneg hc hd) (sq_nonneg p)
    _ = (p*q)^2 := (mul_pow p q 2).symm
    _ ≤ _ := pow_le_pow_left₀ (mul_nonneg hp hq) hpq 2
  calc
    _ ≤ 256 * (r^2)^2 := mul_le_mul_of_nonneg_left hprod (by norm_num)
    _ = _ := by dsimp [r,p,q]; ring

theorem target_lemma : lemma_four_factor_amgm_sum_2s_spec := by
  exact four_factor_amgm

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
