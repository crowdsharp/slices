/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under va/b43-vaughan-exp-sum-mod3-sq-n30/ (exclude .lake/) -/

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.Ring.RingNF

open Classical

namespace SharpBounds

/-- Squared Prime Exponential Sum |∑_{p ≤ 30 Prime} e(p / 3)|² ≤ C at Farey Node α = 1/3 (`|sum_{2 <= p <= 30 prime} exp(2 * pi * i * p / 3)|^2 <= C  (25 -> sharp 19)`). -/
def target_pred (C : ℝ) : Prop :=
  ((((Finset.Icc 2 30).filter Nat.Prime).sum (fun p => Real.cos (2 * Real.pi * (p : ℝ) / 3))) ^ 2 + (((Finset.Icc 2 30).filter Nat.Prime).sum (fun p => Real.sin (2 * Real.pi * (p : ℝ) / 3))) ^ 2) ≤ C

end SharpBounds

namespace SharpBounds

private theorem primesThroughThirty :
    ((Finset.Icc 2 30).filter Nat.Prime) = {2, 3, 5, 7, 11, 13, 17, 19, 23, 29} := by
  decide

private theorem angleModThree (p : ℕ) :
    2 * Real.pi * (p : ℝ) / 3 =
      2 * Real.pi * ((p % 3 : ℕ) : ℝ) / 3 + (p / 3 : ℕ) * (2 * Real.pi) := by
  have h : (p : ℝ) = 3 * ((p / 3 : ℕ) : ℝ) + ((p % 3 : ℕ) : ℝ) := by
    exact_mod_cast (show p = 3 * (p / 3) + p % 3 by omega)
  conv_lhs => rw [h]
  ring

private theorem cosModThree (p : ℕ) :
    Real.cos (2 * Real.pi * (p : ℝ) / 3) =
      if p % 3 = 0 then 1 else -(1 / 2 : ℝ) := by
  rw [angleModThree, Real.cos_add_nat_mul_two_pi]
  have hp : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 := by omega
  rcases hp with h | h | h
  · norm_num [h, Real.cos_zero]
  · rw [if_neg (by omega), h]
    rw [show 2 * Real.pi * ((1 : ℕ) : ℝ) / 3 = Real.pi - Real.pi / 3 by push_cast; ring]
    rw [Real.cos_pi_sub, Real.cos_pi_div_three]
  · rw [if_neg (by omega), h]
    rw [show 2 * Real.pi * ((2 : ℕ) : ℝ) / 3 = Real.pi / 3 + Real.pi by push_cast; ring]
    rw [Real.cos_add_pi, Real.cos_pi_div_three]

private theorem sinModThree (p : ℕ) :
    Real.sin (2 * Real.pi * (p : ℝ) / 3) =
      if p % 3 = 0 then 0 else if p % 3 = 1 then Real.sqrt 3 / 2 else -(Real.sqrt 3 / 2) := by
  rw [angleModThree, Real.sin_add_nat_mul_two_pi]
  have hp : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 := by omega
  rcases hp with h | h | h
  · norm_num [h, Real.sin_zero]
  · rw [if_neg (by omega), if_pos h, h]
    rw [show 2 * Real.pi * ((1 : ℕ) : ℝ) / 3 = Real.pi - Real.pi / 3 by push_cast; ring]
    rw [Real.sin_pi_sub, Real.sin_pi_div_three]
  · rw [if_neg (by omega), if_neg (by omega), h]
    rw [show 2 * Real.pi * ((2 : ℕ) : ℝ) / 3 = Real.pi / 3 + Real.pi by push_cast; ring]
    rw [Real.sin_add_pi, Real.sin_pi_div_three]

theorem target_bound : target_pred 19 := by
  unfold target_pred
  rw [primesThroughThirty]
  simp only [cosModThree, sinModThree]
  norm_num [Finset.sum_insert, Finset.sum_singleton]
  have hs : (Real.sqrt 3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  nlinarith only [hs]

end SharpBounds

#print axioms SharpBounds.target_bound
