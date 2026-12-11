/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/sh/b47-shannon-c5-lovasz-upper/ (exclude .lake/) -/

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace SharpBounds

/-- Airtight Mathlib-bound spec: Lovász (1979) orthonormal umbrella witness in `ℝ³`
    certifying `ϑ(C₅) ≤ C` (exact `C = √5`). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧
  ∃ (c : Fin 3 → ℝ) (v : ZMod 5 → Fin 3 → ℝ),
    (∑ k : Fin 3, (c k) ^ 2) = 1 ∧
    (∀ i : ZMod 5, (∑ k : Fin 3, (v i k) ^ 2) = 1) ∧
    (∀ i j : ZMod 5, i ≠ j → i - j ≠ 1 → j - i ≠ 1 → (∑ k : Fin 3, v i k * v j k) = 0) ∧
    (∀ i : ZMod 5, (1 : ℝ) / C ≤ (∑ k : Fin 3, c k * v i k) ^ 2)

private theorem cos_nonadjacent (i j : ZMod 5) (hij : i ≠ j)
    (h₁ : i - j ≠ 1) (h₂ : j - i ≠ 1) :
    Real.cos (2 * Real.pi * i.val / 5 - 2 * Real.pi * j.val / 5) =
      -Real.cos (Real.pi / 5) := by
  let d : ℤ := (i.val : ℤ) - (j.val : ℤ)
  have hcast : (d : ZMod 5) = i - j := by
    simp [d]
  have hv₁ := ZMod.val_lt i
  have hv₂ := ZMod.val_lt j
  have hc₀ : d ≠ 0 := by
    intro h
    apply hij
    apply sub_eq_zero.mp
    rw [← hcast, h, Int.cast_zero]
  have hc₁ : (d : ZMod 5) ≠ 1 := hcast ▸ h₁
  have hc₂ : (d : ZMod 5) ≠ -1 := by
    intro h
    apply h₂
    have hr : j - i = -(i - j) := (neg_sub i j).symm
    rw [hr, ← hcast, h, neg_neg]
  have ne₁ : d ≠ 1 := fun h => hc₁ (by rw [h]; decide)
  have ne₄ : d ≠ -4 := fun h => hc₁ (by rw [h]; decide)
  have nneg1 : d ≠ -1 := fun h => hc₂ (by rw [h]; decide)
  have nneg4 : d ≠ 4 := fun h => hc₂ (by rw [h]; decide)
  have hd : d = 2 ∨ d = 3 ∨ d = -2 ∨ d = -3 := by dsimp [d] at *; omega
  have hangle : 2 * Real.pi * (i.val : ℝ) / 5 - 2 * Real.pi * (j.val : ℝ) / 5 =
      2 * Real.pi * (d : ℝ) / 5 := by push_cast [d] <;> ring
  have h2 : Real.cos (2 * Real.pi * (2 : ℝ) / 5) = -Real.cos (Real.pi / 5) := by
    rw [show 2 * Real.pi * (2 : ℝ) / 5 = Real.pi - Real.pi / 5 by ring, Real.cos_pi_sub]
  have h3 : Real.cos (2 * Real.pi * (3 : ℝ) / 5) = -Real.cos (Real.pi / 5) := by
    rw [show 2 * Real.pi * (3 : ℝ) / 5 = Real.pi / 5 + Real.pi by ring, Real.cos_add_pi]
  rw [hangle]
  rcases hd with hd | hd | hd | hd
  · simpa [hd] using h2
  · simpa [hd] using h3
  · push_cast [hd]
    rw [show 2 * Real.pi * (-2 : ℝ) / 5 = -(2 * Real.pi * 2 / 5) by ring, Real.cos_neg, h2]
  · push_cast [hd]
    rw [show 2 * Real.pi * (-3 : ℝ) / 5 = -(2 * Real.pi * 3 / 5) by ring, Real.cos_neg, h3]

set_option maxHeartbeats 600000 in
theorem target_bound : target_pred (2.2360679775 : ℝ) := by
  let r := Real.cos (Real.pi / 5)
  let t : ℝ := 1 / (1 + r)
  let angle (i : ZMod 5) := 2 * Real.pi * (i.val : ℝ) / 5
  let v (i : ZMod 5) : Fin 3 → ℝ :=
    ![Real.sqrt t * Real.cos (angle i), Real.sqrt t * Real.sin (angle i), Real.sqrt (r * t)]
  have hr : r = (1 + Real.sqrt 5) / 4 := Real.cos_pi_div_five
  have hrpos : 0 < r := by rw [hr]; linarith [Real.sqrt_nonneg 5]
  have ht : 0 ≤ t := div_nonneg (by norm_num) (by linarith)
  have hs := Real.sq_sqrt ht
  have hrt := Real.sq_sqrt (mul_nonneg hrpos.le ht)
  have htone : t * (1 + r) = 1 := by
    dsimp [t]
    exact div_mul_cancel₀ 1 (by linarith)
  refine ⟨by norm_num, ![0, 0, 1], v, ?_, ?_, ?_, ?_⟩
  · norm_num [Fin.sum_univ_three]
  · intro i
    rw [Fin.sum_univ_three]
    change (Real.sqrt t * Real.cos (angle i)) ^ 2 + (Real.sqrt t * Real.sin (angle i)) ^ 2 +
      (Real.sqrt (r * t)) ^ 2 = 1
    calc
      _ = (Real.sqrt t) ^ 2 * (Real.sin (angle i) ^ 2 + Real.cos (angle i) ^ 2) +
          (Real.sqrt (r * t)) ^ 2 := by ring
      _ = 1 := by rw [hs, hrt, Real.sin_sq_add_cos_sq]; nlinarith only [htone]
  · intro i j hij h₁ h₂
    rw [Fin.sum_univ_three]
    change Real.sqrt t * Real.cos (angle i) * (Real.sqrt t * Real.cos (angle j)) +
      Real.sqrt t * Real.sin (angle i) * (Real.sqrt t * Real.sin (angle j)) +
      Real.sqrt (r * t) * Real.sqrt (r * t) = 0
    have hx : Real.cos (angle i - angle j) = -r := cos_nonadjacent i j hij h₁ h₂
    calc
      _ = (Real.sqrt t) ^ 2 * (Real.cos (angle i) * Real.cos (angle j) +
          Real.sin (angle i) * Real.sin (angle j)) + (Real.sqrt (r * t)) ^ 2 := by ring
      _ = 0 := by rw [hs, hrt, ← Real.cos_sub, hx]; ring
  · intro i
    rw [Fin.sum_univ_three]
    change (1 : ℝ) / 2.2360679775 ≤ (0 * (Real.sqrt t * Real.cos (angle i)) + 0 * (Real.sqrt t * Real.sin (angle i)) + 1 * Real.sqrt (r * t)) ^ 2
    rw [zero_mul, zero_mul, zero_add, zero_add, one_mul, hrt]
    have h5 : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have hs5 : 0 < Real.sqrt 5 := Real.sqrt_pos.2 (by norm_num)
    have hmul : r * Real.sqrt 5 = 1 + r := by
      rw [hr]
      nlinarith
    have ht5 : r * t * Real.sqrt 5 = 1 := by
      calc
        _ = t * (r * Real.sqrt 5) := by ring
        _ = 1 := by rw [hmul, htone]
    have hupper : Real.sqrt 5 ≤ (2.2360679775 : ℝ) := by
      apply Real.sqrt_le_iff.mpr
      constructor <;> norm_num
    have ha := mul_le_mul_of_nonneg_left hupper (mul_nonneg hrpos.le ht)
    rw [ht5] at ha
    exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 2.2360679775)).2 ha

#print axioms target_bound

end SharpBounds
