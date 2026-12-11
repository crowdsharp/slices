/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.HouseholderSignedPivotNormFloor (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : HouseholderSignedPivotNormFloor (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ho/householder-signed-pivot-norm-floor/ (exclude .lake/) -/

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Fin

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Cancellation-Free Householder Pivot Norm-Ratio Floor (‖x + sgn(x₀)‖x‖₂ e₀‖₂² / ‖x‖₂² ≥ 2) (`householder-signed-pivot-norm-floor`):
    Largest universal constant C ≤ 2 such that ‖x + sgn(x₀)‖x‖₂ e₀‖₂² ≥ C · ‖x‖₂² for all x ∈ ℝ^{n+1}. -/
def HouseholderSignedPivotNormFloor (C : ℝ) : Prop :=
  0 < C ∧
  ∀ (n : ℕ) (x : Fin (n + 1) → ℝ),
    let r : ℝ := Real.sqrt (∑ i : Fin (n + 1), (x i) ^ 2)
    let s : ℝ := if 0 ≤ x 0 then 1 else -1
    let v : Fin (n + 1) → ℝ := fun i => if i = 0 then x 0 + s * r else x i
    C * (∑ i : Fin (n + 1), (x i) ^ 2) ≤ (∑ i : Fin (n + 1), (v i) ^ 2)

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

theorem target_bound : HouseholderSignedPivotNormFloor 2 := by
  exact ⟨by norm_num,fun n x => (pivot n x).1⟩

theorem coefficient_ceiling (C : ℝ) (h : HouseholderSignedPivotNormFloor C) : C ≤ 2 := by
  let x : Fin 2 → ℝ := fun i => if i=0 then 0 else 1
  have hx0 : x 0 = 0 := by simp [x]
  have hx1 : x 1 = 1 := by simp [x,show (1:Fin 2)≠0 by decide]
  have ha : (∑ i : Fin 2, (x i)^2) = 1 := by
    rw [Fin.sum_univ_two]
    norm_num [hx0,hx1]
  let d := ∑ i : Fin 2, (x i)^2
  have he : d = 1 := ha
  have hh := h.2 1 x
  change C*d ≤ ∑ i : Fin 2,
    (if i=0 then x 0+(if 0≤x 0 then 1 else -1)*Real.sqrt d else x i)^2 at hh
  rw [he, Fin.sum_univ_two] at hh
  norm_num [hx0,hx1,show (1:Fin 2)≠0 by decide] at hh ⊢
  exact hh

#print axioms coefficient_ceiling

#print axioms target_bound

end SharpBounds
