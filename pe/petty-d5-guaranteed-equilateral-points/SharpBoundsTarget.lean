import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open scoped Classical

namespace SharpBounds

/-- Interdisciplinary Open-Problem Frontier Constant — 5-Dimensional Normed Space Universal Equilateral Lower Bound (∀ Norm on ℝ⁵, e(X) ≥ C) (`petty-d5-guaranteed-equilateral-points`):
    Largest integer C of pairwise unit-distance points guaranteed to exist in every 5-dimensional real normed space. -/
def PettyD5GuaranteedEquilateralPointsBound (C : ℝ) : Prop :=
  2 ≤ C ∧
  ∃ m : ℕ, C ≤ (m : ℝ) ∧
    ∀ (normF : (Fin 5 → ℝ) → ℝ),
      (∀ x : Fin 5 → ℝ, 0 ≤ normF x ∧ (normF x = 0 ↔ ∀ k, x k = 0)) →
      (∀ (c : ℝ) (x : Fin 5 → ℝ), normF (fun k => c * x k) = |c| * normF x) →
      (∀ x y : Fin 5 → ℝ, normF (fun k => x k + y k) ≤ normF x + normF y) →
      Continuous normF →
      ∃ pts : Fin m → Fin 5 → ℝ,
        ∀ i j : Fin m, i ≠ j → normF (fun k => pts i k - pts j k) = 1

end SharpBounds

namespace SharpBounds

theorem target_bound : PettyD5GuaranteedEquilateralPointsBound (3) := by
  refine ⟨by norm_num,3,by norm_num,?_⟩
  intro F hF hom tri cont
  let z (t : ℝ) (j : Fin 5) := if j=0 then t else if j=1 then 1-t^2 else 0
  have hn (t : ℝ) : F (z t) ≠ 0 := by
    intro he
    have h := (hF _).2.mp he
    have ht := h 0
    have hs := h 1
    simp [z] at ht
    norm_num [z,ht] at hs
  have cz : Continuous z := continuous_pi (fun j => by
    by_cases h : j=0 <;> by_cases k : j=1 <;> simp [z,h,k] <;> fun_prop)
  let P (t : ℝ) (j : Fin 5) := (F (z t))⁻¹ * z t j
  have cp : Continuous P := continuous_pi (fun j => ((cont.comp cz).inv₀ hn).mul ((continuous_apply j).comp cz))
  have unit (t : ℝ) : F (P t) = 1 := by
    rw [show P t = (fun k => (F (z t))⁻¹ * z t k) from rfl,hom,abs_of_nonneg (inv_nonneg.mpr (hF _).1),inv_mul_cancel₀ (hn t)]
  have negF (x : Fin 5 → ℝ) : F (-x) = F x := by
    change F (fun k => -x k) = F x
    simpa using hom (-1) x
  have negz : z (-1) = -z 1 := by ext j; by_cases h : j=0 <;> by_cases k : j=1 <;> norm_num [z,h,k]
  have negp : P (-1) = -P 1 := by
    ext j
    simp only [P,negz,negF,Pi.neg_apply,mul_neg]
  let g (t : ℝ) := F (fun k => P 1 k - P t k)
  have cg : Continuous g := cont.comp (continuous_pi (fun k => continuous_const.sub ((continuous_apply k).comp cp)))
  have gl : g (-1) = 2 := by
    change F (fun k => P 1 k - P (-1) k) = 2
    rw [negp,show (fun k => P 1 k - (-P 1) k) = (fun k => 2 * P 1 k) by ext k; simp [two_mul],hom,unit]
    norm_num
  have gr : g 1 = 0 := (hF _).2.mpr (by simp)
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc' (a:=(-1:ℝ)) (b:=1) (by norm_num) cg.continuousOn (show 1 ∈ Set.Icc (g 1) (g (-1)) by rw [gl,gr]; constructor <;> norm_num)
  let pts (i : Fin 3) : Fin 5 → ℝ := if i=0 then 0 else if i=1 then P 1 else P t
  have rev (x y : Fin 5 → ℝ) : F (fun k => x k-y k) = F (fun k => y k-x k) := by
    rw [show (fun k => x k-y k) = -(fun k => y k-x k) by ext k; simp]
    exact negF _
  have forward (i j : Fin 3) (hij : i<j) : F (fun k => pts i k - pts j k) = 1 := by
    fin_cases i <;> fin_cases j <;> norm_num at hij <;> simp [pts] <;> first | exact (negF _).trans (unit _) | exact he
  refine ⟨pts,fun i j h => ?_⟩
  rcases lt_or_gt_of_ne h with h|h
  · exact forward i j h
  · exact (rev _ _).trans (forward j i h)

end SharpBounds

#print axioms SharpBounds.target_bound
