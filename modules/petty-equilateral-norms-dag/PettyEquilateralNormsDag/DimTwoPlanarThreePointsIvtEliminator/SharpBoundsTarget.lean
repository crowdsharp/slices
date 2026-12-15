import PettyEquilateralNormsDag.Specs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FunProp

open scoped Classical

namespace PettyEquilateralNormsDag.DimTwoPlanarThreePointsIvtEliminator


theorem d2_petty_3pts_ivt_ok : PettyEquilateralNormsDag.Specs.DimTwoPlanarThreePointsIvtEliminatorSpec := by
  intro normF hnorm hscale _ hcont
  let w (t : ℝ) (k : Fin 2) : ℝ := if k = 0 then 1 - 2 * t else t * (1 - t)
  have hw : Continuous w := by
    apply continuous_pi
    intro k
    fin_cases k <;> simp [w] <;> fun_prop
  have hwpos (t : ℝ) : 0 < normF (w t) := by
    refine lt_of_le_of_ne (hnorm (w t)).1 (Ne.symm ?_)
    intro hz
    have h0 := (hnorm (w t)).2.mp hz 0
    have h1 := (hnorm (w t)).2.mp hz 1
    simp [w] at h0 h1
    have ht : t = 1 / 2 := by linarith
    rw [ht] at h1
    norm_num at h1
  let v (t : ℝ) (k : Fin 2) : ℝ := w t k / normF (w t)
  have hv : Continuous v := by
    apply continuous_pi
    intro k
    exact ((continuous_apply k).comp hw).div (hcont.comp hw) fun t => (hwpos t).ne'
  have hunit (t : ℝ) : normF (v t) = 1 := by
    have h : v t = (fun k => (normF (w t))⁻¹ * w t k) := by
      funext k
      simp only [v, div_eq_mul_inv, mul_comm]
    rw [h, hscale, abs_of_pos (inv_pos.mpr (hwpos t)), inv_mul_cancel₀ (hwpos t).ne']
  have hwopp : w 1 = fun k => (-1 : ℝ) * w 0 k := by
    funext k
    fin_cases k <;> norm_num [w]
  have hnormopp : normF (w 1) = normF (w 0) := by
    rw [hwopp, hscale]
    norm_num
  have hvopp (k : Fin 2) : v 1 k = -v 0 k := by
    have he : w 1 k = (-1 : ℝ) * w 0 k := congrFun hwopp k
    simp only [v, hnormopp, he, neg_mul, one_mul, neg_div]
  let D (t : ℝ) : ℝ := normF (fun k => v t k - v 0 k)
  have hD : Continuous D :=
    hcont.comp (continuous_pi (fun k => ((continuous_apply k).comp hv).sub continuous_const))
  have hzero : D 0 = 0 := (hnorm _).2.mpr (fun k => sub_self (v 0 k))
  have htwo : D 1 = 2 := by
    change normF (fun k => v 1 k - v 0 k) = 2
    have heq : (fun k => v 1 k - v 0 k) = (fun k => (-2 : ℝ) * v 0 k) := by
      funext k
      rw [hvopp]
      linarith
    rw [heq, hscale, hunit]
    norm_num
  have hm : (1 : ℝ) ∈ Set.Icc (D 0) (D 1) := by
    rw [hzero, htwo]
    norm_num
  obtain ⟨t, _, ht⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hD.continuousOn hm
  have hsymm (a b : Fin 2 → ℝ) :
      normF (fun k => b k - a k) = normF (fun k => a k - b k) := by
    have he : (fun k => b k - a k) = (fun k => (-1 : ℝ) * (a k - b k)) := by
      funext k
      linarith
    rw [he, hscale]
    norm_num
  let pts : Fin 3 → Fin 2 → ℝ := ![fun _ => 0, v 0, v t]
  have hnegative (s : ℝ) : normF (fun k => -v s k) = 1 := by
    simpa only [zero_sub, sub_zero, hunit] using hsymm (v s) (fun _ => 0)
  have h12 : normF (fun k => v 0 k - v t k) = 1 :=
    (hsymm (v t) (v 0)).trans ht
  refine ⟨pts, ?_⟩
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp [pts, hnegative, h12, hunit, ht, D] at hij ⊢

end PettyEquilateralNormsDag.DimTwoPlanarThreePointsIvtEliminator
