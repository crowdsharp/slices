import AmbidextrousSofaDag.Specs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring.Basic

open scoped Classical

namespace AmbidextrousSofaDag.AxisRectangleSubUnitAreaEliminator


theorem rect_sofa_sub1645_ok : AmbidextrousSofaDag.Specs.AxisRectangleSubUnitAreaEliminatorSpec := by
  intro a b c d hab hcd
  dsimp
  rintro ⟨tx, ty, _, _, _, _, _, _, hfit⟩
  let z (x y : ℝ) : Fin 2 → ℝ := fun i => if i = 0 then x else y
  let q := Real.sqrt 2 / 2
  have hq : 0 < q := div_pos (Real.sqrt_pos.mpr (by norm_num)) (by norm_num)
  have hangle : -(Real.pi / 2) * (1 / 2 : ℝ) = -(Real.pi / 4) := by ring
  have hangle' : Real.pi / 2 * (2 : ℝ)⁻¹ = Real.pi / 4 := by ring
  have hxBound (x y : ℝ) (hx : a ≤ x ∧ x ≤ b) (hy : c ≤ y ∧ y ≤ d) :
      (q * x + q * y + tx (1 / 2) ≤ 1 ∧ -q * x + q * y + ty (1 / 2) ≤ 1) ∧
      (0 ≤ -q * x + q * y + ty (1 / 2) ∨ 0 ≤ q * x + q * y + tx (1 / 2)) := by
    have h := hfit (1 / 2) (by norm_num : (1 / 2 : ℝ) ∈ Set.Icc 0 1) (z x y)
      (by simp [z, hx.1, hx.2, hy.1, hy.2])
    simpa [z, q, hangle, hangle', Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four,
      Real.sin_pi_div_four, neg_mul, sub_neg_eq_add] using And.intro h.1 h.2.1
  have hmaxX := (hxBound b d ⟨hab.le, le_rfl⟩ ⟨hcd.le, le_rfl⟩).1.1
  have hmaxY := (hxBound a d ⟨le_rfl, hab.le⟩ ⟨hcd.le, le_rfl⟩).1.2
  have hmid := (hxBound ((a + b) / 2) c ⟨by linarith, by linarith⟩ ⟨le_rfl, hcd.le⟩).2
  let u := (b - a) / 2 + (d - c)
  have hu : 0 ≤ u := by dsimp [u]; linarith
  have hqu : q * u ≤ 1 := by
    dsimp [u]
    rcases hmid with hy | hx
    · linarith only [hy, hmaxY]
    · linarith only [hx, hmaxX]
  have hq₂ : q * Real.sqrt 2 = 1 := by
    dsimp [q]
    nlinarith [Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ))]
  have hub : u ≤ Real.sqrt 2 := le_of_mul_le_mul_left (hqu.trans_eq hq₂.symm) hq
  have hsq : u ^ 2 ≤ 2 := by
    simpa only [← sq, Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ))] using mul_self_le_mul_self hu hub
  have harea : (b - a) * (d - c) ≤ 1 := by
    dsimp [u] at hsq
    nlinarith only [hsq, sq_nonneg ((b - a) / 2 - (d - c))]
  have hbox : {p : Fin 2 → ℝ | a ≤ p 0 ∧ p 0 ≤ b ∧ c ≤ p 1 ∧ p 1 ≤ d} =
      Set.Icc (z a c) (z b d) := by
    ext p
    simp [Set.mem_Icc, Pi.le_def, Fin.forall_fin_two, z, and_assoc, and_left_comm]
  have hle : z a c ≤ z b d := by
    intro i
    by_cases h : i = 0 <;> simp [z, h, hab.le, hcd.le]
  rw [hbox, Real.volume_Icc_pi_toReal hle, Fin.prod_univ_two]
  simp only [z, ite_true, show (1 : Fin 2) ≠ 0 by decide, ite_false]
  linarith

end AmbidextrousSofaDag.AxisRectangleSubUnitAreaEliminator
