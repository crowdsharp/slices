import KlsIsoperimetricDag.Specs
import Mathlib.MeasureTheory.Integral.Bochner.Set

open scoped Classical

namespace KlsIsoperimetricDag.ZeroLipschitzConstantFunctionKlsEliminator


theorem zero_lipschitz_kls_ok : KlsIsoperimetricDag.Specs.ZeroLipschitzConstantFunctionKlsEliminatorSpec := by

  intro d K f _hd hc hvol hl
  have hne : K.Nonempty := by
    by_contra! he
    rw [he] at hvol
    simp at hvol
  obtain ⟨p,hp⟩ := hne
  have he (x) (hx : x ∈ K) : f x = f p := by
    have h := hl x hx p hp
    have hz : |f x - f p| = 0 := le_antisymm h (abs_nonneg _)
    exact sub_eq_zero.mp (abs_eq_zero.mp hz)
  have hmean : (∫ y in K, f y) = f p := by
    rw [MeasureTheory.setIntegral_congr_fun hc.isClosed.measurableSet he,
      MeasureTheory.setIntegral_const]
    change (MeasureTheory.volume K).toReal • f p = f p
    rw [hvol,one_smul]
  rw [hmean]
  have hPoint (x) (hx : x ∈ K) : (f x - f p)^2 = (fun _ : Fin d → ℝ => (0 : ℝ)) x := by
    rw [he x hx]
    simp
  rw [MeasureTheory.setIntegral_congr_fun hc.isClosed.measurableSet hPoint]
  simp


end KlsIsoperimetricDag.ZeroLipschitzConstantFunctionKlsEliminator
