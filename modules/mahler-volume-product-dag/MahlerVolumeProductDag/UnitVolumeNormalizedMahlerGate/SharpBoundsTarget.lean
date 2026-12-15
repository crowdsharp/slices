import MahlerVolumeProductDag.Specs
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp

open scoped Classical

namespace MahlerVolumeProductDag.UnitVolumeNormalizedMahlerGate

open scoped Pointwise
open MeasureTheory
theorem unit_vol_mahler_gate_ok : MahlerVolumeProductDag.Specs.UnitVolumeNormalizedMahlerGateSpec := by
  intro scaling normalized d K hd hcompact hconvex hzero hsym
  let v := (MeasureTheory.volume K).toReal
  have hv : 0 < v := ENNReal.toReal_pos
    (Measure.measure_pos_of_nonempty_interior MeasureTheory.volume ⟨0, hzero⟩).ne'
    hcompact.measure_ne_top
  let a := v ^ (-1 / (d : ℝ))
  have ha : 0 < a := Real.rpow_pos_of_pos hv _
  let Ka := a • K
  have hca : IsCompact Ka := hcompact.smul a
  have hcva : Convex ℝ Ka := hconvex.smul a
  have hza : (0 : Fin d → ℝ) ∈ interior Ka := by
    dsimp only [Ka]
    rw [interior_smul₀ ha.ne']
    exact Set.mem_smul_set.mpr ⟨0, hzero, smul_zero _⟩
  have hsa : ∀ x ∈ Ka, (-x) ∈ Ka := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Set.mem_smul_set.mp hx
    exact Set.mem_smul_set.mpr ⟨-y, hsym y hy, by simp⟩
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  have hapow : a^d = v⁻¹ := by
    dsimp only [a]
    rw [← Real.rpow_mul_natCast hv.le,
      show (-1 / (d : ℝ)) * (d : ℝ) = -1 by field_simp,
      Real.rpow_neg_one]
  have hvol : (MeasureTheory.volume Ka).toReal = 1 := by
    dsimp only [Ka]
    rw [Measure.addHaar_smul_of_nonneg MeasureTheory.volume ha.le,
      Module.finrank_pi, Fintype.card_fin, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg ha.le _), hapow]
    exact inv_mul_cancel₀ hv.ne'
  have hBound := normalized d Ka hd hca hcva hza hsa hvol
  have heq : ({z | ∃ x ∈ K, z = fun i => a * x i} : Set (Fin d → ℝ)) = Ka := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact Set.mem_smul_set.mpr ⟨x, hx, rfl⟩
    · intro hz
      obtain ⟨x, hx, h⟩ := Set.mem_smul_set.mp hz
      exact ⟨x, hx, h.symm⟩
  have hscale := scaling d a K (by omega) ha
  dsimp only at hscale
  rw [heq, hvol, one_mul] at hscale
  exact hBound.trans_eq hscale

end MahlerVolumeProductDag.UnitVolumeNormalizedMahlerGate
