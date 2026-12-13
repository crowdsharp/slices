import MahlerVolumeProductDag.Specs
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open scoped Classical

namespace MahlerVolumeProductDag.PositiveScalingMahlerProductInvarianceAdapter

open scoped Pointwise
open MeasureTheory
theorem pos_scale_mahler_inv_ok : MahlerVolumeProductDag.Specs.PositiveScalingMahlerProductInvarianceAdapterSpec := by
  intro d c K _ hc
  dsimp only
  let B : Set (Fin d → ℝ) := {z | ∃ x ∈ K, z = fun i => c * x i}
  let polar (S : Set (Fin d → ℝ)) : Set (Fin d → ℝ) :=
    {y | ∀ x ∈ S, (∑ i : Fin d, x i * y i) ≤ 1}
  change (volume B).toReal * (volume (polar B)).toReal = (volume K).toReal * (volume (polar K)).toReal
  have hB : B = c • K := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact Set.mem_smul_set.mpr ⟨x, hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, rfl⟩
  have hpolar : polar B = c⁻¹ • polar K := by
    ext y
    constructor
    · intro hy
      refine Set.mem_smul_set.mpr ⟨c • y, ?_, by rw [smul_smul, inv_mul_cancel₀ hc.ne', one_smul]⟩
      intro x hx
      have hz : (fun i => c * x i) ∈ B := ⟨x, hx, rfl⟩
      have hh := hy _ hz
      have he : (∑ i : Fin d, x i * (c • y) i) =
          ∑ i : Fin d, (c * x i) * y i := by
        apply Finset.sum_congr rfl
        intro _ _
        change _ * (c * _) = _
        ring
      rwa [he]
    · rintro ⟨v, hv, rfl⟩ z ⟨x, hx, rfl⟩
      have hh := hv x hx
      have he : (∑ i : Fin d, (c * x i) * (c⁻¹ • v) i) =
          ∑ i : Fin d, x i * v i := by
        apply Finset.sum_congr rfl
        intro _ _
        change (c * _) * (c⁻¹ * _) = _
        field_simp
      rwa [he]
  have scal (a : ℝ) (ha : 0 ≤ a) (S : Set (Fin d → ℝ)) :
      (volume (a • S)).toReal = a^d * (volume S).toReal := by
    rw [Measure.addHaar_smul_of_nonneg volume ha, Module.finrank_pi, Fintype.card_fin,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg ha _)]
  rw [hpolar, hB, scal c hc.le, scal c⁻¹ (inv_nonneg.mpr hc.le), inv_pow]
  have hc' : c^d ≠ 0 := pow_ne_zero _ hc.ne'
  field_simp

end MahlerVolumeProductDag.PositiveScalingMahlerProductInvarianceAdapter
