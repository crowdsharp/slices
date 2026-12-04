import Goldbach.GridDensityTicks

/-! Upward density rounding, in the same forward order as the verifier. -/
set_option Elab.async false
noncomputable section
namespace Goldbach
namespace LogGridDP
open FixedPoint LogDP

def densityUpperStep (a : ℤ) (p : ℕ) : ℤ := ceilDiv (a*((p : ℤ)-2)) p
def densityUpperLoop (a : ℤ) (ps : List ℕ) : ℤ := ps.foldl densityUpperStep a

theorem densityUpperStep_nonneg {a : ℤ} (ha : 0 ≤ a) {p : ℕ} (hp : 5 ≤ p) :
    0 ≤ densityUpperStep a p := ceilDiv_nonneg_num (mul_nonneg ha (by omega)) (by omega)

theorem densityUpperStep_upper (a : ℤ) {p : ℕ} (hp : 5 ≤ p) :
    (a : ℝ)*(1-2/(p : ℝ)) ≤ (densityUpperStep a p : ℝ) := by
  have hp0 : (0 : ℤ) < p := by omega
  have h := le_ceilDiv (a*((p : ℤ)-2)) hp0
  push_cast at h
  have he : (a : ℝ)*((p : ℝ)-2)/(p : ℝ) = (a : ℝ)*(1-2/(p : ℝ)) := by
    have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hp0)
    field_simp
  exact he.symm.trans_le h

theorem densityUpperStep_le {a : ℤ} (ha : 0 ≤ a) {p : ℕ} (hp : 5 ≤ p) :
    densityUpperStep a p ≤ a := by
  apply (ceilDiv_le_iff_mul (by omega : (0 : ℤ) < p)).mpr
  nlinarith

theorem densityUpperLoop_nonneg {a : ℤ} (ha : 0 ≤ a) (ps : List ℕ)
    (hp : ∀ p ∈ ps, 5 ≤ p) : 0 ≤ densityUpperLoop a ps := by
  induction ps generalizing a with
  | nil => exact ha
  | cons p ps ih =>
    exact ih (densityUpperStep_nonneg ha (hp p (by simp))) (fun q hq => hp q (by simp [hq]))

theorem densityUpperLoop_upper (a : ℤ) (ps : List ℕ) (hp : ∀ p ∈ ps, 5 ≤ p) :
    (a : ℝ)*listDensity ps ≤ (densityUpperLoop a ps : ℝ) := by
  induction ps generalizing a with
  | nil => simp [densityUpperLoop,listDensity]
  | cons p ps ih =>
    have ht : ∀ q ∈ ps, 5 ≤ q := fun q hq => hp q (by simp [hq])
    calc
      _ = ((a : ℝ)*(1-2/(p : ℝ)))*listDensity ps := by simp [listDensity,mul_assoc]
      _ ≤ (densityUpperStep a p : ℝ)*listDensity ps :=
        mul_le_mul_of_nonneg_right (densityUpperStep_upper a (hp p (by simp))) (listDensity_nonneg ps ht)
      _ ≤ _ := ih _ ht

theorem densityUpperLoop_le {a : ℤ} (ha : 0 ≤ a) (ps : List ℕ)
    (hp : ∀ p ∈ ps, 5 ≤ p) : densityUpperLoop a ps ≤ a := by
  induction ps generalizing a with
  | nil => exact le_rfl
  | cons p ps ih =>
    exact (ih (densityUpperStep_nonneg ha (hp p (by simp)))
      (fun q hq => hp q (by simp [hq]))).trans (densityUpperStep_le ha (hp p (by simp)))

theorem density_interval (s : ℤ) (ps : List ℕ) (hps : ps.Nodup) (hp : ∀ p ∈ ps, 5 ≤ p) :
    Contains s ⟨densityLoop s ps,densityUpperLoop s ps⟩ (sieveDensity ps.toFinset) := by
  have hl := densityLoop_lower s ps hp
  have hu := densityUpperLoop_upper s ps hp
  rw [listDensity_eq ps hps] at hl hu
  exact ⟨hl,hu⟩

end LogGridDP
end Goldbach
