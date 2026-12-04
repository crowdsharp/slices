import Goldbach.GridArrayCertificates
import Goldbach.FullLevelSelberg

/-! The source's forward density loop and its final multiply/divide step
are downward certificates for the normalized arithmetic denominator. -/
set_option Elab.async false
noncomputable section
namespace Goldbach
namespace LogGridDP
open FixedPoint InPlaceDP LogDP ArithmeticSupports

def densityStep (a : ℤ) (p : ℕ) : ℤ := a*((p : ℤ)-2)/(p : ℤ)
def densityLoop (a : ℤ) (ps : List ℕ) : ℤ := ps.foldl densityStep a
def listDensity (ps : List ℕ) : ℝ := (ps.map (fun p => 1-2/(p : ℝ))).prod

theorem densityStep_nonneg {a : ℤ} (ha : 0 ≤ a) {p : ℕ} (hp : 5 ≤ p) : 0 ≤ densityStep a p := by
  apply Int.ediv_nonneg (mul_nonneg ha (by omega)) (by omega)

theorem densityStep_lower (a : ℤ) {p : ℕ} (hp : 5 ≤ p) :
    (densityStep a p : ℝ) ≤ (a : ℝ)*(1-2/(p : ℝ)) := by
  have hp0 : (0 : ℤ) < p := by omega
  have h := floorDiv_le (a*((p : ℤ)-2)) hp0
  push_cast at h
  have he : (a : ℝ)*((p : ℝ)-2)/(p : ℝ) = (a : ℝ)*(1-2/(p : ℝ)) := by
    have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hp0)
    field_simp
  exact h.trans_eq he

theorem listDensity_nonneg (ps : List ℕ) (hp : ∀ p ∈ ps, 5 ≤ p) : 0 ≤ listDensity ps := by
  induction ps with
  | nil => simp [listDensity]
  | cons p ps ih =>
    have h1 := (density_factor_pos (p := p) (by have := hp p (by simp); omega)).le
    simpa only [listDensity,List.map_cons,List.prod_cons] using
      mul_nonneg h1 (ih (fun q hq => hp q (by simp [hq])))

theorem densityLoop_nonneg {a : ℤ} (ha : 0 ≤ a) (ps : List ℕ) (hp : ∀ p ∈ ps, 5 ≤ p) :
    0 ≤ densityLoop a ps := by
  induction ps generalizing a with
  | nil => exact ha
  | cons p ps ih =>
    exact ih (densityStep_nonneg ha (hp p (by simp))) (fun q hq => hp q (by simp [hq]))

theorem densityLoop_lower (a : ℤ) (ps : List ℕ) (hp : ∀ p ∈ ps, 5 ≤ p) :
    (densityLoop a ps : ℝ) ≤ (a : ℝ)*listDensity ps := by
  induction ps generalizing a with
  | nil => simp [densityLoop,listDensity]
  | cons p ps ih =>
    have ht : ∀ q ∈ ps, 5 ≤ q := fun q hq => hp q (by simp [hq])
    calc
      _ ≤ (densityStep a p : ℝ)*listDensity ps := ih _ ht
      _ ≤ ((a : ℝ)*(1-2/(p : ℝ)))*listDensity ps :=
        mul_le_mul_of_nonneg_right (densityStep_lower a (hp p (by simp))) (listDensity_nonneg ps ht)
      _ = _ := by simp [listDensity,mul_assoc]

theorem listDensity_eq (ps : List ℕ) (hps : ps.Nodup) : listDensity ps = sieveDensity ps.toFinset := by
  induction ps with
  | nil => simp [listDensity,sieveDensity]
  | cons p ps ih =>
    have hn : p ∉ ps.toFinset := by simpa using (List.nodup_cons.mp hps).1
    rw [List.toFinset_cons,sieveDensity_insert hn]
    change (1-2/(p : ℝ))*listDensity ps = _
    rw [ih (List.nodup_cons.mp hps).2]

theorem densityLoop_certificate (s : ℤ) (hs : 0 < s) (ps : List ℕ) (hps : ps.Nodup)
    (hp : ∀ p ∈ ps, 5 ≤ p) :
    0 ≤ densityLoop s ps ∧ (densityLoop s ps : ℝ)/(s : ℝ) ≤ sieveDensity ps.toFinset := by
  refine ⟨densityLoop_nonneg hs.le ps hp,?_⟩
  apply (div_le_iff₀ (by exact_mod_cast hs : (0 : ℝ) < s)).mpr
  have h := densityLoop_lower s ps hp
  rw [listDensity_eq ps hps] at h
  simpa only [mul_comm] using h

theorem normalizedJ_eq_density_J {P : Finset ℕ} (hp : ∀ p ∈ P, p.Prime) (W : ℝ) :
    normalizedJ P W = sieveDensity P*J P W := by
  unfold normalizedJ
  rw [supportSum_eq_divisorSum hp]
  rfl

theorem normalized_ticks (s v j : ℤ) (hs : 0 < s) (hj : 0 ≤ j)
    {P : Finset ℕ} (hp : ∀ p ∈ P, p.Prime ∧ 5 ≤ p) {W : ℝ}
    (hV : (v : ℝ)/(s : ℝ) ≤ sieveDensity P) (hJ : (j : ℝ)/(s : ℝ) ≤ J P W) :
    ((v*j/s : ℤ) : ℝ)/(s : ℝ) ≤ normalizedJ P W := by
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  rw [normalizedJ_eq_density_J (fun p h => (hp p h).1)]
  calc
    _ ≤ (((v : ℝ)*(j : ℝ))/(s : ℝ))/(s : ℝ) := by
      apply div_le_div_of_nonneg_right _ hsR.le
      simpa only [Int.cast_mul] using floorDiv_le (v*j) hs
    _ = ((v : ℝ)/(s : ℝ))*((j : ℝ)/(s : ℝ)) := by ring
    _ ≤ sieveDensity P*J P W := mul_le_mul hV hJ
      (div_nonneg (by exact_mod_cast hj) hsR.le)
      (sieveDensity_pos (fun p h => by have := (hp p h).2; omega)).le

theorem normalized_full_product {P : Finset ℕ} (hp : ∀ p ∈ P, p.Prime ∧ 5 ≤ p)
    {W : ℝ} (hW : (primeProduct P : ℝ) ≤ W) : normalizedJ P W = 1 := by
  rw [normalizedJ_eq_density_J (fun p h => (hp p h).1)]
  unfold J
  rw [divisorSum_full_level (fun p h => (hp p h).1) _ hW]
  exact density_euler_identity (fun p h => by have := (hp p h).2; omega)

end LogGridDP
end Goldbach
