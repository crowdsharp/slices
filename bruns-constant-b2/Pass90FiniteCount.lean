import Pass90FiniteEnergy
import Pass90FiniteLoss

namespace TwinBrunSieve.Certificate90Fourier
open Filter Topology Certificate76
open scoped BigOperators
open private center_mod_sifted from Pass90FullWindow

theorem finite_denominator_times_count {x y : ℝ} (hy : 0<y) (hQ : 3≤regularQ y)
    (hn : (twinPrimeInterval x y).Nonempty) (hLoss : finiteLoss x y (regularQ y)≤321/10000) :
    let T := ((centers x y (regularQ y)).card:ℝ)
    T^2/(y/6)*(weightedFiveRoughJ regularTheta (regularQ y)+finiteExtraMass (regularQ y)) ≤ T := by
  intro T
  let Q := regularQ y
  let S := centers x y Q
  let W := finiteWeight Q
  have hg := weighted_farey_energy (by linarith : 1≤regularQ y) S (center_mod_sifted hQ)
  rw [← finite_weight_sum (regularQ_positive hy).le,Finset.mul_sum]
  apply le_trans _ hg
  apply Finset.sum_le_sum
  intro j _
  have h := finite_origin_energy hy hQ hn hLoss j.property
  have hh := mul_le_mul_of_nonneg_left h (fiveRoughSieve_positive_on_moduli j.property).le
  change T^2/(y/6)*((fiveRoughSieve j.val:ℝ)*W j.val) ≤ _
  rw [mul_left_comm]
  exact hh

theorem finite_sifted_bound {x y : ℝ} (hy : 0<y) (hQ : 3≤regularQ y) (hn : (twinPrimeInterval x y).Nonempty) (hLoss : finiteLoss x y (regularQ y)≤321/10000)
    {D : ℝ} (hD : 0<D) (hcert : D≤(4/actualSieveA2)*(weightedFiveRoughJ regularTheta (regularQ y)+finiteExtraMass (regularQ y))) :
    ((centers x y (regularQ y)).card:ℝ) ≤ 8*twinConstant*y/D := by
  let T := ((centers x y (regularQ y)).card:ℝ)
  have hC := twinConstant_pos
  let Y := y/6
  let J := weightedFiveRoughJ regularTheta (regularQ y)+finiteExtraMass (regularQ y)
  have hY : 0<Y := div_pos hy (by norm_num)
  have ha : 0<actualSieveA2 := laurent_leading_coefficient_pos
  have hscale : 4/actualSieveA2=48*twinConstant := by
    rw [actualSieveA2,laurent_leading_coefficient]; simp [div_eq_mul_inv] <;> ring
  have hmain : D ≤ (48*twinConstant)*J := by
    rwa [← hscale]
  have hcount := finite_denominator_times_count hy hQ hn hLoss
  change T^2/Y*J ≤ T at hcount
  by_cases hz : T=0
  · change T≤_; rw [hz]; positivity
  · have hT := lt_of_le_of_ne (show 0≤T from Nat.cast_nonneg _) (Ne.symm hz)
    have hprod : T*J≤Y := by
      apply (le_of_mul_le_mul_left (a:=T) _ hT)
      have hh := mul_le_mul_of_nonneg_right hcount hY.le
      rw [div_mul_eq_mul_div,div_mul_cancel₀ _ hY.ne'] at hh
      nlinarith only [hh]
    apply (le_div_iff₀ hD).mpr
    have h1 := mul_le_mul_of_nonneg_left hmain hT.le
    have h2 := mul_le_mul_of_nonneg_left hprod (show 0≤48*twinConstant by positivity)
    dsimp [Y] at h2
    change T*D ≤ _
    calc
      _ ≤ T*(48*twinConstant*J) := h1
      _ = 48*twinConstant*(T*J) := by ring
      _ ≤ _ := h2
      _ = _ := by ring
end TwinBrunSieve.Certificate90Fourier
