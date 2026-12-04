import Goldbach.IntervalEndpointBounds
import Goldbach.CornerAssembly

/-! Discharge every corner evaluator guard uniformly on the admitted inputs. -/
namespace Goldbach
namespace RankinSeries
namespace Corner
open FixedPoint Logarithm Evaluation PrimeTable

theorem startNat_lt_table {Q : Interval} (hbranch : startInt Q < 20000) : startNat Q < 20000 := by
  have he := startNat_cast Q
  omega

theorem node_endpoint_bounds {Q : Interval} (hbranch : startInt Q < 20000)
    {j : ℕ} (hj : j ≤ 30) : (10^15 : ℤ) ≤ (node Q j).lo ∧ (node Q j).hi ≤ 18*10^15 := by
  have hs : (0 : ℤ) < 10^15 := by norm_num
  have hn := startNat_ge Q
  have hn20 := startNat_lt_table hbranch
  let L := lnInteger (startNat Q)
  have hl : 4*10^15 ≤ L.lo := lnInteger_lo_ge_four hn
  have hh : L.hi ≤ 12*10^15 := (lnInteger_bounds_small (by omega) hn20.le).2
  have ho : L.lo ≤ L.hi := contains_ordered (lnInteger_sound (show 0 < startNat Q by omega))
  let R := rational (10^15) (j : ℤ) 30
  have hr := rational_unit_bounds hs (by norm_num : (0 : ℤ) < 30)
    (show (0 : ℤ) ≤ j by omega) (show (j : ℤ) ≤ 30 by omega)
  have hro : R.lo ≤ R.hi := contains_ordered (rational_sound (10^15) (j : ℤ) (by norm_num : (0 : ℤ) < 30))
  change 0 ≤ R.lo ∧ R.hi ≤ 10^15 at hr
  have hK : (9*10^15 : ℤ) ≤ log20k.lo ∧ log20k.hi ≤ 10*10^15 := by
    rw [log20k_eq]; norm_num
  have hKo : log20k.lo ≤ log20k.hi := contains_ordered log20k_sound
  have hDl : -(3*10^15 : ℤ) ≤ (sub log20k L).lo ∧ (sub log20k L).lo ≤ 6*10^15 := by
    dsimp only [sub]
    constructor <;> omega
  have hDh : -(3*10^15 : ℤ) ≤ (sub log20k L).hi ∧ (sub log20k L).hi ≤ 6*10^15 := by
    dsimp only [sub]
    constructor <;> omega
  have hm := mulCode_signed_box hs (by norm_num : -(3*10^15 : ℤ) ≤ 0)
    (by norm_num : (0 : ℤ) ≤ 6*10^15) hDl hDh ⟨hr.1,hro.trans hr.2⟩ ⟨hr.1.trans hro,hr.2⟩
  change (10^15 : ℤ) ≤ L.lo+(mulCode (10^15) (sub log20k L) R).lo ∧
    L.hi+(mulCode (10^15) (sub log20k L) R).hi ≤ 18*10^15
  constructor <;> omega

theorem node_lo_positive {Q : Interval} (hbranch : startInt Q < 20000)
    {j : ℕ} (hj : j ≤ 30) : 0 < (node Q j).lo :=
  lt_of_lt_of_le (by norm_num) (node_endpoint_bounds hbranch hj).1

theorem node_upper_expBounds {Q : Interval} (hbranch : startInt Q < 20000)
    {j : ℕ} (hj : j ≤ 30) : ExpBounds (point (node Q j).hi) := by
  have hb := node_endpoint_bounds hbranch hj
  have ho := contains_ordered (node_sound Q j)
  have h : |(node Q j).hi| ≤ 10^31 := by
    rw [abs_of_nonneg (by omega : 0 ≤ (node Q j).hi)]
    omega
  exact ⟨h,h⟩

theorem exponentUnits_bounds {A Q : Interval} (hAord : A.lo ≤ A.hi)
    (hAlo : 0 ≤ A.lo) (hAhi : A.hi ≤ 4*10^15) (hbranch : startInt Q < 20000)
    {j : ℕ} (hj : j ≤ 30) : 0 ≤ exponentUnits A (node Q j) ∧
      exponentUnits A (node Q j) ≤ 4*10^15 := by
  have hl := (node_endpoint_bounds hbranch hj).1
  have hp := node_lo_positive hbranch hj
  have he : exponentUnits A (node Q j) = ceilDiv (A.hi*10^15) (node Q j).lo := by
    simp only [exponentUnits,divCode,point,if_pos hp,divPositiveCode,if_pos hAlo]
  rw [he]
  constructor
  · exact ceilDiv_nonneg_num (by have hh := hAlo.trans hAord; positivity) hp
  · apply (ceilDiv_le_iff_mul hp).mpr
    have h1 := mul_le_mul_of_nonneg_right hAhi (by norm_num : (0 : ℤ) ≤ 10^15)
    have h2 := mul_le_mul_of_nonneg_left hl (by norm_num : (0 : ℤ) ≤ 4*10^15)
    exact h1.trans h2

theorem powerInput_endpoint_bounds {p : ℕ} (h5 : 5 ≤ p) (h20 : p ≤ 20000)
    {s : ℤ} (hs0 : 0 ≤ s) (hs4 : s ≤ 4*10^15) :
    0 ≤ (powerInput p s).lo ∧ (powerInput p s).hi ≤ 48*10^15 := by
  have hl := lnInteger_bounds_small h5 h20
  unfold powerInput
  rw [mulCode,if_pos ⟨hl.1,hs0⟩]
  constructor
  · exact Int.ediv_nonneg (mul_nonneg hl.1 hs0) (by norm_num)
  · apply (ceilDiv_le_iff_mul (by norm_num : (0 : ℤ) < 10^15)).mpr
    have hm := mul_le_mul hl.2 hs4 hs0 (by norm_num : (0 : ℤ) ≤ 12*10^15)
    convert hm using 1

theorem powerInput_expBounds {p : ℕ} (h5 : 5 ≤ p) (h20 : p ≤ 20000)
    {s : ℤ} (hs0 : 0 ≤ s) (hs4 : s ≤ 4*10^15) : ExpBounds (powerInput p s) := by
  have hb := powerInput_endpoint_bounds h5 h20 hs0 hs4
  have ho := contains_ordered (powerInput_sound (show 0 < p by omega) s)
  constructor
  · rw [abs_of_nonneg hb.1]
    omega
  · rw [abs_of_nonneg (hb.1.trans ho)]
    omega

theorem checks_certified {A Q : Interval} (hAord : A.lo ≤ A.hi)
    (hAlo : 0 ≤ A.lo) (hAhi : A.hi ≤ 4*10^15) (hbranch : startInt Q < 20000)
    {j : ℕ} (hj : j < 30) : Checks A Q j := by
  refine ⟨node_lo_positive hbranch hj.le,node_upper_expBounds hbranch (by omega),?_⟩
  intro p hp
  have hm := mem_cornerPrimes.mp hp
  have hs := exponentUnits_bounds hAord hAlo hAhi hbranch hj.le
  exact powerInput_expBounds hm.2.1 hm.1.le hs.1 hs.2

theorem checks_grid {i : ℕ} (hi : i < 16) {Q : Interval}
    (hbranch : startInt Q < 20000) {j : ℕ} (hj : j < 30) : Checks (alphaInput i) Q j :=
  checks_certified (contains_ordered (alphaInput_sound i))
    (alphaInput_assertions hi).1 (alphaInput_assertions hi).2 hbranch hj

end Corner
end RankinSeries
end Goldbach
