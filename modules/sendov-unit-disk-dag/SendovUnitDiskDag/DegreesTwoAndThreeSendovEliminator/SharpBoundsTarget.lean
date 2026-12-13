import SendovUnitDiskDag.Specs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

open scoped Classical

namespace SendovUnitDiskDag.DegreesTwoAndThreeSendovEliminator

private theorem reciprocalLower {z t : ℂ} (hz : ‖z‖ ≤ 1) (ht : ‖t‖ ≤ 1)
    (h : (3 / 2 : ℝ) < ‖z - t‖) : ‖z‖ / 2 ≤ (z * (z - t)⁻¹).re := by
  have hD : 1 + ‖z‖ ≤ ‖z - t‖ ^ 2 := by
    nlinarith only [h, hz, sq_nonneg (‖z - t‖ - 3 / 2)]
  have hT : ‖t‖ ^ 2 ≤ 1 := by
    nlinarith only [ht, mul_nonneg (norm_nonneg t) (sub_nonneg.mpr ht)]
  have hnorm := Complex.normSq_sub z (z - t)
  rw [sub_sub_cancel] at hnorm
  simp only [Complex.normSq_eq_norm_sq] at hnorm
  have hM := mul_nonneg (sub_nonneg.mpr hz) (sub_nonneg.mpr hD)
  have hExp : (z * (z - t)⁻¹).re =
      (z * (starRingEnd ℂ) (z - t)).re / Complex.normSq (z - t) := by
    rw [Complex.inv_def, ← mul_assoc, div_eq_mul_inv]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  rw [hExp]
  have hpos : 0 < Complex.normSq (z - t) := by
    rw [Complex.normSq_eq_norm_sq]
    positivity
  apply (le_div_iff₀ hpos).mpr
  rw [Complex.normSq_eq_norm_sq]
  nlinarith only [hnorm, hT, hM]

private theorem inverseUpper (z v : ℂ) (hz : 0 < ‖z‖) (hv : 1 < ‖v‖) :
    (z * v⁻¹).re < ‖z‖ := by
  calc
    _ ≤ ‖z * v⁻¹‖ := Complex.re_le_norm _
    _ = ‖z‖ * ‖v‖⁻¹ := by rw [norm_mul, norm_inv]
    _ < ‖z‖ * 1 := mul_lt_mul_of_pos_left (inv_lt_one_of_one_lt₀ hv) hz
    _ = ‖z‖ := mul_one _

private theorem cubicCore {z x y w v : ℂ} (hz : ‖z‖ ≤ 1) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1)
    (hp : (z - x) * (z - y) = 3 * ((z - w) * (z - v)))
    (hs : 2 * ((z - x) + (z - y)) = 3 * ((z - w) + (z - v))) :
    ‖z - w‖ ≤ 1 ∨ ‖z - v‖ ≤ 1 := by
  by_contra! hc
  obtain ⟨hw, hv⟩ := hc
  have hpNorm := congrArg (fun t : ℂ => ‖t‖) hp
  simp only [norm_mul, Complex.norm_ofNat] at hpNorm
  have h3 : 3 < ‖z - x‖ * ‖z - y‖ := by
    nlinarith only [hpNorm, hw, hv, mul_pos (sub_pos.mpr hw) (sub_pos.mpr hv)]
  have hx' : (3 / 2 : ℝ) < ‖z - x‖ := by
    have hy2 : ‖z - y‖ ≤ 2 := by linarith only [hz, hy, norm_sub_le z y]
    nlinarith only [h3, mul_nonneg (norm_nonneg (z - x)) (sub_nonneg.mpr hy2)]
  have hy' : (3 / 2 : ℝ) < ‖z - y‖ := by
    have hx2 : ‖z - x‖ ≤ 2 := by linarith only [hz, hx, norm_sub_le z x]
    nlinarith only [h3, mul_nonneg (norm_nonneg (z - y)) (sub_nonneg.mpr hx2)]
  have hz' : 0 < ‖z‖ := by linarith only [hx', hx, norm_sub_le z x]
  have n0 {t : ℂ} (h : 0 < ‖t‖) : t ≠ 0 := norm_pos_iff.mp h
  let a := z - x
  let b := z - y
  let c := z - w
  let d := z - v
  have an : a ≠ 0 := n0 (by dsimp [a]; linarith only [hx'])
  have bn : b ≠ 0 := n0 (by dsimp [b]; linarith only [hy'])
  have cn : c ≠ 0 := n0 (by dsimp [c]; linarith only [hw])
  have dn : d ≠ 0 := n0 (by dsimp [d]; linarith only [hv])
  change a * b = 3 * (c * d) at hp
  change 2 * (a + b) = 3 * (c + d) at hs
  have hrec₁ : a⁻¹ + b⁻¹ = (a + b) / (a * b) := by field_simp; ring
  have hrec₂ : c⁻¹ + d⁻¹ = (c + d) / (c * d) := by field_simp; ring
  have hRec : 2 * (z * a⁻¹ + z * b⁻¹) = z * c⁻¹ + z * d⁻¹ := by
    rw [← mul_add, ← mul_add, hrec₁, hrec₂]
    calc
      _ = z * ((2 * (a + b)) / (a * b)) := by ring
      _ = _ := by rw [hp, hs]; field_simp
  have htwore (t : ℂ) : ((2 : ℂ) * t).re = 2 * t.re := by simp [Complex.mul_re]
  have hre := congrArg Complex.re hRec
  simp only [htwore, Complex.add_re] at hre
  exact (by
    change 2 * ((z * (z - x)⁻¹).re + (z * (z - y)⁻¹).re) =
      (z * (z - w)⁻¹).re + (z * (z - v)⁻¹).re at hre
    linarith only [hre, reciprocalLower hz hx hx', reciprocalLower hz hy hy',
      inverseUpper z (z - w) hz' hw, inverseUpper z (z - v) hz' hv] : False)

private theorem cubicCase {z x y w v : ℂ} (hz : ‖z‖ ≤ 1) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1)
    (hp : ∀ u : ℂ, (u - x) * (u - y) + (u - z) * (u - y) + (u - z) * (u - x) =
      3 * ((u - w) * (u - v))) : ‖z - w‖ ≤ 1 ∨ ‖z - v‖ ≤ 1 := by
  apply cubicCore hz hx hy
  · simpa only [sub_self, zero_mul, add_zero] using hp z
  · linear_combination hp (z + 1) - hp z

theorem deg23_sendov_ok : SendovUnitDiskDag.Specs.DegreesTwoAndThreeSendovEliminatorSpec := by
  intro n z w hn h3 hz hder j
  rcases (show n = 2 ∨ n = 3 by omega) with rfl | rfl
  · have h0 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
    have h1 : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
    have h := hder (w 0)
    change _ = (2 : ℂ) * ∏ r : Fin 1, (w 0 - w r) at h
    simp only [Fin.sum_univ_two, h0, h1, Finset.prod_singleton, Fin.prod_univ_one,
      sub_self, mul_zero] at h
    refine ⟨0, ?_⟩
    fin_cases j
    · change ‖w 0 - z 0‖ ≤ 1
      have he : w 0 - z 0 = (z 1 - z 0) / 2 := by linear_combination (1 / 2 : ℂ) * h
      rw [he, norm_div, Complex.norm_two]
      have hf := norm_sub_le (z 1) (z 0)
      linarith only [hf, hz 0, hz 1]
    · change ‖w 0 - z 1‖ ≤ 1
      have he : w 0 - z 1 = (z 0 - z 1) / 2 := by linear_combination (1 / 2 : ℂ) * h
      rw [he, norm_div, Complex.norm_two]
      have hf := norm_sub_le (z 0) (z 1)
      linarith only [hf, hz 0, hz 1]
  · have h0 : (Finset.univ : Finset (Fin 3)).erase 0 = {1, 2} := by decide
    have h1 : (Finset.univ : Finset (Fin 3)).erase 1 = {0, 2} := by decide
    have h2 : (Finset.univ : Finset (Fin 3)).erase 2 = {0, 1} := by decide
    have hp (u : ℂ) :
        (u - z 1) * (u - z 2) + (u - z 0) * (u - z 2) + (u - z 0) * (u - z 1) =
          3 * ((u - w 0) * (u - w 1)) := by
      simpa [Fin.sum_univ_three, Fin.prod_univ_two, h0, h1, h2, Finset.prod_insert]
        using hder u
    have run (a b c : Fin 3) (hr : ∀ u : ℂ,
        (u - z b) * (u - z c) + (u - z a) * (u - z c) + (u - z a) * (u - z b) =
          3 * ((u - w 0) * (u - w 1))) : ∃ r : Fin (3 - 1), ‖w r - z a‖ ≤ 1 := by
      rcases cubicCase (hz a) (hz b) (hz c) hr with h | h
      · exact ⟨0, by simpa only [norm_sub_rev (w 0) (z a)] using h⟩
      · exact ⟨1, by simpa only [norm_sub_rev (w 1) (z a)] using h⟩
    fin_cases j
    · exact run 0 1 2 hp
    · exact run 1 0 2 (fun u => by linear_combination hp u)
    · exact run 2 0 1 (fun u => by linear_combination hp u)

end SendovUnitDiskDag.DegreesTwoAndThreeSendovEliminator
