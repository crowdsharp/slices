import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Proposition 2.2. The radius comparisons hold even for real denominators.
The separation theorem uses the actual metric on R/Z, not an assumed
Farey separation property. Reducedness is unnecessary once the classes differ. -/
namespace TwinBrunSieve

noncomputable def fareyRadiusStar (Q q : ℝ) : ℝ := (2*Q-q)/(2*q*Q^2)

theorem fareyRadiusStar_pos {Q q : ℝ} (hq : 0 < q) (hqQ : q ≤ Q) :
    0 < fareyRadiusStar Q q := by
  unfold fareyRadiusStar
  have hQ : 0 < Q := lt_of_lt_of_le hq hqQ
  apply div_pos
  · linarith
  · positivity

theorem fareyRadiusStar_gap {Q q r : ℝ} (hQ : Q ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0) :
    1/(q*r) - (fareyRadiusStar Q q + fareyRadiusStar Q r) =
      (Q-q)*(Q-r)/(q*r*Q^2) := by
  unfold fareyRadiusStar
  field_simp
  <;> ring

theorem fareyRadiusStar_sum_le {Q q r : ℝ}
    (hq : 0 < q) (hr : 0 < r) (hqQ : q ≤ Q) (hrQ : r ≤ Q) :
    fareyRadiusStar Q q + fareyRadiusStar Q r ≤ 1/(q*r) := by
  have hQ : 0 < Q := lt_of_lt_of_le hq hqQ
  have hgap := fareyRadiusStar_gap hQ.ne' hq.ne' hr.ne'
  have hnonneg : 0 ≤ (Q-q)*(Q-r)/(q*r*Q^2) :=
    div_nonneg (mul_nonneg (sub_nonneg.mpr hqQ) (sub_nonneg.mpr hrQ)) (by positivity)
  linarith

theorem fareyRadiusStar_inv (Q q : ℝ) :
    (fareyRadiusStar Q q)⁻¹ = 2*q*Q^2/(2*Q-q) := by
  simp [fareyRadiusStar, inv_div]

theorem fareyRadiusStar_double_le_one {Q q : ℝ} (hq : 1 ≤ q) (hqQ : q ≤ Q) :
    2*fareyRadiusStar Q q ≤ 1 := by
  have hqp : 0 < q := by linarith
  have hQ : 1 ≤ Q := hq.trans hqQ
  have hd : 0 < 2*q*Q^2 := by positivity
  have he : 2*fareyRadiusStar Q q = (2*Q-q)/(q*Q^2) := by
    unfold fareyRadiusStar
    ring
  rw [he, div_le_iff₀ (by positivity : 0 < q*Q^2)]
  nlinarith [sq_nonneg (Q-1), mul_nonneg (sub_nonneg.mpr hq) (sq_nonneg Q)]

/-- An integer translate of distinct rational circle classes has nonzero
integer numerator. Consequently its absolute value is at least 1/(qr). -/
theorem rational_translate_separation (a b : ℤ) (q r : ℕ)
    (hq : 0 < q) (hr : 0 < r)
    (hne : ((a : ℝ)/(q : ℝ) : AddCircle (1 : ℝ)) ≠ ((b : ℝ)/(r : ℝ) : AddCircle (1 : ℝ)))
    (k : ℤ) : 1/((q : ℝ)*r) ≤ |(a : ℝ)/q-(b : ℝ)/r-k| := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  let N : ℤ := a*(r : ℤ)-b*(q : ℤ)-k*(q : ℤ)*(r : ℤ)
  have hid : (a : ℝ)/q-(b : ℝ)/r-k = (N : ℝ)/((q : ℝ)*r) := by
    dsimp [N]
    push_cast
    field_simp
    <;> ring
  have hn : N ≠ 0 := by
    intro hzero
    have he : (a : ℝ)/q-(b : ℝ)/r = k := by
      rw [hzero, Int.cast_zero, zero_div] at hid
      linarith
    apply hne
    apply sub_eq_zero.mp
    rw [← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
    exact ⟨k, by simpa using he.symm⟩
  have hn1 : (1 : ℤ) ≤ |N| := by
    have hh := abs_pos.mpr hn
    omega
  have hnR : (1 : ℝ) ≤ |(N : ℝ)| := by exact_mod_cast hn1
  rw [hid, abs_div, abs_of_pos (mul_pos hqR hrR)]
  exact div_le_div_of_nonneg_right hnR (by positivity)

theorem rational_circle_separation (a b : ℤ) (q r : ℕ)
    (hq : 0 < q) (hr : 0 < r)
    (hne : ((a : ℝ)/(q : ℝ) : AddCircle (1 : ℝ)) ≠ ((b : ℝ)/(r : ℝ) : AddCircle (1 : ℝ))) :
    1/((q : ℝ)*r) ≤
      dist ((a : ℝ)/(q : ℝ) : AddCircle (1 : ℝ)) ((b : ℝ)/(r : ℝ) : AddCircle (1 : ℝ)) := by
  rw [dist_eq_norm, ← AddCircle.coe_sub, AddCircle.norm_eq]
  simpa using rational_translate_separation a b q r hq hr hne (round ((a : ℝ)/q-(b : ℝ)/r))

end TwinBrunSieve
