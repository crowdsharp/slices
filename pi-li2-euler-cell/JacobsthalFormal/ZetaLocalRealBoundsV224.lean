import JacobsthalFormal.ZetaLocalRemainderBoundV224
import JacobsthalFormal.ZetaLogDerivativePositivityV224

/-! Signed zero contributions and real-part upper bounds for the actual
negative logarithmic derivative in the right half-plane. -/
set_option autoImplicit false
namespace JacobsthalFormal
open Set Metric
open scoped BigOperators
noncomputable section

def zetaLocalRemainderCoefficient : ℝ := 288+(5/4:ℝ)/Real.log (6/5)

/-- An actual zeta zero cannot lie to the right of one. -/
theorem zetaZero_re_le_one {a : ℂ} (ha : riemannZeta a = 0) : a.re ≤ 1 := by
  by_contra h
  exact riemannZeta_ne_zero_of_one_lt_re (lt_of_not_ge h) ha

/-- Every local zero term has nonnegative real part at Re(s)>1. -/
theorem zetaLocalZeroTerm_re_nonneg {c s a : ℂ} {r : ℝ}
    (hs : 1 < s.re) (ha : a ∈ zetaDiskZeros c r) :
    0 ≤ ((zetaZeroMultiplicity a:ℂ)/(s-a)).re := by
  have har := zetaZero_re_le_one ((mem_zetaDiskZeros c a r).mp ha).2.2
  rw [Complex.div_re]
  simp only [Complex.natCast_re, Complex.natCast_im, Complex.sub_re,
    zero_mul, zero_div, add_zero]
  exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith))
    (Complex.normSq_nonneg _)

/-- At height t, the point sigma+it is in the unit disk about 2+it
whenever 1<=sigma<=2. -/
theorem zetaVerticalPoint_mem_unit {σ : ℝ} (hσ : 1 ≤ σ) (hσ2 : σ ≤ 2) (t : ℝ) :
    (σ:ℂ)+Complex.I*t ∈ closedBall ((2:ℂ)+Complex.I*t) 1 := by
  rw [mem_closedBall_iff_norm]
  have he : ((σ:ℂ)+Complex.I*t)-((2:ℂ)+Complex.I*t) = ((σ-2:ℝ):ℂ) := by
    push_cast
    ring
  rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
  linarith

/-- Dropping the nonnegative zero contributions gives an unconditional
real-part upper bound for the actual logarithmic derivative. -/
theorem zetaNegativeLogDerivative_local_re_upper {σ : ℝ}
    (hσ : 1 < σ) (hσ2 : σ ≤ 2) (t : ℝ) :
    (zetaNegativeLogDerivative ((σ:ℂ)+Complex.I*t)).re ≤
      (1/(((σ:ℂ)+Complex.I*t)-1)).re +
      zetaLocalRemainderCoefficient*Real.log (2*(1+3*(|t|+3)*(|t|+4))) := by
  let s : ℂ := (σ:ℂ)+Complex.I*t
  let c : ℂ := (2:ℂ)+Complex.I*t
  have hs : 1 < s.re := by simpa [s] using hσ
  have hp : s ≠ 1 := by intro h; simpa [h] using hs
  have hz := zetaVerticalPoint_mem_unit hσ.le hσ2 t
  have he := zetaNegativeLogDerivative_local_expansion
    (closedBall_subset_closedBall (by norm_num) hz) hp
    (riemannZeta_ne_zero_of_one_lt_re hs)
  have hE := (Complex.re_le_norm (zetaLocalAnalyticRemainder c s)).trans
    (zetaLocalAnalyticRemainder_log_bound t hz)
  have hsum : 0 ≤ (∑ a ∈ zetaDiskZeros c (5/4),
      (zetaZeroMultiplicity a:ℂ)/(s-a)).re := by
    rw [Complex.re_sum]
    exact Finset.sum_nonneg (fun a ha => zetaLocalZeroTerm_re_nonneg hs ha)
  change (zetaNegativeLogDerivative s).re ≤ _
  rw [he, Complex.add_re, Complex.sub_re]
  change _ ≤ _+zetaLocalRemainderCoefficient*_
  change _ ≤ zetaLocalRemainderCoefficient*_ at hE
  linarith

/-- A zero at beta+it in the inner disk contributes at least 1/(sigma-beta).
Its actual analytic multiplicity is retained before this lower estimate. -/
theorem zetaLocalZeroSum_re_lower {σ β t : ℝ}
    (hσ : 1 < σ) (hβ : 3/4 ≤ β)
    (ha : (β:ℂ)+Complex.I*t ≠ 1) (hz : riemannZeta ((β:ℂ)+Complex.I*t) = 0) :
    1/(σ-β) ≤ (∑ a ∈ zetaDiskZeros ((2:ℂ)+Complex.I*t) (5/4),
      (zetaZeroMultiplicity a:ℂ)/(((σ:ℂ)+Complex.I*t)-a)).re := by
  let a : ℂ := (β:ℂ)+Complex.I*t
  let s : ℂ := (σ:ℂ)+Complex.I*t
  let c : ℂ := (2:ℂ)+Complex.I*t
  have hβ1 : β ≤ 1 := by simpa [a] using zetaZero_re_le_one hz
  have hmem : a ∈ zetaDiskZeros c (5/4) := by
    apply (mem_zetaDiskZeros c a (5/4)).mpr
    refine ⟨?_, ha, hz⟩
    rw [mem_closedBall_iff_norm]
    have he : a-c = ((β-2:ℝ):ℂ) := by dsimp [a,c]; push_cast; ring
    rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
    linarith
  have hm : (1:ℝ) ≤ zetaZeroMultiplicity a := by
    exact_mod_cast (zetaZeroMultiplicity_pos_iff a).mpr ⟨ha,hz⟩
  have hterm : ((zetaZeroMultiplicity a:ℂ)/(s-a)).re =
      (zetaZeroMultiplicity a:ℝ)/(σ-β) := by
    have he : s-a = ((σ-β:ℝ):ℂ) := by dsimp [s,a]; push_cast; ring
    rw [he]
    norm_cast
  rw [Complex.re_sum]
  calc
    1/(σ-β) ≤ (zetaZeroMultiplicity a:ℝ)/(σ-β) :=
      div_le_div_of_nonneg_right hm (by linarith)
    _ = ((zetaZeroMultiplicity a:ℂ)/(s-a)).re := hterm.symm
    _ ≤ ∑ b ∈ zetaDiskZeros c (5/4), ((zetaZeroMultiplicity b:ℂ)/(s-b)).re :=
      Finset.single_le_sum (fun b hb => zetaLocalZeroTerm_re_nonneg
        (by simpa [s] using hσ) hb) hmem

/-- Keeping a specific zero in the sum gives the negative term needed for exclusion. -/
theorem zetaNegativeLogDerivative_local_re_upper_of_zero {σ β t : ℝ}
    (hσ : 1 < σ) (hσ2 : σ ≤ 2) (hβ : 3/4 ≤ β)
    (ha : (β:ℂ)+Complex.I*t ≠ 1) (hz : riemannZeta ((β:ℂ)+Complex.I*t) = 0) :
    (zetaNegativeLogDerivative ((σ:ℂ)+Complex.I*t)).re ≤
      (1/(((σ:ℂ)+Complex.I*t)-1)).re - 1/(σ-β) +
      zetaLocalRemainderCoefficient*Real.log (2*(1+3*(|t|+3)*(|t|+4))) := by
  have hs : 1 < ((σ:ℂ)+Complex.I*t).re := by simpa using hσ
  have hp : (σ:ℂ)+Complex.I*t ≠ 1 := by intro h; simpa [h] using hs
  have hmem := zetaVerticalPoint_mem_unit hσ.le hσ2 t
  have he := zetaNegativeLogDerivative_local_expansion
    (closedBall_subset_closedBall (by norm_num) hmem) hp
    (riemannZeta_ne_zero_of_one_lt_re hs)
  have hE := (Complex.re_le_norm _).trans (zetaLocalAnalyticRemainder_log_bound t hmem)
  have hsum := zetaLocalZeroSum_re_lower hσ hβ ha hz
  rw [he, Complex.add_re, Complex.sub_re]
  change _ ≤ zetaLocalRemainderCoefficient*_ at hE
  linarith

/-- Away from height zero, a uniform pole bound is enough for a first explicit strip. -/
theorem zetaPoleTerm_re_le_eight {s : ℂ} (ht : (1/8:ℝ) ≤ |s.im|) :
    (1/(s-1)).re ≤ 8 := by
  have hnorm : (1/8:ℝ) ≤ ‖s-1‖ :=
    ht.trans (by simpa only [Complex.sub_im, Complex.one_im, sub_zero] using
      Complex.abs_im_le_norm (s-1))
  calc
    (1/(s-1)).re ≤ ‖1/(s-1)‖ := Complex.re_le_norm _
    _ = 1/‖s-1‖ := by rw [norm_div, norm_one]
    _ ≤ 8 := (div_le_iff₀ (by linarith)).mpr (by linarith)

end
end JacobsthalFormal
