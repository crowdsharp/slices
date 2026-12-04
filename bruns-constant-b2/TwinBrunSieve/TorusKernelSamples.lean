import TwinBrunSieve.TorusKernelTranslation

/-! The integer samples of an inverse Fourier kernel supply majorization
for every finitely supported nonnegative coefficient sequence. -/
namespace TwinBrunSieve
open MeasureTheory
open scoped BigOperators ComplexConjugate
local instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩

noncomputable def torusKernelSample (f : C(AddCircle (1 : ℝ), ℂ)) (n : ℤ) : ℂ :=
  inner (𝕜 := ℂ) (torusKernelLp f) (fourierLp 2 n)

theorem torusKernelSample_integral (f : C(AddCircle (1 : ℝ), ℂ)) (n : ℤ) :
    torusKernelSample f n = ∫ x, fourier n x*starRingEnd ℂ (f x) ∂AddCircle.haarAddCircle :=
  torusKernelLp_inner f (fourier n)

theorem torusKernelSample_finite_pairing (f : C(AddCircle (1 : ℝ), ℂ))
    (s : Finset ℤ) (u : ℤ → ℂ) :
    inner (𝕜 := ℂ) (torusKernelLp f) (sieveFourierVector s u) =
      ∑ n ∈ s, u n*torusKernelSample f n := by
  rw [sieveFourierVector_eq_sum,inner_sum]
  simp only [inner_smul_right,torusKernelSample]

/-- Only the real sample lower bound is needed; no unjustified claim that
all complex samples are real is inserted. -/
theorem torusKernelSample_majorizes (f : C(AddCircle (1 : ℝ), ℂ))
    (s : Finset ℤ) (u : ℤ → ℝ) (hu : ∀ n ∈ s, 0 ≤ u n)
    (hmajor : ∀ n ∈ s, u n ≠ 0 → 1 ≤ (torusKernelSample f n).re) :
    (∑ n ∈ s, u n) ≤
      (inner (𝕜 := ℂ) (torusKernelLp f) (sieveFourierVector s (fun n => (u n : ℂ)))).re := by
  rw [torusKernelSample_finite_pairing]
  change _ ≤ RCLike.re (∑ n ∈ s, (u n : ℂ)*torusKernelSample f n)
  rw [map_sum]
  apply Finset.sum_le_sum
  intro n hn
  change u n ≤ ((u n : ℂ)*torusKernelSample f n).re
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  by_cases hz : u n = 0
  · simp [hz]
  · nlinarith [mul_le_mul_of_nonneg_left (hmajor n hn hz) (hu n hn)]

theorem torusKernelSample_majorizes_indicator (f : C(AddCircle (1 : ℝ), ℂ))
    (s : Finset ℤ) (hmajor : ∀ n ∈ s, 1 ≤ (torusKernelSample f n).re) :
    (s.card : ℝ) ≤
      (inner (𝕜 := ℂ) (torusKernelLp f) (sieveFourierVector s (fun _ => 1))).re := by
  simpa using torusKernelSample_majorizes f s (fun _ => 1) (by intros; norm_num)
    (by intro n hn _; exact hmajor n hn)

end TwinBrunSieve
