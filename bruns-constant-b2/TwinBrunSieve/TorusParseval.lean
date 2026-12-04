import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Exact finite Parseval on the unit torus for integer-supported sieve sums.
The measure is explicitly normalized Haar measure, of total mass one. -/
namespace TwinBrunSieve
open MeasureTheory
open scoped BigOperators ComplexConjugate

local instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩

noncomputable def sieveFourierPolynomial (s : Finset ℤ) (u : ℤ → ℂ) :
    C(AddCircle (1 : ℝ), ℂ) := ∑ n ∈ s, u n • fourier n

noncomputable def sieveFourierVector (s : Finset ℤ) (u : ℤ → ℂ) :
    Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)) :=
  ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ (sieveFourierPolynomial s u)

theorem sieveFourierPolynomial_apply (s : Finset ℤ) (u : ℤ → ℂ)
    (x : AddCircle (1 : ℝ)) :
    sieveFourierPolynomial s u x = ∑ n ∈ s, u n * fourier n x := by
  simp [sieveFourierPolynomial]

theorem sieveFourierPolynomial_real (s : Finset ℤ) (u : ℤ → ℂ) (x : ℝ) :
    sieveFourierPolynomial s u (x : AddCircle (1 : ℝ)) =
      ∑ n ∈ s, u n * Complex.exp (2*Real.pi*Complex.I*n*x) := by
  simp only [sieveFourierPolynomial_apply,fourier_coe_apply,Complex.ofReal_one,div_one]

theorem sieveFourierVector_eq_sum (s : Finset ℤ) (u : ℤ → ℂ) :
    sieveFourierVector s u = ∑ n ∈ s, u n • (fourierLp 2 n : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) := by
  simp only [sieveFourierVector,sieveFourierPolynomial,map_sum,map_smul,fourierLp]

theorem sieveFourierVector_norm_sq (s : Finset ℤ) (u : ℤ → ℂ) :
    ‖sieveFourierVector s u‖^2 = ∑ n ∈ s, ‖u n‖^2 := by
  rw [sieveFourierVector_eq_sum]
  have h := congrArg (RCLike.re : ℂ → ℝ) ((orthonormal_fourier (T := 1)).inner_sum u u s)
  simpa only [inner_self_eq_norm_sq,map_sum,← Complex.normSq_eq_conj_mul_self,
    RCLike.ofReal_re,Complex.normSq_eq_norm_sq] using h

theorem torus_L2_norm_sq_integral (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) :
    ‖f‖^2 = ∫ x, ‖f x‖^2 ∂AddCircle.haarAddCircle := by
  have h := congrArg (RCLike.re : ℂ → ℝ) (L2.inner_def f f)
  rw [← integral_re (L2.integrable_inner f f)] at h
  simpa only [inner_self_eq_norm_sq] using h

/-- Parseval for the literal finite exponential sum, including the empty sum. -/
theorem sieveFourierPolynomial_parseval (s : Finset ℤ) (u : ℤ → ℂ) :
    (∫ x : AddCircle (1 : ℝ), ‖∑ n ∈ s, u n * fourier n x‖^2
      ∂AddCircle.haarAddCircle) = ∑ n ∈ s, ‖u n‖^2 := by
  rw [← sieveFourierVector_norm_sq,torus_L2_norm_sq_integral]
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) AddCircle.haarAddCircle (sieveFourierPolynomial s u)] with x hx
  rw [← sieveFourierPolynomial_apply]
  exact congrArg (fun z : ℂ => ‖z‖^2) hx.symm

/-- Taking absolute values preserves energy and can only increase total mass. -/
theorem sieveFourier_absolute_reduction (s : Finset ℤ) (u : ℤ → ℂ) :
    ‖∑ n ∈ s, u n‖ ≤ ∑ n ∈ s, ‖u n‖ ∧
      ‖sieveFourierVector s (fun n => (‖u n‖ : ℂ))‖^2 =
        ‖sieveFourierVector s u‖^2 := by
  constructor
  · exact norm_sum_le _ _
  · simp only [sieveFourierVector_norm_sq,Complex.norm_real,Real.norm_eq_abs,abs_norm]

end TwinBrunSieve
