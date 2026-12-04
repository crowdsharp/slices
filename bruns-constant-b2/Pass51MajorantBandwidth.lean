import Pass51IntervalTransform

namespace TwinBrunSieve.Certificate51
open Set MeasureTheory Filter Topology
open scoped FourierTransform
open Certificate48 Certificate49 Certificate50

theorem fourier_add {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) (v : ℝ) :
    𝓕 (fun x => f x+g x) v = 𝓕 f v+𝓕 g v := by
  exact congrFun (VectorFourier.fourierIntegral_add Real.continuous_fourierChar
    continuous_inner hf hg) v

theorem fourier_const_mul (f : ℝ → ℂ) (c : ℂ) (v : ℝ) :
    𝓕 (fun x => c*f x) v = c*𝓕 f v := by
  have h := congrFun (VectorFourier.fourierIntegral_const_smul
    Real.fourierChar volume (innerₗ ℝ) f c) v
  simpa only [Real.fourierIntegral,Pi.smul_apply,smul_eq_mul] using h

theorem intervalMajorant_complex_decomposition {a b : ℝ} (hab : a ≤ b) :
    (fun x : ℝ => (intervalMajorant a b x : ℂ)) =
      fun x => intervalKernel a b x+
        (1/2 : ℂ)*((sincSquare (x-a) : ℂ)+(sincSquare (x-b) : ℂ)) := by
  funext x
  rw [intervalKernel_eq hab]
  have hk : sincSquare (b-x) = sincSquare (x-b) := by
    rw [show b-x = -(x-b) by ring,sincSquare_even]
  simp only [intervalMajorant,hk,Complex.ofReal_div,Complex.ofReal_add,Complex.ofReal_ofNat]
  ring

/-- Exact Fourier representation of the actual interval majorant. -/
theorem intervalMajorant_fourier {a b : ℝ} (hab : a ≤ b) (v : ℝ) :
    𝓕 (fun x : ℝ => (intervalMajorant a b x : ℂ)) v =
      (∫ t in Ioc a b, Real.fourierChar (-(t*v)) • bandSpectrum v)+
      (1/2 : ℂ)*(Real.fourierChar (-(a*v)) • triangleSpectrum v+
        Real.fourierChar (-(b*v)) • triangleSpectrum v) := by
  have ha : Integrable (fun x : ℝ => (sincSquare (x-a) : ℂ)) :=
    (sincSquare_integrable.comp_sub_right a).ofReal
  have hb : Integrable (fun x : ℝ => (sincSquare (x-b) : ℂ)) :=
    (sincSquare_integrable.comp_sub_right b).ofReal
  rw [intervalMajorant_complex_decomposition hab,
    fourier_add (g := fun x : ℝ => (1/2 : ℂ)*((sincSquare (x-a) : ℂ)+(sincSquare (x-b) : ℂ))) (intervalKernel_integrable a b) ((ha.add hb).const_mul (1/2 : ℂ)),
    fourier_const_mul,fourier_add (f := fun x : ℝ => (sincSquare (x-a) : ℂ)) (g := fun x : ℝ => (sincSquare (x-b) : ℂ)) ha hb,intervalKernel_fourier,
    fourier_translate (fun x : ℝ => (sincSquare x : ℂ)) a v,
    fourier_translate (fun x : ℝ => (sincSquare x : ℂ)) b v,fourier_sincSquare]

/-- The bandwidth includes vanishing at both boundary frequencies. -/
theorem intervalMajorant_fourier_eq_zero {a b v : ℝ} (hab : a ≤ b) (hv : 1 ≤ |v|) :
    𝓕 (fun x : ℝ => (intervalMajorant a b x : ℂ)) v = 0 := by
  rw [intervalMajorant_fourier hab,bandSpectrum_eq_zero hv,triangleSpectrum_eq_zero hv]
  simp

theorem centeredMajorant_fourier_eq_zero {ell v : ℝ} (hell : 0 ≤ ell) (hv : 1 ≤ |v|) :
    𝓕 (fun x : ℝ => (intervalMajorant (-ell/2) (ell/2) x : ℂ)) v = 0 :=
  intervalMajorant_fourier_eq_zero (by linarith) hv

end TwinBrunSieve.Certificate51
