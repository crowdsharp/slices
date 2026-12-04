import TwinBrunSieve.EulerConvergence
import TwinBrunSieve.KernelWeights

namespace TwinBrunSieve
open scoped BigOperators

/-- Weighted absolute convergence on the entire required open half-line. -/
theorem kernelAbsWeight_summable {a : ℝ} (ha : a < 1/2) : Summable (kernelAbsWeight a) :=
  nonnegative_multiplicative_summable (kernelAbsWeight_nonneg a)
    (kernelAbsWeight_zero a) (kernelAbsWeight_one a) (kernelAbsWeight_mul a)
    (kernelAbsWeight_local_norm_summable a) (kernelPrimeMajorant_nonneg a)
    (kernelPrimeMajorant_summable ha) (fun _ hp => kernelAbsWeight_local_bound a hp)

theorem kernel_two_fifths_summable : Summable (kernelAbsWeight (2/5)) :=
  kernelAbsWeight_summable (by norm_num)

theorem kernel_abs_summable : Summable (fun n : ℕ => |(fiveRoughKernel n : ℝ)|) := by
  simpa only [kernelAbsWeight,Real.rpow_zero,mul_one] using
    (show Summable (fun n => kernelAbsWeight 0 n) from
      kernelAbsWeight_summable (a:=0) (by norm_num))

noncomputable def kernelSignedWeight (a : ℝ) (n : ℕ) : ℝ :=
  (fiveRoughKernel n : ℝ) * (n : ℝ)^a

theorem kernelSignedWeight_zero (a : ℝ) : kernelSignedWeight a 0 = 0 := by
  simp [kernelSignedWeight]

theorem kernelSignedWeight_one (a : ℝ) : kernelSignedWeight a 1 = 1 := by
  simp [kernelSignedWeight,fiveRoughKernel_multiplicative.map_one]

theorem kernelSignedWeight_mul (a : ℝ) {m n : ℕ} (h : Nat.Coprime m n) :
    kernelSignedWeight a (m*n) = kernelSignedWeight a m * kernelSignedWeight a n := by
  simp only [kernelSignedWeight, fiveRoughKernel_multiplicative.map_mul_of_coprime h,
    Rat.cast_mul,Nat.cast_mul,Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n)]
  ring

theorem kernelSignedWeight_norm (a : ℝ) (n : ℕ) :
    ‖kernelSignedWeight a n‖ = kernelAbsWeight a n := by
  simp only [kernelSignedWeight,kernelAbsWeight,Real.norm_eq_abs,abs_mul,
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) a)]

theorem kernelSignedWeight_summable {a : ℝ} (ha : a < 1/2) :
    Summable (kernelSignedWeight a) := by
  apply Summable.of_norm
  simpa only [kernelSignedWeight_norm] using kernelAbsWeight_summable ha

theorem kernelSignedWeight_local_hasSum (a : ℝ) {p : ℕ} (hp : p.Prime) :
    HasSum (fun k : ℕ => kernelSignedWeight a (p^k))
      (1+kernelSignedWeight a p+kernelSignedWeight a (p^2)+kernelSignedWeight a (p^3)) := by
  have hz (k : ℕ) (hk : k ∉ Finset.range 4) : kernelSignedWeight a (p^k)=0 := by
    have h4 : 4 ≤ k := by simpa only [Finset.mem_range,not_lt] using hk
    simp [kernelSignedWeight,fiveRoughKernel_prime_ge_four hp h4]
  have hs := hasSum_sum_of_ne_finset_zero hz
  simpa [Finset.sum_range_succ,kernelSignedWeight_one,add_assoc] using hs

/-- Convergent Euler product, with the actual finite local polynomials. -/
theorem kernelSignedWeight_eulerProduct {a : ℝ} (ha : a < 1/2) :
    HasProd (fun p : Nat.Primes => 1+kernelSignedWeight a p+
      kernelSignedWeight a ((p : ℕ)^2)+kernelSignedWeight a ((p : ℕ)^3))
      (∑' n : ℕ, kernelSignedWeight a n) := by
  have hn : Summable (fun n : ℕ => ‖kernelSignedWeight a n‖) := by
    simpa only [kernelSignedWeight_norm] using kernelAbsWeight_summable ha
  have h := EulerProduct.eulerProduct_hasProd (kernelSignedWeight_one a)
    (kernelSignedWeight_mul a) hn (kernelSignedWeight_zero a)
  convert h using 1
  funext p
  exact (kernelSignedWeight_local_hasSum a p.property).tsum_eq.symm

theorem kernelAbsWeight_eulerProduct {a : ℝ} (ha : a < 1/2) :
    HasProd (fun p : Nat.Primes => 1+kernelAbsWeight a p+
      kernelAbsWeight a ((p : ℕ)^2)+kernelAbsWeight a ((p : ℕ)^3))
      (∑' n : ℕ, kernelAbsWeight a n) := by
  have hn : Summable (fun n : ℕ => ‖kernelAbsWeight a n‖) := by
    simpa only [Real.norm_eq_abs,abs_of_nonneg (kernelAbsWeight_nonneg a _)] using
      kernelAbsWeight_summable ha
  have h := EulerProduct.eulerProduct_hasProd (kernelAbsWeight_one a)
    (kernelAbsWeight_mul a) hn (kernelAbsWeight_zero a)
  convert h using 1
  funext p
  exact (kernelAbsWeight_local_hasSum a p.property).tsum_eq.symm

/-- Absolute convergence of the complex Dirichlet series in Re(s)>-1/2. -/
theorem kernel_dirichlet_norm_summable {s : ℂ} (hs : -(1/2 : ℝ) < s.re) :
    Summable (fun n : ℕ => ‖(fiveRoughKernel n : ℂ)*(n : ℂ)^(-s)‖) := by
  have h := kernelAbsWeight_summable (a := -s.re) (by linarith)
  apply h.congr
  intro n
  by_cases hn : n=0
  · subst n; simp [kernelAbsWeight]
  · simp only [kernelAbsWeight,norm_mul,Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn),
      Complex.neg_re]
    congr 1
    norm_cast

theorem kernel_dirichlet_summable {s : ℂ} (hs : -(1/2 : ℝ) < s.re) :
    Summable (fun n : ℕ => (fiveRoughKernel n : ℂ)*(n : ℂ)^(-s)) :=
  (kernel_dirichlet_norm_summable hs).of_norm

end TwinBrunSieve
