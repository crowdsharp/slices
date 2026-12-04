import TwinBrunSieve.PrimeFactorControl

namespace TwinBrunSieve
open Filter
open scoped BigOperators Topology

noncomputable def primeFactorLogSlope (p : ℕ) (s : ℝ) : ℝ :=
  -primeKernelMoment 1 p s/kernelPrimeFactor p s
noncomputable def primeFactorLogSecond (p : ℕ) (s : ℝ) : ℝ :=
  (primeKernelMoment 2 p s*kernelPrimeFactor p s-(primeKernelMoment 1 p s)^2)/
    (kernelPrimeFactor p s)^2
noncomputable def primeLogFirstMajorant (p : ℕ) : ℝ := primeKernelMajorant 1 p/primeFactorGap^2
noncomputable def primeLogSecondMajorant (p : ℕ) : ℝ :=
  primeKernelMajorant 2 p/primeFactorGap^2+
    ((∑' q : Nat.Primes, primeKernelMajorant 1 q)/(primeFactorGap^2)^2)*primeKernelMajorant 1 p

theorem kernelPrimeLog_hasDerivAt {p : ℕ} (hp : p.Prime) {s : ℝ}
    (hs : -(1/4 : ℝ) ≤ s) :
    HasDerivAt (kernelPrimeLog p) (primeFactorLogSlope p s) s :=
  (kernelPrimeFactor_hasDerivAt hp s).log (ne_of_gt (kernelPrimeFactor_pos hp hs))

theorem primeFactorLogSlope_hasDerivAt {p : ℕ} (hp : p.Prime) {s : ℝ}
    (hs : -(1/4 : ℝ) ≤ s) :
    HasDerivAt (primeFactorLogSlope p) (primeFactorLogSecond p s) s := by
  have h := ((primeKernelMoment_hasDerivAt 1 p s).neg).div
    (kernelPrimeFactor_hasDerivAt hp s) (ne_of_gt (kernelPrimeFactor_pos hp hs))
  convert h using 1
  unfold primeFactorLogSecond
  ring

theorem primeFactorLogSlope_zero {p : ℕ} (hp : p.Prime) :
    primeFactorLogSlope p 0 = primeLogSlope p :=
  (kernelPrimeLog_hasDerivAt hp (s:=0) (by norm_num)).unique (kernelPrimeLog_hasDerivAt_zero hp)

theorem primeFactorLogSecond_zero {p : ℕ} (hp : p.Prime) :
    primeFactorLogSecond p 0 = primeLogCurvature p := by
  have he : deriv (kernelPrimeLog p) =ᶠ[𝓝 (0 : ℝ)] primeFactorLogSlope p := by
    filter_upwards [Ioi_mem_nhds (show -(1/4 : ℝ)<0 by norm_num)] with s hs
    exact (kernelPrimeLog_hasDerivAt hp hs.le).deriv
  have h := (primeFactorLogSlope_hasDerivAt hp (s:=0) (by norm_num)).congr_of_eventuallyEq he
  rw [← h.deriv]
  exact kernelPrimeLog_second_deriv_zero hp

theorem primeMoment_div_norm_bound (k : ℕ) {p : ℕ} (hp : p.Prime) {s : ℝ}
    (hs : -(1/4 : ℝ) ≤ s) :
    ‖primeKernelMoment k p s/kernelPrimeFactor p s‖ ≤ primeKernelMajorant k p/primeFactorGap^2 := by
  rw [norm_div,Real.norm_of_nonneg (kernelPrimeFactor_pos hp hs).le]
  exact (div_le_div_of_nonneg_right (primeKernelMoment_norm_bound k p hs)
    (kernelPrimeFactor_pos hp hs).le).trans
    (div_le_div_of_nonneg_left (primeKernelMajorant_nonneg k p)
      (sq_pos_of_pos primeFactorGap_pos) (kernelPrimeFactor_uniform_lower hp hs))

theorem primeFactorLogSlope_norm_bound {p : ℕ} (hp : p.Prime) {s : ℝ}
    (hs : -(1/4 : ℝ) ≤ s) : ‖primeFactorLogSlope p s‖ ≤ primeLogFirstMajorant p := by
  simpa only [primeFactorLogSlope,neg_div,norm_neg,primeLogFirstMajorant] using
    primeMoment_div_norm_bound 1 hp hs

theorem primeLogFirstMajorant_summable :
    Summable (fun p : Nat.Primes => primeLogFirstMajorant p) :=
  (primeKernelMajorant_summable 1).div_const _

theorem primeLogSecondMajorant_summable :
    Summable (fun p : Nat.Primes => primeLogSecondMajorant p) :=
  ((primeKernelMajorant_summable 2).div_const _).add
    ((primeKernelMajorant_summable 1).mul_left _)

theorem primeFactorLogSecond_norm_bound (p : Nat.Primes) {s : ℝ}
    (hs : -(1/4 : ℝ) ≤ s) : ‖primeFactorLogSecond p s‖ ≤ primeLogSecondMajorant p := by
  have he : primeFactorLogSecond p s = primeKernelMoment 2 p s/kernelPrimeFactor p s-
      (primeKernelMoment 1 p s/kernelPrimeFactor p s)^2 := by
    unfold primeFactorLogSecond
    have hn := ne_of_gt (kernelPrimeFactor_pos p.property hs)
    field_simp
    <;> ring
  have h1 := primeMoment_div_norm_bound 1 p.property hs
  have h2 := primeMoment_div_norm_bound 2 p.property hs
  have hb := primeKernelMajorant_nonneg 1 p
  have hc : (0 : ℝ)<primeFactorGap^2 := sq_pos_of_pos primeFactorGap_pos
  have ht : primeKernelMajorant 1 p ≤ ∑' q : Nat.Primes, primeKernelMajorant 1 q :=
    (primeKernelMajorant_summable 1).le_tsum p (fun q _ => primeKernelMajorant_nonneg 1 q)
  have hsq : (primeKernelMajorant 1 p/primeFactorGap^2)^2 ≤
      ((∑' q : Nat.Primes, primeKernelMajorant 1 q)/(primeFactorGap^2)^2)*primeKernelMajorant 1 p := by
    rw [div_pow]
    have hm := mul_le_mul_of_nonneg_right ht hb
    have hh := div_le_div_of_nonneg_right hm (sq_nonneg (primeFactorGap^2))
    convert hh using 1 <;> ring
  have hpow : ‖(primeKernelMoment 1 p s/kernelPrimeFactor p s)^2‖ ≤
      (primeKernelMajorant 1 p/primeFactorGap^2)^2 := by
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) h1 2
  rw [he]
  exact (norm_sub_le _ _).trans (add_le_add h2 (hpow.trans hsq))

end TwinBrunSieve
