import TwinBrunSieve.PrimeLogConvergence

namespace TwinBrunSieve
open scoped BigOperators

noncomputable def primeKernelMoment (k p : ℕ) (s : ℝ) : ℝ :=
  kernelMomentTerm k s p+kernelMomentTerm k s (p^2)+kernelMomentTerm k s (p^3)
noncomputable def primeKernelMajorant (k p : ℕ) : ℝ :=
  kernelAbsWeight (1/4) p*|Real.log (p : ℝ)|^k+
  kernelAbsWeight (1/4) (p^2)*|Real.log (p^2 : ℕ)|^k+
  kernelAbsWeight (1/4) (p^3)*|Real.log (p^3 : ℕ)|^k

/-- The same prime-power weights as in the convergent global kernel. -/
theorem kernelMomentTerm_zero_pow {p : ℕ} (_hp : p.Prime) (j : ℕ) (s : ℝ) :
    kernelMomentTerm 0 s (p^j) = (fiveRoughKernel (p^j) : ℝ)*
      (Real.exp (-Real.log (p : ℝ)*s))^j := by
  simp only [kernelMomentTerm,pow_zero,mul_one,Nat.cast_pow,Real.log_pow]
  rw [← Real.exp_nat_mul]
  congr 2
  ring

theorem kernelPrimeFactor_eq_moment {p : ℕ} (hp : p.Prime) (s : ℝ) :
    kernelPrimeFactor p s = 1+primeKernelMoment 0 p s := by
  rw [kernelPrimeFactor_polynomial hp]
  unfold primeKernelMoment
  rw [kernelMomentTerm_zero_pow hp 2,kernelMomentTerm_zero_pow hp 3]
  simp only [kernelMomentTerm,pow_zero,mul_one]
  rw [mul_comm (-s) (Real.log (p : ℝ)),neg_mul,mul_neg]
  ring

theorem kernelPrimeFactor_eq_weighted {p : ℕ} (hp : p.Prime) (s : ℝ) :
    kernelPrimeFactor p s = 1+kernelSignedWeight (-s) p+
      kernelSignedWeight (-s) (p^2)+kernelSignedWeight (-s) (p^3) := by
  rw [kernelPrimeFactor_eq_moment hp]
  simp only [primeKernelMoment,kernelMomentTerm_eq,pow_zero,mul_one]
  ring

theorem kernelPrimeFactor_hasProd {s : ℝ} (hs : -(1/2 : ℝ)<s) :
    HasProd (fun p : Nat.Primes => kernelPrimeFactor p s) (kernelDirichlet s) := by
  have he : (fun p : Nat.Primes => kernelPrimeFactor p s) =
      (fun p : Nat.Primes => 1+kernelSignedWeight (-s) p+
        kernelSignedWeight (-s) ((p : ℕ)^2)+kernelSignedWeight (-s) ((p : ℕ)^3)) :=
    funext (fun p => kernelPrimeFactor_eq_weighted p.property s)
  rw [he,kernelDirichlet_eq]
  exact kernelSignedWeight_eulerProduct (by linarith)

theorem primeKernelMoment_hasDerivAt (k p : ℕ) (s : ℝ) :
    HasDerivAt (primeKernelMoment k p) (-primeKernelMoment (k+1) p s) s := by
  have h := ((kernelMomentTerm_hasDerivAt k p s).add
    (kernelMomentTerm_hasDerivAt k (p^2) s)).add (kernelMomentTerm_hasDerivAt k (p^3) s)
  change HasDerivAt (fun t => kernelMomentTerm k t p+kernelMomentTerm k t (p^2)+
    kernelMomentTerm k t (p^3)) _ _
  simpa only [primeKernelMoment,neg_add_rev,add_comm,add_left_comm,add_assoc] using h

theorem kernelPrimeFactor_hasDerivAt {p : ℕ} (hp : p.Prime) (s : ℝ) :
    HasDerivAt (kernelPrimeFactor p) (-primeKernelMoment 1 p s) s := by
  have he := funext (kernelPrimeFactor_eq_moment hp)
  rw [he]
  exact (primeKernelMoment_hasDerivAt 0 p s).const_add 1

theorem primeKernelMajorant_nonneg (k p : ℕ) : 0 ≤ primeKernelMajorant k p := by
  have h (n : ℕ) : 0 ≤ kernelAbsWeight (1/4) n*|Real.log (n : ℝ)|^k :=
    mul_nonneg (kernelAbsWeight_nonneg _ _) (pow_nonneg (abs_nonneg _) _)
  exact add_nonneg (add_nonneg (h p) (h (p^2))) (h (p^3))

theorem primeKernelMajorant_summable (k : ℕ) :
    Summable (fun p : Nat.Primes => primeKernelMajorant k p) := by
  have h := kernel_weighted_log_abs_summable (a:=1/4) (by norm_num) k
  have h2 := h.comp_injective (Nat.pow_left_injective (by decide : (2 : ℕ) ≠ 0))
  have h3 := h.comp_injective (Nat.pow_left_injective (by decide : (3 : ℕ) ≠ 0))
  exact ((h.subtype _).add (h2.subtype _)).add (h3.subtype _)

theorem primeKernelMoment_norm_bound (k p : ℕ) {s : ℝ} (hs : -(1/4 : ℝ) ≤ s) :
    ‖primeKernelMoment k p s‖ ≤ primeKernelMajorant k p := by
  unfold primeKernelMoment primeKernelMajorant
  exact (norm_add_le _ _).trans ((add_le_add_right (norm_add_le _ _) _).trans
    (add_le_add (add_le_add (kernelMomentTerm_norm_bound k hs p)
      (kernelMomentTerm_norm_bound k hs (p^2))) (kernelMomentTerm_norm_bound k hs (p^3))))

noncomputable def primeFactorGap : ℝ := 1-(2 : ℝ)^(-(1/2 : ℝ))

theorem primeFactorGap_pos : 0 < primeFactorGap := by
  unfold primeFactorGap
  have h := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ)<2)
    (by norm_num : -(1/2 : ℝ)<0)
  linarith

theorem prime_exponential_ratio_bound {p : ℕ} (hp : p.Prime) {s : ℝ}
    (hs : -(1/4 : ℝ) ≤ s) :
    Real.exp (-Real.log (p : ℝ)*s)/(p : ℝ) ≤ (2 : ℝ)^(-(1/2 : ℝ)) := by
  have hp0 : (0 : ℝ)<p := by exact_mod_cast hp.pos
  have hp2 : (2 : ℝ)≤p := by exact_mod_cast hp.two_le
  have he : Real.exp (-Real.log (p : ℝ)*s) = (p : ℝ)^(-s) := by
    rw [Real.rpow_def_of_pos hp0]
    congr 1
    ring
  have hr : Real.exp (-Real.log (p : ℝ)*s)/(p : ℝ)=(p : ℝ)^(-s-1) := by
    rw [he,Real.rpow_sub hp0,Real.rpow_one]
  rw [hr]
  exact (Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ)≤p)
    (by linarith : -s-1 ≤ -(1/2 : ℝ))).trans
    (Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ)<2) hp2 (by norm_num))

/-- A single positive lower bound for every prime and every s>=-1/4. -/
theorem kernelPrimeFactor_uniform_lower {p : ℕ} (hp : p.Prime) {s : ℝ}
    (hs : -(1/4 : ℝ) ≤ s) : primeFactorGap^2 ≤ kernelPrimeFactor p s := by
  have hg : primeFactorGap ≤ 1-Real.exp (-Real.log (p : ℝ)*s)/(p : ℝ) := by
    have h := prime_exponential_ratio_bound hp hs
    unfold primeFactorGap
    linarith
  have ha : 1 ≤ 1+(sieveLocal p : ℝ)*Real.exp (-Real.log (p : ℝ)*s) := by
    have h := mul_nonneg (sieveLocal_nonneg p hp) (Real.exp_pos (-Real.log (p : ℝ)*s)).le
    linarith
  unfold kernelPrimeFactor
  exact (pow_le_pow_left₀ primeFactorGap_pos.le hg 2).trans
    (le_mul_of_one_le_left (sq_nonneg _) ha)

theorem kernelPrimeFactor_pos {p : ℕ} (hp : p.Prime) {s : ℝ}
    (hs : -(1/4 : ℝ) ≤ s) : 0 < kernelPrimeFactor p s :=
  lt_of_lt_of_le (sq_pos_of_pos primeFactorGap_pos) (kernelPrimeFactor_uniform_lower hp hs)

end TwinBrunSieve
