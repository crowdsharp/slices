import TwinBrunSieve.PrimeLogCoefficients

namespace TwinBrunSieve
open scoped BigOperators

/-- Logarithmic powers do not prevent convergence against n^-2. -/
theorem log_power_div_square_summable (k : ℕ) :
    Summable (fun n : ℕ => |Real.log (n : ℝ)|^k/(n : ℝ)^2) := by
  let ε : ℝ := 1/(2*((k : ℝ)+1))
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hden : (0 : ℝ) < 2*((k : ℝ)+1) := by positivity
  have hε : 0 < ε := div_pos (by norm_num) hden
  have heq : ε*(2*((k : ℝ)+1))=1 := div_mul_cancel₀ _ (ne_of_gt hden)
  have hex : ε*(k : ℝ)-2 < -1 := by nlinarith
  have hs := (Real.summable_nat_rpow.mpr hex).mul_left ((ε^k)⁻¹)
  apply Summable.of_nonneg_of_le (fun n => by positivity) _ hs
  intro n
  by_cases hn : n=0
  · subst n
    simp only [Nat.cast_zero,pow_two,mul_zero,div_zero]
    positivity
  have hnpos : (0 : ℝ)<n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hl : |Real.log (n : ℝ)| ≤ (n : ℝ)^ε/ε := by
    rw [abs_of_nonneg (Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn))]
    exact Real.log_natCast_le_rpow_div n hε
  calc
    _ ≤ ((n : ℝ)^ε/ε)^k/(n : ℝ)^2 :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hl k) (sq_nonneg _)
    _ = _ := by
      rw [div_pow,← Real.rpow_mul_natCast hnpos.le ε k,Real.rpow_sub hnpos,Real.rpow_two]
      ring

noncomputable def largePrimeSlopeTerm (n : ℕ) : ℝ :=
  if 5 ≤ n then 2*Real.log (n : ℝ)/((n : ℝ)*((n : ℝ)-1)) else 0
noncomputable def largePrimeCurvatureTerm (n : ℕ) : ℝ :=
  if 5 ≤ n then -2*(4*(n : ℝ)^2-5*(n : ℝ)+2)*(Real.log (n : ℝ))^2/
    ((n : ℝ)^2*((n : ℝ)-1)^2) else 0

theorem largePrimeSlopeTerm_bound (n : ℕ) :
    |largePrimeSlopeTerm n| ≤ 4*(|Real.log (n : ℝ)|/(n : ℝ)^2) := by
  by_cases hn : 5 ≤ n
  · have h5 : (5 : ℝ) ≤ n := by exact_mod_cast hn
    have h0 : (0 : ℝ)<n := by linarith
    have h1 : (0 : ℝ)<(n : ℝ)-1 := by linarith
    have hl : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by linarith)
    have hc : (2 : ℝ)/((n : ℝ)*((n : ℝ)-1)) ≤ 4/(n : ℝ)^2 := by
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      nlinarith
    simp only [largePrimeSlopeTerm,if_pos hn,abs_of_nonneg hl]
    rw [abs_of_nonneg (by positivity)]
    convert mul_le_mul_of_nonneg_right hc hl using 1 <;> ring
  · simp only [largePrimeSlopeTerm,if_neg hn,abs_zero]
    positivity

theorem largePrimeCurvatureTerm_bound (n : ℕ) :
    |largePrimeCurvatureTerm n| ≤ 32*((|Real.log (n : ℝ)|^2)/(n : ℝ)^2) := by
  by_cases hn : 5 ≤ n
  · have h5 : (5 : ℝ) ≤ n := by exact_mod_cast hn
    have h0 : (0 : ℝ)<n := by linarith
    have h1 : (0 : ℝ)<(n : ℝ)-1 := by linarith
    have hpoly : 0 ≤ 4*(n : ℝ)^2-5*(n : ℝ)+2 := by nlinarith
    have hc : 2*(4*(n : ℝ)^2-5*(n : ℝ)+2)/((n : ℝ)-1)^2 ≤ 32 := by
      apply (div_le_iff₀ (sq_pos_of_pos h1)).mpr
      nlinarith
    have hc' := div_le_div_of_nonneg_right hc (sq_nonneg (n : ℝ))
    simp only [largePrimeCurvatureTerm,if_pos hn]
    rw [abs_of_nonpos (by apply div_nonpos_of_nonpos_of_nonneg <;> nlinarith [sq_nonneg (Real.log (n : ℝ))])]
    rw [sq_abs]
    convert mul_le_mul_of_nonneg_right hc' (sq_nonneg (Real.log (n : ℝ))) using 1 <;>
      simp only [div_eq_mul_inv,mul_inv_rev] <;> ring
  · simp only [largePrimeCurvatureTerm,if_neg hn,abs_zero]
    positivity

theorem largePrimeSlopeTerm_abs_summable : Summable (fun n : ℕ => |largePrimeSlopeTerm n|) :=
  Summable.of_nonneg_of_le (fun _ => abs_nonneg _) largePrimeSlopeTerm_bound
    (by simpa using (log_power_div_square_summable 1).mul_left 4)

theorem largePrimeCurvatureTerm_abs_summable : Summable (fun n : ℕ => |largePrimeCurvatureTerm n|) :=
  Summable.of_nonneg_of_le (fun _ => abs_nonneg _) largePrimeCurvatureTerm_bound
    ((log_power_div_square_summable 2).mul_left 32)

theorem primeSlopeSeries_summable : Summable (fun p : Nat.Primes => largePrimeSlopeTerm p) :=
  (largePrimeSlopeTerm_abs_summable.of_abs).subtype _

theorem primeCurvatureSeries_summable : Summable (fun p : Nat.Primes => largePrimeCurvatureTerm p) :=
  (largePrimeCurvatureTerm_abs_summable.of_abs).subtype _

/-- The manuscript's two explicit prime sums, now well-defined by summability. -/
noncomputable def manuscriptS1 : ℝ :=
  2*Real.log 2+Real.log 3+∑' p : Nat.Primes, largePrimeSlopeTerm p
noncomputable def manuscriptS2 : ℝ :=
  -4*(Real.log 2)^2-(3/2)*(Real.log 3)^2+∑' p : Nat.Primes, largePrimeCurvatureTerm p

theorem primeLogSlope_decomposition (p : Nat.Primes) :
    primeLogSlope p = (if (p : ℕ)=2 then 2*Real.log 2 else 0)+
      (if (p : ℕ)=3 then Real.log 3 else 0)+largePrimeSlopeTerm p := by
  by_cases h2 : (p : ℕ)=2
  · simp [h2,primeLogSlope_two,largePrimeSlopeTerm]
  by_cases h3 : (p : ℕ)=3
  · simp [h3,primeLogSlope_three,largePrimeSlopeTerm]
  have h5 : 5 ≤ (p : ℕ) := by
    have hp2 := p.property.two_le
    have ho := p.property.eq_two_or_odd.resolve_left h2
    omega
  simp [h2,h3,largePrimeSlopeTerm,h5,primeLogSlope_large h5]

theorem primeLogCurvature_decomposition (p : Nat.Primes) :
    primeLogCurvature p = (if (p : ℕ)=2 then -4*(Real.log 2)^2 else 0)+
      (if (p : ℕ)=3 then -(3/2)*(Real.log 3)^2 else 0)+largePrimeCurvatureTerm p := by
  by_cases h2 : (p : ℕ)=2
  · simp [h2,primeLogCurvature_two,largePrimeCurvatureTerm]
  by_cases h3 : (p : ℕ)=3
  · simp [h3,primeLogCurvature_three,largePrimeCurvatureTerm]
  have h5 : 5 ≤ (p : ℕ) := by
    have hp2 := p.property.two_le
    have ho := p.property.eq_two_or_odd.resolve_left h2
    omega
  simp [h2,h3,largePrimeCurvatureTerm,h5,primeLogCurvature_large h5]

theorem primeLogSlope_hasSum : HasSum (fun p : Nat.Primes => primeLogSlope p) manuscriptS1 := by
  have h2 : HasSum (fun p : Nat.Primes => if (p : ℕ)=2 then 2*Real.log 2 else 0) (2*Real.log 2) := by
    simpa only [Subtype.ext_iff] using (hasSum_ite_eq (⟨2,Nat.prime_two⟩ : Nat.Primes) (2*Real.log 2))
  have h3 : HasSum (fun p : Nat.Primes => if (p : ℕ)=3 then Real.log 3 else 0) (Real.log 3) := by
    simpa only [Subtype.ext_iff] using (hasSum_ite_eq (⟨3,Nat.prime_three⟩ : Nat.Primes) (Real.log 3))
  simpa only [← primeLogSlope_decomposition,manuscriptS1] using
    (h2.add h3).add primeSlopeSeries_summable.hasSum

theorem primeLogCurvature_hasSum : HasSum (fun p : Nat.Primes => primeLogCurvature p) manuscriptS2 := by
  have h2 : HasSum (fun p : Nat.Primes => if (p : ℕ)=2 then -4*(Real.log 2)^2 else 0) (-4*(Real.log 2)^2) := by
    simpa only [Subtype.ext_iff] using (hasSum_ite_eq (⟨2,Nat.prime_two⟩ : Nat.Primes) (-4*(Real.log 2)^2))
  have h3 : HasSum (fun p : Nat.Primes => if (p : ℕ)=3 then -(3/2)*(Real.log 3)^2 else 0) (-(3/2)*(Real.log 3)^2) := by
    simpa only [Subtype.ext_iff] using (hasSum_ite_eq (⟨3,Nat.prime_three⟩ : Nat.Primes) (-(3/2)*(Real.log 3)^2))
  have h := (h2.add h3).add primeCurvatureSeries_summable.hasSum
  simp only [← primeLogCurvature_decomposition] at h
  simpa only [manuscriptS2,sub_eq_add_neg,neg_mul] using h

theorem primeLogSlope_abs_summable : Summable (fun p : Nat.Primes => |primeLogSlope p|) :=
  primeLogSlope_hasSum.summable.abs

theorem primeLogCurvature_abs_summable : Summable (fun p : Nat.Primes => |primeLogCurvature p|) :=
  primeLogCurvature_hasSum.summable.abs

end TwinBrunSieve
