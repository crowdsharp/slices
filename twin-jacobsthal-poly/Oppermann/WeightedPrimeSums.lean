import Oppermann.PartialSummation
import Oppermann.IntervalRemainders

/-! Weighted prime sums from the two published inputs in Lemmas 4.2 and 4.3.
The inputs below are explicit propositions, not axioms. GreavesLogInput is
the decreasing C1 prime-reciprocal specialization of the cited general lemma.
All uses for the manuscript's weights, including zero endpoints, are proved. -/
namespace Oppermann
open scoped BigOperators

noncomputable def logDensity (t : ℝ) : ℝ := 1 / (t * Real.log t)

/-- The published reciprocal prime-sum estimate, manuscript Lemma 4.3. -/
def ReciprocalPrimeInput : Prop := ∀ a b : ℝ, 1000 < a → a < b →
  (∑ p ∈ primeWindow a b, 1 / (p : ℝ)) <
    Real.log (Real.log b) - Real.log (Real.log a) + 5 / (Real.log a)^3

/-- Lemma 4.2 restricted to positive decreasing C1 weights and G(t)=log(log t).
The local reciprocal-count premise is required for every subinterval. -/
def GreavesLogInput : Prop := ∀ (z y E : ℝ) (φ φ' : ℝ → ℝ),
  1 < z → z < y → 0 ≤ E →
  (∀ a b : ℝ, z ≤ a → a < b → b ≤ y →
    (∑ p ∈ primeWindow a b, 1 / (p : ℝ)) ≤
      Real.log (Real.log b) - Real.log (Real.log a) + E) →
  (∀ t ∈ Set.Icc z y, 0 < φ t) →
  AntitoneOn φ (Set.Icc z y) →
  (∀ t ∈ Set.Icc z y, HasDerivAt φ (φ' t) t) →
  ContinuousOn φ' (Set.Icc z y) →
  (∑ p ∈ primeWindow z y, (1 / (p : ℝ)) * φ p) ≤
    (∫ t in z..y, φ t * logDensity t) + E * φ z

theorem hasDerivAt_logLog {t : ℝ} (ht : 1 < t) :
    HasDerivAt (fun t => Real.log (Real.log t)) (logDensity t) t := by
  have htpos : 0 < t := by linarith
  convert (Real.hasDerivAt_log htpos.ne').log (Real.log_pos ht).ne' using 1
  dsimp [logDensity]
  ring

theorem continuousOn_logDensity {z y : ℝ} (hz : 1 < z) :
    ContinuousOn logDensity (Set.Icc z y) := by
  have htpos : ∀ t ∈ Set.Icc z y, 0 < t := fun t ht => by linarith [ht.1]
  have hc : ContinuousOn Real.log (Set.Icc z y) := by
    intro t ht
    exact (Real.continuousAt_log (htpos t ht).ne').continuousWithinAt
  exact continuousOn_const.div (continuousOn_id.mul hc) (fun t ht =>
    mul_ne_zero (htpos t ht).ne' (Real.log_pos (hz.trans_le ht.1)).ne')

theorem reciprocal_prime_uniform_error (hprime : ReciprocalPrimeInput)
    {z y a b : ℝ} (hz : 1000 < z) (hza : z ≤ a) (hab : a < b) (_hby : b ≤ y) :
    (∑ p ∈ primeWindow a b, 1 / (p : ℝ)) ≤
      Real.log (Real.log b) - Real.log (Real.log a) + 5 / (Real.log z)^3 := by
  have hz1 : 1 < z := by linarith
  have hza' := Real.log_le_log (by linarith : 0 < z) hza
  have hpow : (Real.log z)^3 ≤ (Real.log a)^3 :=
    pow_le_pow_left₀ (Real.log_pos hz1).le hza' 3
  have hden : 0 < (Real.log z)^3 := pow_pos (Real.log_pos hz1) 3
  have he : 5 / (Real.log a)^3 ≤ 5 / (Real.log z)^3 :=
    div_le_div_of_nonneg_left (by norm_num) hden hpow
  exact (hprime a b (hz.trans_le hza) hab).le.trans (add_le_add_left he _)

/-- Nonnegative decreasing C1 weights, including a zero upper endpoint. -/
theorem nonnegative_weighted_prime_bound
    (hgreaves : GreavesLogInput) (hprime : ReciprocalPrimeInput)
    {z y : ℝ} (hz : 1000 < z) (hzy : z < y) {φ φ' : ℝ → ℝ}
    (hnonneg : ∀ t ∈ Set.Icc z y, 0 ≤ φ t)
    (hanti : AntitoneOn φ (Set.Icc z y))
    (hderiv : ∀ t ∈ Set.Icc z y, HasDerivAt φ (φ' t) t)
    (hcont : ContinuousOn φ' (Set.Icc z y)) :
    (∑ p ∈ primeWindow z y, φ p / p) ≤
      (∫ t in z..y, φ t / (t * Real.log t)) + 5 / (Real.log z)^3 * φ z := by
  have hz1 : 1 < z := by linarith
  have hg := continuousOn_logDensity (y := y) hz1
  have hzlog : 0 < Real.log z := Real.log_pos hz1
  have hc : ContinuousOn φ (Set.Icc z y) :=
    fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
  have h := partialSummation_zero_endpoint_limit (c := fun p => 1 / (p : ℝ))
    ((hc.mul hg).intervalIntegrable_of_Icc hzy.le) (hg.intervalIntegrable_of_Icc hzy.le)
    (E := 5 / (Real.log z)^3) (M := φ z) (S := primeWindow z y) (φ := φ) (by
      intro ε hε
      exact hgreaves z y (5 / (Real.log z)^3) (fun t => φ t + ε) φ'
        hz1 hzy (by positivity)
        (fun a b hza hab hby => reciprocal_prime_uniform_error hprime hz hza hab hby)
        (fun t ht => add_pos_of_nonneg_of_pos (hnonneg t ht) hε)
        (fun a ha b hb hab => add_le_add_right (hanti ha hb hab) ε)
        (fun t ht => (hderiv t ht).add_const ε) hcont)
  simpa only [logDensity, one_div_mul_eq_div, mul_one_div] using h

noncomputable def reciprocalWeightDeriv (y t : ℝ) : ℝ := -(t⁻¹ / Real.log y)

theorem hasDerivAt_reciprocalWeight {y t : ℝ} (ht : 0 < t) :
    HasDerivAt (reciprocalWeight y) (reciprocalWeightDeriv y t) t := by
  convert (hasDerivAt_const t 1).sub ((Real.hasDerivAt_log ht.ne').div_const (Real.log y)) using 1
  simp [reciprocalWeight, reciprocalWeightDeriv]

theorem continuousOn_reciprocalWeightDeriv {z y : ℝ} (hz : 0 < z) :
    ContinuousOn (reciprocalWeightDeriv y) (Set.Icc z y) := by
  exact ((continuousOn_id.inv₀ (fun t ht => (hz.trans_le ht.1).ne')).div_const _).neg

theorem reciprocal_weighted_prime_bound
    (hgreaves : GreavesLogInput) (hprime : ReciprocalPrimeInput)
    {z y : ℝ} (hz : 1000 < z) (hzy : z < y) :
    (∑ p ∈ primeWindow z y, logWeight y p / p) ≤
      (∫ t in z..y, reciprocalWeight y t / (t * Real.log t)) +
        5 / (Real.log z)^3 * reciprocalWeight y z := by
  have hzpos : 0 < z := by linarith
  have hy : 1 < y := by linarith
  exact nonnegative_weighted_prime_bound hgreaves hprime hz hzy
    (fun t ht => reciprocalWeight_nonneg hy (hzpos.trans_le ht.1) ht.2)
    (fun a ha b hb hab => (strictAntiOn_reciprocalWeight hy).antitoneOn
      (hzpos.trans_le ha.1) (hzpos.trans_le hb.1) hab)
    (fun t ht => hasDerivAt_reciprocalWeight (hzpos.trans_le ht.1))
    (continuousOn_reciprocalWeightDeriv hzpos)

/-- The paper's Wrec(X) bound, derived from the two published inputs. -/
theorem weighted_reciprocal_prime_sum
    (hgreaves : GreavesLogInput) (hprime : ReciprocalPrimeInput)
    {X k₁ k₂ : ℝ} (hX : 1 < X) (hk₂ : 0 < k₂) (hkk : k₂ < k₁)
    (hz : 1000 < X ^ (1/k₁)) :
    (∑ p ∈ primeWindow (X ^ (1/k₁)) (X ^ (1/k₂)),
      logWeight (X ^ (1/k₂)) p / p) ≤ weightedReciprocalBound X k₁ k₂ := by
  have hzy := Real.rpow_lt_rpow_of_exponent_lt hX (one_div_lt_one_div_of_lt hk₂ hkk)
  have h := reciprocal_weighted_prime_bound hgreaves hprime hz hzy
  rwa [weightedReciprocalBound_eq_integral_error hX hk₂ hkk] at h

/-- The complete E(X) remainder contribution with actual divisor indices.
Only the cited prime-sum and partial-summation inputs remain as hypotheses. -/
theorem proposition44_weighted_remainder
    (hgreaves : GreavesLogInput) (hprime : ReciprocalPrimeInput)
    {A : Finset ℕ} (hA : ConsecutivePositive A)
    {X k₁ k₂ α Q : ℝ} (hX : 1 < X) (hk₂ : 0 < k₂) (hkk : k₂ < k₁)
    (hz : 1000 < X ^ (1/k₁)) (hQ : 0 < Q) :
    (∑ p ∈ primeWindow (X ^ (1/k₁)) (X ^ (1/k₂)), logWeight (X ^ (1/k₂)) p *
      (∑ d ∈ remainderDivisors (X ^ (1/k₁)) (Q * X ^ (1/2-α) / p),
        |sieveRemainder A p d|)) ≤
      Q * X ^ (1/2-α) * weightedReciprocalBound X k₁ k₂ := by
  exact weighted_sieve_remainder_bound hA (Real.one_lt_rpow hX (one_div_pos.mpr hk₂))
    (mul_pos hQ (Real.rpow_pos_of_pos (by linarith) _))
    (weighted_reciprocal_prime_sum hgreaves hprime hX hk₂ hkk hz)

theorem upper_weighted_prime_bound
    (hgreaves : GreavesLogInput) (hprime : ReciprocalPrimeInput)
    {X A k₁ k₂ : ℝ} (hX : 1 < X) (hk₂ : 0 < k₂) (hkk : k₂ < k₁)
    (hz : 1000 < X ^ (1/k₁)) (hA : 1/k₂ < A) :
    (∑ p ∈ primeWindow (X ^ (1/k₁)) (X ^ (1/k₂)), upperSieveWeight X A k₂ p / p) ≤
      (∫ t in (X ^ (1/k₁))..(X ^ (1/k₂)), upperSieveWeight X A k₂ t / (t * Real.log t)) +
        5 / (Real.log (X ^ (1/k₁)))^3 * upperSieveWeight X A k₂ (X ^ (1/k₁)) := by
  have hzy := Real.rpow_lt_rpow_of_exponent_lt hX (one_div_lt_one_div_of_lt hk₂ hkk)
  have hzpos : 0 < X ^ (1/k₁) := by linarith
  exact nonnegative_weighted_prime_bound hgreaves hprime hz hzy
    (fun t ht => upperSieveWeight_nonneg hX hk₂ hA (hzpos.trans_le ht.1) ht.2)
    (strictAntiOn_upperSieveWeight hX hk₂ hA).antitoneOn
    (fun t ht => hasDerivAt_upperSieveWeight hX hk₂.ne' (hzpos.trans_le ht.1)
      ((logRatio_mem_Icc hX ht).2.trans_lt hA))
    (continuousOn_upperSieveWeightDeriv hX hA)

/-- Explicit evaluation of the main weighted prime-sum bound in Proposition 4.4. -/
theorem proposition44_weighted_prime_main
    (hgreaves : GreavesLogInput) (hprime : ReciprocalPrimeInput)
    {X k₁ k₂ α : ℝ} (hX : 1 < X) (hk₂ : 0 < k₂) (hkk : k₂ < k₁)
    (hz : 1000 < X ^ (1/k₁)) (hα : α < 1/2 - 1/k₂) :
    (∑ p ∈ primeWindow (X ^ (1/k₁)) (X ^ (1/k₂)),
      upperSieveWeight X (1/2-α) k₂ p / p) ≤
      1 / ((1-2*α) * Real.log X) *
        (2 * Real.log (k₁/k₂) + (k₂*(1-2*α)-2) *
          Real.log ((1-2*α-2/k₂)/(1-2*α-2/k₁))) +
      5*k₁^3/(Real.log X)^3 * ((1-k₂/k₁)/((1/2-α-1/k₁)*Real.log X)) := by
  have h := upper_weighted_prime_bound hgreaves hprime hX hk₂ hkk hz (by linarith : 1/k₂ < 1/2-α)
  rw [proposition44_integral hX hk₂ hkk hα,
    upperSieveWeight_lower_endpoint hX hk₂.ne', Real.log_rpow (by linarith : 0 < X)] at h
  convert h using 1
  field_simp

end Oppermann
