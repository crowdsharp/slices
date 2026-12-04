import Oppermann.SieveLosses

/-! Sharp published-input loss bounds, connected to both sieve applications and
actual finite Richert counting. Analytic window comparisons remain separate. -/
namespace Oppermann
open scoped BigOperators

theorem lower_sieve_count_with_remainder_bound
    {f C₂ : ℝ → ℝ} {γ : ℝ}
    (hsieve : PublishedLowerSieveInput f C₂) (hform : LowerClosedFormInput γ f)
    (hmertens : MertensLowerInput γ)
    {A Q : Finset ℕ} (hA : ConsecutivePositive A) (hQ : ∀ q ∈ Q, q.Prime)
    {u D ε C R : ℝ} (hu : 285 ≤ u) (hD : u^2 ≤ D)
    (hs4 : Real.log D/Real.log u ≤ 4)
    (hε : 0 < ε) (hεmax : ε ≤ 1/74) (hC : 0 ≤ C) (hcoeff : C₂ ε ≤ C)
    (hadm : SieveAdmissibleAt Q ε u)
    (hR : 0 < R)
    (hrem : (∑ d ∈ remainderDivisors u (exceptionalProduct Q*D), |basicRemainder A d|) ≤ R)
    (hbracket : 0 < 2*Real.log (Real.log D/Real.log u-1) -
      3*Real.exp (-γ)*ε*C*Real.exp (2-Real.log D/Real.log u)) :
    (A.card : ℝ)*lowerSieveKernel γ ε C u D - R <
      (siftedSet A u).card := by
  have hu1 : 1 < u := by linarith
  by_cases hne : A.Nonempty
  · have hs2 := lower_sieve_ratio_two_le hu1 hD
    have hspos : 0 < Real.log D/Real.log u := by linarith
    have hcancel := gamma_cancellation_lower hs2 hε.le hC (sieveDensity_pos u).le
      (hform _ hs2 hs4) (hmertens u hu) hbracket
    have hcount : 0 ≤ (A.card : ℝ) := Nat.cast_nonneg _
    have hscaled := mul_le_mul_of_nonneg_left hcancel.le hcount
    have herr : ε*C₂ ε*Real.exp 2*sieveH (Real.log D/Real.log u) ≤
        ε*C*Real.exp 2*sieveH (Real.log D/Real.log u) := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcoeff hε.le) (Real.exp_pos 2).le)
        (sieveH_pos hspos).le
    have hmain := mul_le_mul_of_nonneg_left
      (sub_le_sub_left herr (f (Real.log D/Real.log u)))
      (mul_nonneg hcount (sieveDensity_pos u).le)
    have hraw := hsieve A Q u D ε hne (consecutivePositive_pos hA) hQ (by linarith)
      hD hε hεmax hadm
    dsimp [lowerSieveKernel]
    nlinarith [hscaled, hmain]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simpa [siftedSet] using neg_neg_of_pos hR

theorem lower_sieve_count_with_squarefree_remainder
    (hsq : SquarefreeCountInput)
    {f C₂ : ℝ → ℝ} {γ : ℝ}
    (hsieve : PublishedLowerSieveInput f C₂) (hform : LowerClosedFormInput γ f)
    (hmertens : MertensLowerInput γ)
    {A Q : Finset ℕ} (hA : ConsecutivePositive A) (hQ : ∀ q ∈ Q, q.Prime)
    {u D ε C : ℝ} (hu : 285 ≤ u) (hD : u^2 ≤ D)
    (hs4 : Real.log D/Real.log u ≤ 4)
    (hε : 0 < ε) (hεmax : ε ≤ 1/74) (hC : 0 ≤ C) (hcoeff : C₂ ε ≤ C)
    (hadm : SieveAdmissibleAt Q ε u)
    (hlevel : 10 ≤ exceptionalProduct Q*D)
    (hbracket : 0 < 2*Real.log (Real.log D/Real.log u-1) -
      3*Real.exp (-γ)*ε*C*Real.exp (2-Real.log D/Real.log u)) :
    (A.card : ℝ)*lowerSieveKernel γ ε C u D -
      (6/Real.pi^2*(exceptionalProduct Q*D) + (1/2)*Real.sqrt (exceptionalProduct Q*D)) <
      (siftedSet A u).card := by
  have hpos : 0 < exceptionalProduct Q*D := by linarith
  have hR : 0 < 6/Real.pi^2*(exceptionalProduct Q*D) + (1/2)*Real.sqrt (exceptionalProduct Q*D) := by
    have hpi := Real.pi_pos
    positivity
  exact lower_sieve_count_with_remainder_bound hsieve hform hmertens hA hQ hu hD hs4
    hε hεmax hC hcoeff hadm hR (basicRemainder_squarefree_bound hsq hA hlevel) hbracket

theorem richert_count_with_sharp_losses
    (hsq : SquarefreeCountInput) (hsquare : PrimeSquareIntervalInput) (hpi : PrimeCountingInput)
    (hgreaves : GreavesLogInput) (hprime : ReciprocalPrimeInput)
    {F f C₁ C₂ : ℝ → ℝ} {γ : ℝ}
    (hupper : PublishedUpperSieveInput F C₁) (hupperForm : UpperClosedFormInput γ F)
    (hlower : PublishedLowerSieveInput f C₂) (hlowerForm : LowerClosedFormInput γ f)
    (hmertensU : MertensUpperInput γ) (hmertensL : MertensLowerInput γ)
    {Z ε : ℝ} (hpartial : PartialMertensInput Z ε) (hZ : 1000 < Z)
    {A : Finset ℕ} {k : ℕ} (hA : ConsecutivePositive A)
    {H X k₁ k₂ α D CU CL : ℝ}
    (hcard : (A.card : ℝ) ≤ H) (hmax : ∀ a ∈ A, (a : ℝ) ≤ X)
    (hX : 1 < X) (hk : 0 < k) (hk₂ : 1 < k₂) (hkk : k₂ < k₁)
    (hk₂k : k₂ < (k : ℝ)+1)
    (hTZ : Z ≤ min (X ^ (1/2-α-1/k₂)) (X ^ (1/k₁)))
    (hα : α < 1/2-1/k₂) (hcap : k₁*(1/2-α) ≤ 4)
    (hε : 0 < ε) (hεmax : ε ≤ 1/74)
    (hCU : 0 ≤ CU) (hcoeffU : C₁ ε ≤ CU) (hCL : 0 ≤ CL) (hcoeffL : C₂ ε ≤ CL)
    (hD : (X ^ (1/k₁))^2 ≤ D) (hs4 : Real.log D/Real.log (X ^ (1/k₁)) ≤ 4)
    (hlevel : 10 ≤ 2*D)
    (hbracket : 0 < 2*Real.log (Real.log D/Real.log (X ^ (1/k₁))-1) -
      3*Real.exp (-γ)*ε*CL*Real.exp (2-Real.log D/Real.log (X ^ (1/k₁))))
    :
    (((k : ℝ)+1-k₂)/k)*((A.card : ℝ)*lowerSieveKernel γ ε CL (X ^ (1/k₁)) D - (6/Real.pi^2*(2*D)+(1/2)*Real.sqrt (2*D))) -
      weightedSieveBound H X k₁ k₂ α 2 γ ε CU / k -
      (((k : ℝ)+1-k₂)/k)*(H*((222/100 : ℝ)/((X ^ (1/k₁)-1)*Real.log (X ^ (1/k₁)-1))) +
        X ^ (1/k₂)/Real.log (X ^ (1/k₂))*(1+3/(2*Real.log (X ^ (1/k₂))))) < (almostPrimeSet A k).card := by
  have hk₂pos : 0 < k₂ := by linarith
  have hzZ := hTZ.trans (min_le_right _ _)
  have hz1000 := hZ.trans_le hzZ
  have hadm := admissible_two_of_partial_mertens hpartial (by linarith) hε.le hzZ
  have hL := lower_sieve_count_with_squarefree_remainder hsq hlower hlowerForm hmertensL hA
    (by intro q hq; have he := Finset.mem_singleton.mp hq; subst q; exact Nat.prime_two)
    (by linarith : 285 ≤ X ^ (1/k₁)) hD hs4 hε hεmax hCL hcoeffL hadm
    (by simpa only [exceptionalProduct_two] using hlevel) hbracket
  rw [exceptionalProduct_two] at hL
  have hU := proposition44_from_partial_mertens hgreaves hprime hupper hupperForm hmertensU
    hpartial hZ hA hcard hX hk₂pos hkk hTZ hα hcap hε hεmax hCU hcoeffU
  have hy : 1 < X ^ (1/k₂) := Real.one_lt_rpow hX (one_div_pos.mpr hk₂pos)
  have hB := square_loss_from_published_bounds hsquare hpi hA hcard
    (by linarith : 13 ≤ X ^ (1/k₁)) hy
  exact richert_lower_from_sieve_bounds (consecutivePositive_pos hA) hmax hX hk hk₂ hk₂k hL.le hU hB.le


end Oppermann
