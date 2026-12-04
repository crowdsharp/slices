import Oppermann.SieveCutoff
import Oppermann.WeightedPrimeSums

/-! Summation and strict final assembly of Proposition 4.4. Published sieve
and Mertens estimates remain explicit hypotheses at each effective cutoff. -/
namespace Oppermann
open scoped BigOperators

noncomputable def sieveRatio (X k α p : ℝ) : ℝ :=
  Real.log (X ^ (1/2-α)/p) / Real.log (X ^ (1/k))

/-- Here c is the combined error coefficient exp(-gamma)*epsilon*C*exp(2),
not the manuscript's interval-size constant. -/
noncomputable def pointwiseKernel (X k α c p : ℝ) : ℝ :=
  (2*k / sieveRatio X k α p + k*c*sieveH (sieveRatio X k α p)) / Real.log X

noncomputable def secondaryKernel (X k₁ k₂ α c : ℝ) : ℝ :=
  (2*k₁/(k₁*(1/2-1/k₂-α)) + k₁*c*sieveH (k₁*(1/2-1/k₂-α))) / Real.log X

noncomputable def upperPrimeSumBound (X k₁ k₂ α : ℝ) : ℝ :=
  1 / ((1-2*α) * Real.log X) *
    (2 * Real.log (k₁/k₂) + (k₂*(1-2*α)-2) *
      Real.log ((1-2*α-2/k₂)/(1-2*α-2/k₁))) +
  5*k₁^3/(Real.log X)^3 * ((1-k₂/k₁)/((1/2-α-1/k₁)*Real.log X))

/-- M1 with an arbitrary cardinality majorant H; specialize H=c*sqrt(N). -/
noncomputable def weightedSieveMain (H X k₁ k₂ α c : ℝ) : ℝ :=
  2*H*upperPrimeSumBound X k₁ k₂ α +
  H * (k₁*c*sieveH (k₁*(1/2-1/k₂-α)) / Real.log X) * weightedReciprocalBound X k₁ k₂

noncomputable def weightedSieveSecondary (X k₁ k₂ α c : ℝ) : ℝ :=
  X ^ (1/k₂) * (1-k₂/k₁) * secondaryKernel X k₁ k₂ α c

theorem primeWindow_card_lt {z y : ℝ} (hy : 0 < y) :
    ((primeWindow z y).card : ℝ) < y := by
  apply card_positive_below_real hy
  intro p hp
  obtain ⟨hpp,_,hpy⟩ := mem_primeWindow.mp hp
  exact ⟨hpp.pos, hpy⟩

theorem logWeight_rpow_le_lower_endpoint {X k₁ k₂ : ℝ} {p : ℕ}
    (hX : 1 < X) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    (hp : X ^ (1/k₁) ≤ (p : ℝ)) :
    logWeight (X ^ (1/k₂)) p ≤ 1-k₂/k₁ := by
  have hXpos : 0 < X := by linarith
  have hlog := Real.log_pos hX
  have h := Real.log_le_log (Real.rpow_pos_of_pos hXpos _) hp
  rw [Real.log_rpow hXpos] at h
  have hden : 0 < (1/k₂)*Real.log X := mul_pos (one_div_pos.mpr hk₂) hlog
  have he : (k₂/k₁)*((1/k₂)*Real.log X) = (1/k₁)*Real.log X := by
    field_simp
    ring
  have hlo : k₂/k₁ ≤ Real.log p / ((1/k₂)*Real.log X) :=
    (le_div_iff₀ hden).mpr (he ▸ h)
  dsimp [logWeight]
  rw [Real.log_rpow hXpos]
  linarith

theorem pointwiseKernel_nonneg {X k α c p : ℝ}
    (hX : 1 < X) (hk : 0 < k) (hc : 0 ≤ c)
    (hs : 0 < sieveRatio X k α p) : 0 ≤ pointwiseKernel X k α c p := by
  have hh := sieveH_pos hs
  have hl := Real.log_pos hX
  unfold pointwiseKernel
  positivity

theorem secondaryKernel_pos {X k₁ k₂ α c : ℝ}
    (hX : 1 < X) (hk₁ : 0 < k₁) (hα : α < 1/2-1/k₂) (hc : 0 ≤ c) :
    0 < secondaryKernel X k₁ k₂ α c := by
  have hka : 0 < k₁*(1/2-1/k₂-α) := mul_pos hk₁ (by linarith)
  have hh := sieveH_pos hka
  have hl := Real.log_pos hX
  unfold secondaryKernel
  positivity

theorem pointwiseKernel_le_secondary {X p k₁ k₂ α c : ℝ}
    (hX : 1 < X) (hk₁ : 0 < k₁) (hα : α < 1/2-1/k₂)
    (hcap : k₁*(1/2-α) ≤ 4) (hc : 0 ≤ c)
    (hpLo : X ^ (1/k₁) ≤ p) (hpHi : p ≤ X ^ (1/k₂)) :
    pointwiseKernel X k₁ α c p ≤ secondaryKernel X k₁ k₂ α c := by
  obtain ⟨hka,hlo,_⟩ := logarithmic_sieve_domain hX hk₁ hα hcap hpLo hpHi
  have hdiv := div_le_div_of_nonneg_left (by positivity : 0 ≤ 2*k₁) hka hlo
  have hh := mul_le_mul_of_nonneg_left
    (sieveH_antitone hka (hka.trans_le hlo) hlo) (mul_nonneg hk₁.le hc)
  exact div_le_div_of_nonneg_right (add_le_add hdiv hh) (Real.log_pos hX).le

/-- The secondary contribution is strictly bounded, even for an empty prime window. -/
theorem proposition44_secondary_sum {X k₁ k₂ α c : ℝ}
    (hX : 1 < X) (hk₂ : 0 < k₂) (hkk : k₂ < k₁) (hα : α < 1/2-1/k₂)
    (hcap : k₁*(1/2-α) ≤ 4) (hc : 0 ≤ c) :
    (∑ p ∈ primeWindow (X ^ (1/k₁)) (X ^ (1/k₂)),
      logWeight (X ^ (1/k₂)) p * pointwiseKernel X k₁ α c p) <
        weightedSieveSecondary X k₁ k₂ α c := by
  have hk₁ := hk₂.trans hkk
  have hy := Real.one_lt_rpow hX (one_div_pos.mpr hk₂)
  have hb : 0 < 1-k₂/k₁ := sub_pos.mpr ((div_lt_one hk₁).mpr hkk)
  have hK := secondaryKernel_pos hX hk₁ hα hc
  calc
    _ ≤ ∑ _p ∈ primeWindow (X ^ (1/k₁)) (X ^ (1/k₂)),
        (1-k₂/k₁)*secondaryKernel X k₁ k₂ α c := by
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨_,hpLo,hpHi⟩ := mem_primeWindow.mp hp
      exact (mul_le_mul_of_nonneg_left
        (pointwiseKernel_le_secondary hX hk₁ hα hcap hc hpLo hpHi.le)
        (logWeight_nonneg hy hp)).trans
        (mul_le_mul_of_nonneg_right (logWeight_rpow_le_lower_endpoint hX hk₁ hk₂ hpLo) hK.le)
    _ = ((primeWindow (X ^ (1/k₁)) (X ^ (1/k₂))).card : ℝ) *
        ((1-k₂/k₁)*secondaryKernel X k₁ k₂ α c) := by simp
    _ < X ^ (1/k₂) * ((1-k₂/k₁)*secondaryKernel X k₁ k₂ α c) :=
      mul_lt_mul_of_pos_right (primeWindow_card_lt (by linarith)) (mul_pos hb hK)
    _ = _ := by unfold weightedSieveSecondary; ring

theorem pointwiseKernel_weighted_identity {X k₁ k₂ α c : ℝ} {p : ℕ}
    (hX : 1 < X) (hk₁ : 0 < k₁) (hs : 0 < sieveRatio X k₁ α p) :
    logWeight (X ^ (1/k₂)) p * pointwiseKernel X k₁ α c p =
      2*upperSieveWeight X (1/2-α) k₂ p +
      (k₁*c*sieveH (sieveRatio X k₁ α p) / Real.log X) * logWeight (X ^ (1/k₂)) p := by
  have hXpos : 0 < X := by linarith
  have hlog := Real.log_pos hX
  have hzlog : 0 < Real.log (X ^ (1/k₁)) := by
    rw [Real.log_rpow hXpos]
    positivity
  have hD := (lt_div_iff₀ hzlog).mp hs
  simp only [zero_mul] at hD
  unfold pointwiseKernel upperSieveWeight logWeight
  generalize sieveH (sieveRatio X k₁ α p) = v
  unfold sieveRatio
  generalize 1-Real.log (p : ℝ)/Real.log (X ^ (1/k₂)) = w
  rw [Real.log_rpow hXpos, div_div_eq_mul_div]
  have he : 2*k₁*((1/k₁)*Real.log X) = 2*Real.log X := by
    field_simp
    ring
  rw [he]
  field_simp [hlog.ne', hD.ne']
  ring

/-- The primary H/p contribution, including both published weighted sums. -/
theorem proposition44_primary_sum
    (hgreaves : GreavesLogInput) (hprime : ReciprocalPrimeInput)
    {H X k₁ k₂ α c : ℝ} (hH : 0 ≤ H)
    (hX : 1 < X) (hk₂ : 0 < k₂) (hkk : k₂ < k₁)
    (hz : 1000 < X ^ (1/k₁)) (hα : α < 1/2-1/k₂)
    (hcap : k₁*(1/2-α) ≤ 4) (hc : 0 ≤ c) :
    (∑ p ∈ primeWindow (X ^ (1/k₁)) (X ^ (1/k₂)),
      logWeight (X ^ (1/k₂)) p * (H/p) * pointwiseKernel X k₁ α c p) ≤
        weightedSieveMain H X k₁ k₂ α c := by
  have hk₁ := hk₂.trans hkk
  have hy := Real.one_lt_rpow hX (one_div_pos.mpr hk₂)
  have hka : 0 < k₁*(1/2-1/k₂-α) := mul_pos hk₁ (by linarith)
  have hb : 0 ≤ H*(k₁*c*sieveH (k₁*(1/2-1/k₂-α))/Real.log X) :=
    mul_nonneg hH (div_nonneg (mul_nonneg (mul_nonneg hk₁.le hc) (sieveH_pos hka).le)
      (Real.log_pos hX).le)
  calc
    _ ≤ ∑ p ∈ primeWindow (X ^ (1/k₁)) (X ^ (1/k₂)),
        (2*H*(upperSieveWeight X (1/2-α) k₂ p / p) +
        H*(k₁*c*sieveH (k₁*(1/2-1/k₂-α))/Real.log X)*(logWeight (X ^ (1/k₂)) p/p)) := by
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨hpp,hpLo,hpHi⟩ := mem_primeWindow.mp hp
      have hpR : (0 : ℝ) < p := by exact_mod_cast hpp.pos
      obtain ⟨_,hlo,_⟩ := logarithmic_sieve_domain hX hk₁ hα hcap hpLo hpHi.le
      have hs : 0 < sieveRatio X k₁ α p := hka.trans_le hlo
      have hh := sieveH_antitone hka hs hlo
      have hcoef : k₁*c*sieveH (sieveRatio X k₁ α p)/Real.log X ≤
          k₁*c*sieveH (k₁*(1/2-1/k₂-α))/Real.log X :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hh (mul_nonneg hk₁.le hc))
          (Real.log_pos hX).le
      have hweight := mul_le_mul_of_nonneg_right hcoef (logWeight_nonneg hy hp)
      have h := mul_le_mul_of_nonneg_left (add_le_add_left hweight
        (2*upperSieveWeight X (1/2-α) k₂ p)) (div_nonneg hH hpR.le)
      rw [← pointwiseKernel_weighted_identity hX hk₁ hs] at h
      convert h using 1 <;> ring
    _ = 2*H*(∑ p ∈ primeWindow (X ^ (1/k₁)) (X ^ (1/k₂)),
          upperSieveWeight X (1/2-α) k₂ p / p) +
        H*(k₁*c*sieveH (k₁*(1/2-1/k₂-α))/Real.log X)*
          (∑ p ∈ primeWindow (X ^ (1/k₁)) (X ^ (1/k₂)), logWeight (X ^ (1/k₂)) p/p) := by
      rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ _ := add_le_add
      (mul_le_mul_of_nonneg_left (proposition44_weighted_prime_main hgreaves hprime hX hk₂ hkk hz hα)
        (mul_nonneg (by norm_num) hH))
      (mul_le_mul_of_nonneg_left (weighted_reciprocal_prime_sum hgreaves hprime hX hk₂ hkk hz) hb)

/-- The full strict sum estimate from non-strict local bounds. -/
theorem proposition44_sum_from_pointwise
    (hgreaves : GreavesLogInput) (hprime : ReciprocalPrimeInput)
    {A : Finset ℕ} (hA : ConsecutivePositive A)
    {H X k₁ k₂ α Q c M : ℝ} (hcard : (A.card : ℝ) ≤ H)
    (hX : 1 < X) (hk₂ : 0 < k₂) (hkk : k₂ < k₁)
    (hz : 1000 < X ^ (1/k₁)) (hα : α < 1/2-1/k₂)
    (hcap : k₁*(1/2-α) ≤ 4) (hQ : 0 < Q) (hc : 0 ≤ c) (hM : 0 < M)
    (hlocal : ∀ p ∈ primeWindow (X ^ (1/k₁)) (X ^ (1/k₂)),
      ((siftedSet (divisibleSet A p) (X ^ (1/k₁))).card : ℝ) ≤
        ((divisibleSet A p).card : ℝ)*M*pointwiseKernel X k₁ α c p +
        ∑ d ∈ remainderDivisors (X ^ (1/k₁)) (Q*X ^ (1/2-α)/p), |sieveRemainder A p d|) :
    (∑ p ∈ primeWindow (X ^ (1/k₁)) (X ^ (1/k₂)),
      logWeight (X ^ (1/k₂)) p * (siftedSet (divisibleSet A p) (X ^ (1/k₁))).card) <
      M*(weightedSieveMain H X k₁ k₂ α c + weightedSieveSecondary X k₁ k₂ α c) +
        Q*X ^ (1/2-α)*weightedReciprocalBound X k₁ k₂ := by
  have hk₁ := hk₂.trans hkk
  have hH : 0 ≤ H := (Nat.cast_nonneg A.card).trans hcard
  have hy := Real.one_lt_rpow hX (one_div_pos.mpr hk₂)
  have hprimary := proposition44_primary_sum hgreaves hprime hH hX hk₂ hkk hz hα hcap hc
  have hsecondary := proposition44_secondary_sum hX hk₂ hkk hα hcap hc
  have hremainder := proposition44_weighted_remainder (α := α) hgreaves hprime hA hX hk₂ hkk hz hQ
  calc
    _ ≤ ∑ p ∈ primeWindow (X ^ (1/k₁)) (X ^ (1/k₂)),
        (M*(logWeight (X ^ (1/k₂)) p*(H/p)*pointwiseKernel X k₁ α c p +
          logWeight (X ^ (1/k₂)) p*pointwiseKernel X k₁ α c p) +
          logWeight (X ^ (1/k₂)) p *
            (∑ d ∈ remainderDivisors (X ^ (1/k₁)) (Q*X ^ (1/2-α)/p), |sieveRemainder A p d|)) := by
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨hpp,hpLo,hpHi⟩ := mem_primeWindow.mp hp
      have hpR : (0 : ℝ) < p := by exact_mod_cast hpp.pos
      obtain ⟨hka,hlo,_⟩ := logarithmic_sieve_domain hX hk₁ hα hcap hpLo hpHi.le
      have hK := pointwiseKernel_nonneg hX hk₁ hc (hka.trans_le hlo)
      have hAp : ((divisibleSet A p).card : ℝ) ≤ H/p+1 :=
        (consecutive_divisibility_upper hA hpp.pos).le.trans
          (add_le_add_right (div_le_div_of_nonneg_right hcard hpR.le) 1)
      have hmult := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hAp hM.le) hK
      have h := mul_le_mul_of_nonneg_left
        ((hlocal p hp).trans (add_le_add_right hmult _)) (logWeight_nonneg hy hp)
      convert h using 1
      ring
    _ = M*((∑ p ∈ primeWindow (X ^ (1/k₁)) (X ^ (1/k₂)),
          logWeight (X ^ (1/k₂)) p*(H/p)*pointwiseKernel X k₁ α c p) +
        (∑ p ∈ primeWindow (X ^ (1/k₁)) (X ^ (1/k₂)),
          logWeight (X ^ (1/k₂)) p*pointwiseKernel X k₁ α c p)) +
        (∑ p ∈ primeWindow (X ^ (1/k₁)) (X ^ (1/k₂)), logWeight (X ^ (1/k₂)) p *
          (∑ d ∈ remainderDivisors (X ^ (1/k₁)) (Q*X ^ (1/2-α)/p), |sieveRemainder A p d|)) := by
      simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    _ < _ := add_lt_add_of_lt_of_le
      (mul_lt_mul_of_pos_left (add_lt_add_of_le_of_lt hprimary hsecondary) hM) hremainder

/-- Proposition 4.4's strict conclusion, relative to the raw published sieve
and Mertens inputs at each effective cutoff and the two weighted-sum inputs. -/
theorem proposition44_from_raw_inputs
    (hgreaves : GreavesLogInput) (hprime : ReciprocalPrimeInput)
    {A : Finset ℕ} (hA : ConsecutivePositive A)
    {H X k₁ k₂ α Q γ ε C : ℝ} (hcard : (A.card : ℝ) ≤ H)
    (hX : 1 < X) (hk₂ : 0 < k₂) (hkk : k₂ < k₁)
    (hT : 1000 < min (X ^ (1/2-α-1/k₂)) (X ^ (1/k₁)))
    (hα : α < 1/2-1/k₂) (hcap : k₁*(1/2-α) ≤ 4)
    (hQ : 0 < Q) (hε : 0 ≤ ε) (hC : 0 ≤ C)
    (hV : ∀ p ∈ primeWindow (X ^ (1/k₁)) (X ^ (1/k₂)),
      MertensUpperAt γ (min (X ^ (1/k₁)) (X ^ (1/2-α)/p)))
    (hraw : ∀ p ∈ primeWindow (X ^ (1/k₁)) (X ^ (1/k₂)),
      RawUpperSieveBound (divisibleSet A p) (min (X ^ (1/k₁)) (X ^ (1/2-α)/p))
        (X ^ (1/2-α)/p) (Q*(X ^ (1/2-α)/p)) γ ε C) :
    (∑ p ∈ primeWindow (X ^ (1/k₁)) (X ^ (1/k₂)),
      logWeight (X ^ (1/k₂)) p * (siftedSet (divisibleSet A p) (X ^ (1/k₁))).card) <
      mertensCorrection (min (X ^ (1/2-α-1/k₂)) (X ^ (1/k₁))) *
        (weightedSieveMain H X k₁ k₂ α (Real.exp (-γ)*ε*C*Real.exp 2) +
         weightedSieveSecondary X k₁ k₂ α (Real.exp (-γ)*ε*C*Real.exp 2)) +
        Q*X ^ (1/2-α)*weightedReciprocalBound X k₁ k₂ := by
  have hk₁ := hk₂.trans hkk
  have hz := hT.trans_le (min_le_right _ _)
  have hT1 : 1 < min (X ^ (1/2-α-1/k₂)) (X ^ (1/k₁)) := by linarith
  have hc : 0 ≤ Real.exp (-γ)*ε*C*Real.exp 2 := by positivity
  apply proposition44_sum_from_pointwise hgreaves hprime hA hcard hX hk₂ hkk hz hα hcap hQ hc
    (mertensCorrection_pos _)
  intro p hp
  obtain ⟨hpp,hpLo,hpHi⟩ := mem_primeWindow.mp hp
  have h := proposition44_pointwise_from_raw hX hk₁ hpp hpLo hpHi.le hT1 hε hC (hV p hp) (hraw p hp)
  rw [← mul_div_assoc Q (X ^ (1/2-α)) (p : ℝ)] at h
  convert h using 1
  unfold pointwiseKernel sieveRatio
  ring

/-- Exact agreement of the assembled primary bound with manuscript equation (21). -/
theorem weightedSieveMain_closed_form (H X k₁ k₂ α c : ℝ) :
    weightedSieveMain H X k₁ k₂ α c = H / Real.log X *
      (2/(1-2*α) *
        (2*Real.log (k₁/k₂) + (k₂*(1-2*α)-2)*Real.log ((1-2*α-2/k₂)/(1-2*α-2/k₁))) +
       10*k₁^3/((1/2-α-1/k₁)*(Real.log X)^3)*(1-k₂/k₁) +
       k₁*c*sieveH (k₁*(1/2-1/k₂-α))*weightedReciprocalBound X k₁ k₂) := by
  unfold weightedSieveMain upperPrimeSumBound
  simp only [div_eq_mul_inv, mul_inv_rev, inv_pow]
  ring

/-- Exact agreement with manuscript equation (22). -/
theorem weightedSieveSecondary_closed_form (X k₁ k₂ α c : ℝ) :
    weightedSieveSecondary X k₁ k₂ α c =
      X ^ (1/k₂) / Real.log X * (1-k₂/k₁) *
        (2*k₁/(k₁*(1/2-1/k₂-α)) + k₁*c*sieveH (k₁*(1/2-1/k₂-α))) := by
  unfold weightedSieveSecondary secondaryKernel
  ring

/-- The large-cutoff hypothesis supplies X>1 from the paper's X>N>0. -/
theorem one_lt_of_large_rpow_cutoff {X k : ℝ} (hX : 0 < X) (hk : 0 < k)
    (hz : 1000 < X ^ (1/k)) : 1 < X := by
  by_contra h
  have hle := Real.rpow_le_one hX.le (le_of_not_gt h) (one_div_pos.mpr hk).le
  linarith

/-- Specialization to |A|<=c*sqrt(N), X>N>0 and k1>k2>2 from the manuscript.
No assumption that X is the maximum is needed for this upper bound alone. -/
theorem proposition44_paper_parameters
    (hgreaves : GreavesLogInput) (hprime : ReciprocalPrimeInput)
    {A : Finset ℕ} (hA : ConsecutivePositive A)
    {N c X k₁ k₂ α Q γ ε C : ℝ} (hN : 0 < N) (hNX : N < X)
    (hcard : (A.card : ℝ) ≤ c*Real.sqrt N)
    (hk₂ : 2 < k₂) (hkk : k₂ < k₁)
    (hT : 1000 < min (X ^ (1/2-α-1/k₂)) (X ^ (1/k₁)))
    (hα : α < 1/2-1/k₂) (hcap : k₁*(1/2-α) ≤ 4)
    (hQ : 0 < Q) (hε : 0 ≤ ε) (hC : 0 ≤ C)
    (hV : ∀ p ∈ primeWindow (X ^ (1/k₁)) (X ^ (1/k₂)),
      MertensUpperAt γ (min (X ^ (1/k₁)) (X ^ (1/2-α)/p)))
    (hraw : ∀ p ∈ primeWindow (X ^ (1/k₁)) (X ^ (1/k₂)),
      RawUpperSieveBound (divisibleSet A p) (min (X ^ (1/k₁)) (X ^ (1/2-α)/p))
        (X ^ (1/2-α)/p) (Q*(X ^ (1/2-α)/p)) γ ε C) :
    (∑ p ∈ primeWindow (X ^ (1/k₁)) (X ^ (1/k₂)),
      logWeight (X ^ (1/k₂)) p * (siftedSet (divisibleSet A p) (X ^ (1/k₁))).card) <
      (1+1/(2*(Real.log (min (X ^ (1/2-α-1/k₂)) (X ^ (1/k₁))))^2)) *
        (weightedSieveMain (c*Real.sqrt N) X k₁ k₂ α (Real.exp (-γ)*ε*C*Real.exp 2) +
         weightedSieveSecondary X k₁ k₂ α (Real.exp (-γ)*ε*C*Real.exp 2)) +
        Q*X ^ (1/2-α)*weightedReciprocalBound X k₁ k₂ := by
  have hk₂pos : 0 < k₂ := by linarith
  have hX := one_lt_of_large_rpow_cutoff (hN.trans hNX) (hk₂pos.trans hkk)
    (hT.trans_le (min_le_right _ _))
  exact proposition44_from_raw_inputs hgreaves hprime hA hcard hX hk₂pos hkk hT hα hcap hQ hε hC hV hraw

end Oppermann
