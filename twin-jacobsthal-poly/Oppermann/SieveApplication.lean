import Oppermann.PublishedSieveInputs

/-! Instantiating the published sieve at the effective cutoff, including all
positivity, exceptional-product, coefficient and closed-form obligations. -/
namespace Oppermann
open scoped BigOperators

noncomputable def weightedSiftedSum (A : Finset ℕ) (X k₁ k₂ : ℝ) : ℝ :=
  ∑ p ∈ primeWindow (X ^ (1/k₁)) (X ^ (1/k₂)),
    logWeight (X ^ (1/k₂)) p * (siftedSet (divisibleSet A p) (X ^ (1/k₁))).card

noncomputable def weightedSieveBound (H X k₁ k₂ α Q γ ε C : ℝ) : ℝ :=
  mertensCorrection (min (X ^ (1/2-α-1/k₂)) (X ^ (1/k₁))) *
    (weightedSieveMain H X k₁ k₂ α (Real.exp (-γ)*ε*C*Real.exp 2) +
     weightedSieveSecondary X k₁ k₂ α (Real.exp (-γ)*ε*C*Real.exp 2)) +
    Q*X ^ (1/2-α)*weightedReciprocalBound X k₁ k₂

theorem rawUpperSieveBound_mono_coefficient {B : Finset ℕ} {u D L γ ε C C' : ℝ}
    (hε : 0 ≤ ε) (hs : 0 < Real.log D/Real.log u) (hCC : C ≤ C')
    (hraw : RawUpperSieveBound B u D L γ ε C) :
    RawUpperSieveBound B u D L γ ε C' := by
  have hh := sieveH_pos hs
  have herr : ε*C*Real.exp 2*sieveH (Real.log D/Real.log u) ≤
      ε*C'*Real.exp 2*sieveH (Real.log D/Real.log u) := by
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCC hε) (Real.exp_pos 2).le) hh.le
  have hmain := mul_le_mul_of_nonneg_left
    (add_le_add_left herr (2*Real.exp γ/(Real.log D/Real.log u)))
    (mul_nonneg (Nat.cast_nonneg B.card) (sieveDensity_pos u).le)
  exact hraw.trans (add_le_add_right hmain _)

/-- No local sieve estimate is assumed: it is instantiated from the named
published theorem and its closed form, with empty B proved separately. -/
theorem rawUpperSieveBound_of_published
    {F C₁ : ℝ → ℝ} {γ : ℝ}
    (hsieve : PublishedUpperSieveInput F C₁) (hform : UpperClosedFormInput γ F)
    {B Q : Finset ℕ} (hB : ∀ b ∈ B, 0 < b) (hQ : ∀ q ∈ Q, q.Prime)
    {u D ε C : ℝ} (hu : 2 ≤ u) (hD : u ≤ D)
    (hε : 0 < ε) (hεmax : ε ≤ 1/74) (hcoeff : C₁ ε ≤ C)
    (hadm : SieveAdmissibleAt Q ε u) (hs3 : Real.log D/Real.log u ≤ 3) :
    RawUpperSieveBound B u D (exceptionalProduct Q*D) γ ε C := by
  have hu1 : 1 < u := by linarith
  have hD1 := hu1.trans_le hD
  have hs : 0 < Real.log D/Real.log u := div_pos (Real.log_pos hD1) (Real.log_pos hu1)
  by_cases hne : B.Nonempty
  · have h := hsieve B Q u D ε hne hB hQ hu hD hε hεmax hadm
    rw [hform _ hs hs3] at h
    exact rawUpperSieveBound_mono_coefficient hε.le hs hcoeff h.le
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    exact rawUpperSieveBound_empty _ _ _ _ _ _

/-- The admissibility hypothesis above D-tilde applies at every effective cutoff. -/
theorem proposition44_raw_inputs_of_published
    {F C₁ : ℝ → ℝ} {γ : ℝ}
    (hsieve : PublishedUpperSieveInput F C₁) (hform : UpperClosedFormInput γ F)
    (hmertens : MertensUpperInput γ)
    {A Q : Finset ℕ} (hA : ConsecutivePositive A) (hQ : ∀ q ∈ Q, q.Prime)
    {X k₁ k₂ α ε C : ℝ} (hX : 1 < X) (hk₁ : 0 < k₁)
    (hα : α < 1/2-1/k₂) (hcap : k₁*(1/2-α) ≤ 4)
    (hT : 1000 < min (X ^ (1/2-α-1/k₂)) (X ^ (1/k₁)))
    (hε : 0 < ε) (hεmax : ε ≤ 1/74) (hcoeff : C₁ ε ≤ C)
    (hadm : SieveAdmissibleAbove Q ε (min (X ^ (1/2-α-1/k₂)) (X ^ (1/k₁)))) :
    ∀ p ∈ primeWindow (X ^ (1/k₁)) (X ^ (1/k₂)),
      MertensUpperAt γ (min (X ^ (1/k₁)) (X ^ (1/2-α)/p)) ∧
      RawUpperSieveBound (divisibleSet A p) (min (X ^ (1/k₁)) (X ^ (1/2-α)/p))
        (X ^ (1/2-α)/p) (exceptionalProduct Q*(X ^ (1/2-α)/p)) γ ε C := by
  intro p hp
  obtain ⟨_,hpLo,hpHi⟩ := mem_primeWindow.mp hp
  have hT1 : 1 < min (X ^ (1/2-α-1/k₂)) (X ^ (1/k₁)) := by linarith
  obtain ⟨hTu,_,hs3⟩ := proposition44_effective_cutoff_domain hX hk₁ hα hcap hpLo hpHi.le hT1
  have hu1000 := hT.trans_le hTu
  have hu2 : 2 ≤ min (X ^ (1/k₁)) (X ^ (1/2-α)/p) := by linarith
  refine ⟨hmertens _ (by linarith), ?_⟩
  apply rawUpperSieveBound_of_published hsieve hform
    (fun b hb => consecutivePositive_pos hA b (Finset.mem_filter.mp hb).1)
    hQ hu2 (min_le_right _ _) hε hεmax hcoeff (hadm _ hTu) hs3

/-- Proposition 4.4 from the published analytic inputs and the actual product
condition (7), rather than a separate raw estimate for every prime. -/
theorem proposition44_from_published_inputs
    (hgreaves : GreavesLogInput) (hprime : ReciprocalPrimeInput)
    {F C₁ : ℝ → ℝ} {γ : ℝ}
    (hsieve : PublishedUpperSieveInput F C₁) (hform : UpperClosedFormInput γ F)
    (hmertens : MertensUpperInput γ)
    {A Q : Finset ℕ} (hA : ConsecutivePositive A) (hQ : ∀ q ∈ Q, q.Prime)
    {H X k₁ k₂ α ε C : ℝ} (hcard : (A.card : ℝ) ≤ H)
    (hX : 1 < X) (hk₂ : 0 < k₂) (hkk : k₂ < k₁)
    (hT : 1000 < min (X ^ (1/2-α-1/k₂)) (X ^ (1/k₁)))
    (hα : α < 1/2-1/k₂) (hcap : k₁*(1/2-α) ≤ 4)
    (hε : 0 < ε) (hεmax : ε ≤ 1/74) (hC : 0 ≤ C) (hcoeff : C₁ ε ≤ C)
    (hadm : SieveAdmissibleAbove Q ε (min (X ^ (1/2-α-1/k₂)) (X ^ (1/k₁)))) :
    (∑ p ∈ primeWindow (X ^ (1/k₁)) (X ^ (1/k₂)),
      logWeight (X ^ (1/k₂)) p * (siftedSet (divisibleSet A p) (X ^ (1/k₁))).card) <
      mertensCorrection (min (X ^ (1/2-α-1/k₂)) (X ^ (1/k₁))) *
        (weightedSieveMain H X k₁ k₂ α (Real.exp (-γ)*ε*C*Real.exp 2) +
         weightedSieveSecondary X k₁ k₂ α (Real.exp (-γ)*ε*C*Real.exp 2)) +
        exceptionalProduct Q*X ^ (1/2-α)*weightedReciprocalBound X k₁ k₂ := by
  have hinputs := proposition44_raw_inputs_of_published hsieve hform hmertens hA hQ hX
    (hk₂.trans hkk) hα hcap hT hε hεmax hcoeff hadm
  exact proposition44_from_raw_inputs hgreaves hprime hA hcard hX hk₂ hkk hT hα hcap
    (exceptionalProduct_pos hQ) hε.le hC
    (fun p hp => (hinputs p hp).1) (fun p hp => (hinputs p hp).2)

/-- General Q={2} specialization from an odd-prime partial Mertens estimate. -/
theorem proposition44_from_partial_mertens
    (hgreaves : GreavesLogInput) (hprime : ReciprocalPrimeInput)
    {F C₁ : ℝ → ℝ} {γ : ℝ}
    (hsieve : PublishedUpperSieveInput F C₁) (hform : UpperClosedFormInput γ F)
    (hmertens : MertensUpperInput γ)
    {Z ε : ℝ} (hpartial : PartialMertensInput Z ε) (hZ : 1000 < Z)
    {A : Finset ℕ} (hA : ConsecutivePositive A)
    {H X k₁ k₂ α C : ℝ} (hcard : (A.card : ℝ) ≤ H)
    (hX : 1 < X) (hk₂ : 0 < k₂) (hkk : k₂ < k₁)
    (hTZ : Z ≤ min (X ^ (1/2-α-1/k₂)) (X ^ (1/k₁)))
    (hα : α < 1/2-1/k₂) (hcap : k₁*(1/2-α) ≤ 4)
    (hε : 0 < ε) (hεmax : ε ≤ 1/74) (hC : 0 ≤ C) (hcoeff : C₁ ε ≤ C) :
    (∑ p ∈ primeWindow (X ^ (1/k₁)) (X ^ (1/k₂)),
      logWeight (X ^ (1/k₂)) p * (siftedSet (divisibleSet A p) (X ^ (1/k₁))).card) <
      mertensCorrection (min (X ^ (1/2-α-1/k₂)) (X ^ (1/k₁))) *
        (weightedSieveMain H X k₁ k₂ α (Real.exp (-γ)*ε*C*Real.exp 2) +
         weightedSieveSecondary X k₁ k₂ α (Real.exp (-γ)*ε*C*Real.exp 2)) +
        2*X ^ (1/2-α)*weightedReciprocalBound X k₁ k₂ := by
  have hadm := admissibleAbove_two_of_partial_mertens hpartial (by linarith) hε.le hTZ
  have h := proposition44_from_published_inputs hgreaves hprime hsieve hform hmertens hA
    (by intro q hq; have he := Finset.mem_singleton.mp hq; subst q; exact Nat.prime_two)
    hcard hX hk₂ hkk (hZ.trans_le hTZ) hα hcap hε hεmax hC hcoeff hadm
  simpa only [exceptionalProduct_two] using h

/-- The first window's admissible epsilon and C1 are now derived from the
published partial product estimate, coefficient table and monotonicity. -/
theorem proposition44_window1_upper
    (hgreaves : GreavesLogInput) (hprime : ReciprocalPrimeInput)
    {F C₁ : ℝ → ℝ} {γ : ℝ}
    (hsieve : PublishedUpperSieveInput F C₁) (hform : UpperClosedFormInput γ F)
    (hmertens : MertensUpperInput γ) (hcoeff : UpperCoefficientInput C₁)
    (hpartial : PartialMertensInput 7080 (113/100000))
    {A : Finset ℕ} (hA : ConsecutivePositive A)
    {H X k₁ k₂ α : ℝ} (hcard : (A.card : ℝ) ≤ H)
    (hX : 1 < X) (hk₂ : 0 < k₂) (hkk : k₂ < k₁)
    (hTZ : 7080 ≤ min (X ^ (1/2-α-1/k₂)) (X ^ (1/k₁)))
    (hα : α < 1/2-1/k₂) (hcap : k₁*(1/2-α) ≤ 4) :
    weightedSiftedSum A X k₁ k₂ < weightedSieveBound H X k₁ k₂ α 2 γ (113/100000) 115 := by
  obtain ⟨hε,hεmax,_,hC⟩ := window1_epsilon_and_upper_coefficient hcoeff
  exact proposition44_from_partial_mertens hgreaves hprime hsieve hform hmertens
    hpartial (by norm_num) hA hcard hX hk₂ hkk hTZ hα hcap hε hεmax (by norm_num) hC

/-- The second window uses the stronger published partial-product estimate. -/
theorem proposition44_window2_upper
    (hgreaves : GreavesLogInput) (hprime : ReciprocalPrimeInput)
    {F C₁ : ℝ → ℝ} {γ : ℝ}
    (hsieve : PublishedUpperSieveInput F C₁) (hform : UpperClosedFormInput γ F)
    (hmertens : MertensUpperInput γ) (hcoeff : UpperCoefficientInput C₁)
    (hpartial : PartialMertensInput 100000 (7/25000))
    {A : Finset ℕ} (hA : ConsecutivePositive A)
    {H X k₁ k₂ α : ℝ} (hcard : (A.card : ℝ) ≤ H)
    (hX : 1 < X) (hk₂ : 0 < k₂) (hkk : k₂ < k₁)
    (hTZ : 100000 ≤ min (X ^ (1/2-α-1/k₂)) (X ^ (1/k₁)))
    (hα : α < 1/2-1/k₂) (hcap : k₁*(1/2-α) ≤ 4) :
    weightedSiftedSum A X k₁ k₂ < weightedSieveBound H X k₁ k₂ α 2 γ (7/25000) 109 := by
  obtain ⟨hε,hεmax,_,hC⟩ := window2_epsilon_and_upper_coefficient hcoeff
  exact proposition44_from_partial_mertens hgreaves hprime hsieve hform hmertens
    hpartial (by norm_num) hA hcard hX hk₂ hkk hTZ hα hcap hε hεmax (by norm_num) hC

end Oppermann
