import Goldbach.CartesianWindowTransfer

/-! Conditional prime-box comparison with actual finite sums and nested integrals.
The reciprocal-prime envelope and smooth decreasing integrated sections remain
explicit hypotheses. No simplex or discontinuous-kernel regularity is asserted. -/
set_option Elab.async false
open scoped BigOperators
open MeasureTheory Set
noncomputable section
namespace Goldbach
namespace ArithmeticSupports
open Cartesian WindowTensor

def jDensity (t : ℝ) : ℝ := 2/(t*Real.log t)

def jDiscreteBox (z U : ℝ) (n : ℕ) (F : List ℝ → ℝ) : ℝ :=
  discrete (primeJWindow z U) LogDP.jWeight n F []

def jModelBox (z U : ℝ) (n : ℕ) (F : List ℝ → ℝ) : ℝ :=
  model z U jDensity n F []

/-- Every section after integrating a suffix is C1 and decreasing in the next
coordinate. Only prefixes whose lengths add to the original dimension occur. -/
def smoothDecreasingSections (z U : ℝ) (N : ℕ) (F : List ℝ → ℝ) : Prop :=
  ∀ k < N, ∀ xs : List ℝ, xs.length+k+1=N → inWindow z U xs →
    ∃ D : ℝ → ℝ,
      (∀ t ∈ Icc z U, HasDerivAt (fun t => model z U jDensity k F (t::xs)) (D t) t) ∧
      ContinuousOn D (Icc z U) ∧ (∀ t ∈ Icc z U, D t ≤ 0)

theorem jDensity_nonneg {z U : ℝ} (hz : 1 < z) {t : ℝ} (ht : t ∈ Icc z U) :
    0 ≤ jDensity t := by
  exact div_nonneg (by norm_num) (mul_nonneg (by linarith [ht.1])
    (Real.log_pos (hz.trans_le ht.1)).le)

theorem jDensity_integrable {z U : ℝ} (hz : 1 < z) (hzu : z ≤ U) :
    IntervalIntegrable jDensity volume z U :=
  ((continuousOn_jWindowDensity hz).mono (by rw [uIcc_of_le hzu])).intervalIntegrable

theorem jDensity_mass_le {z U : ℝ} (hz : 3 < z) (hzu : z ≤ U) :
    (∫ t in z..U, jDensity t) ≤ jWeightLogEnvelope z U := by
  rw [show jDensity = (fun t : ℝ => 2/(t*Real.log t)) from rfl,
    integral_jWindowDensity (by linarith) hzu,
    jWindowModel_eq_log_ratio (by linarith) (by linarith)]
  exact le_add_of_nonneg_right (jWeightLogError_nonneg hz)

theorem primeJWindow_weight_nonneg {z U : ℝ} (hz : 3 < z) (hzu : z ≤ U) :
    ∀ p ∈ primeJWindow z U, 0 ≤ LogDP.jWeight p := by
  intro p hp
  have h := ((mem_primeJWindow (by linarith : 0 ≤ U)).mp hp).2.1
  apply LogDP.jWeight_nonneg
  exact_mod_cast (show (3 : ℝ) ≤ p by linarith)

theorem primeJWindow_mass_le_envelope {z U C : ℝ} (hz : 3 < z) (hzu : z ≤ U)
    (hRS : ∀ t ∈ Icc z U,
      |PrimeReciprocalTail.harmonic t-(Real.log (Real.log t)+C)| ≤ PrimeReciprocalTail.delta t) :
    firstMass (primeJWindow z U) LogDP.jWeight ≤ jWeightLogEnvelope z U := by
  have hp := fun p (h : p ∈ primeJWindow z U) => (mem_primeJWindow (by linarith : 0 ≤ U)).mp h
  exact firstMass_le_log_of_endpoint_abs hz hzu (fun p h => (hp p h).1)
    (fun p h => (hp p h).2.1) (fun p h => (hp p h).2.2)
    (hRS z ⟨le_rfl,hzu⟩) (hRS U ⟨hzu,le_rfl⟩)

theorem smoothSections_integrable {z U : ℝ} {N : ℕ} {F : List ℝ → ℝ}
    (hz : 1 < z) (hzu : z ≤ U) (hs : smoothDecreasingSections z U N F) :
    integrableSections z U jDensity N F := by
  intro k hk xs hlen hx
  obtain ⟨D,hd,_,_⟩ := hs k hk xs hlen hx
  have hc : ContinuousOn (fun t => model z U jDensity k F (t::xs)) (Icc z U) :=
    fun t ht => (hd t ht).continuousAt.continuousWithinAt
  exact ((hc.mul (continuousOn_jWindowDensity hz)).mono
    (by rw [uIcc_of_le hzu])).intervalIntegrable

/-- The n-coordinate error is at most n*epsilon*M*w^(n-1), with the original
kernel bounded by M and w the proven first-moment envelope. -/
theorem jBox_error {z U C M : ℝ} (N : ℕ) (F : List ℝ → ℝ)
    (hz : 3 < z) (hzu : z ≤ U) (hm : 0 ≤ M)
    (hF : ∀ xs : List ℝ, xs.length=N → inWindow z U xs → 0 ≤ F xs ∧ F xs ≤ M)
    (hs : smoothDecreasingSections z U N F)
    (hRS : ∀ t ∈ Icc z U,
      |PrimeReciprocalTail.harmonic t-(Real.log (Real.log t)+C)| ≤ PrimeReciprocalTail.delta t) :
    |jDiscreteBox z U N F-jModelBox z U N F| ≤
      errorBudget N (jWeightLogError z) M (jWeightLogEnvelope z U) := by
  have hz1 : 1 < z := by linarith
  have hw := jWeightLogEnvelope_nonneg hz hzu
  have he := jWeightLogError_nonneg hz
  have hi := smoothSections_integrable hz1 hzu hs
  have bound := model_bounds hzu hm hw (fun t ht => jDensity_nonneg hz1 ht)
    (jDensity_integrable hz1 hzu) (jDensity_mass_le hz hzu) hF hi
  apply error_of_marginals _ _ _ _ _ N F (primeJWindow_weight_nonneg hz hzu)
    (fun p hp => ((mem_primeJWindow (by linarith : 0 ≤ U)).mp hp).2) he hm hw
    (primeJWindow_mass_le_envelope hz hzu hRS)
  intro k hk xs hlen hx
  obtain ⟨D,hd,hc,hn⟩ := hs k hk xs hlen hx
  have hb := bound k (U::xs) (by simp only [List.length_cons]; omega)
    (inWindow_cons ⟨hzu,le_rfl⟩ hx)
  have ha := bound k (z::xs) (by simp only [List.length_cons]; omega)
    (inWindow_cons ⟨le_rfl,hzu⟩ hx)
  have h := weightedJWindow_error_of_reciprocal_envelope hz hzu hd hc hb.1 hn hRS
  change |(∑ p ∈ primeJWindow z U, LogDP.jWeight p*model z U jDensity k F ((p : ℝ)::xs))-
    model z U jDensity (k+1) F xs| ≤ jWeightLogError z*model z U jDensity k F (z::xs) at h
  exact h.trans (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left ha.2 he)

theorem jBox_normalized_error {z U C M : ℝ} (n : ℕ) (F : List ℝ → ℝ)
    (hz : 3 < z) (hzu : z ≤ U) (hm : 0 ≤ M)
    (hF : ∀ xs : List ℝ, xs.length=n+1 → inWindow z U xs → 0 ≤ F xs ∧ F xs ≤ M)
    (hs : smoothDecreasingSections z U (n+1) F)
    (hRS : ∀ t ∈ Icc z U,
      |PrimeReciprocalTail.harmonic t-(Real.log (Real.log t)+C)| ≤ PrimeReciprocalTail.delta t) :
    |jDiscreteBox z U (n+1) F/((n+1).factorial : ℝ)-
      jModelBox z U (n+1) F/((n+1).factorial : ℝ)| ≤
      jWeightLogError z*M*(jWeightLogEnvelope z U)^n/(n.factorial : ℝ) := by
  have h := div_le_div_of_nonneg_right (jBox_error (n+1) F hz hzu hm hF hs hRS)
    (show 0 ≤ ((n+1).factorial : ℝ) by positivity)
  rw [errorBudget_div_factorial] at h
  simpa only [← sub_div, abs_div, abs_of_nonneg (show 0 ≤ ((n+1).factorial : ℝ) by positivity)] using h

theorem jBox_pair_error {z U C M : ℝ} (F : List ℝ → ℝ)
    (hz : 3 < z) (hzu : z ≤ U) (hm : 0 ≤ M)
    (hF : ∀ xs : List ℝ, xs.length=2 → inWindow z U xs → 0 ≤ F xs ∧ F xs ≤ M)
    (hs : smoothDecreasingSections z U 2 F)
    (hRS : ∀ t ∈ Icc z U,
      |PrimeReciprocalTail.harmonic t-(Real.log (Real.log t)+C)| ≤ PrimeReciprocalTail.delta t) :
    |jDiscreteBox z U 2 F/2-jModelBox z U 2 F/2| ≤
      jWeightLogError z*M*jWeightLogEnvelope z U := by
  simpa only [Nat.factorial, Nat.cast_ofNat, Nat.cast_one, Nat.mul_one, pow_one, div_one]
    using jBox_normalized_error 1 F hz hzu hm hF hs hRS

theorem jBox_quad_error {z U C M : ℝ} (F : List ℝ → ℝ)
    (hz : 3 < z) (hzu : z ≤ U) (hm : 0 ≤ M)
    (hF : ∀ xs : List ℝ, xs.length=4 → inWindow z U xs → 0 ≤ F xs ∧ F xs ≤ M)
    (hs : smoothDecreasingSections z U 4 F)
    (hRS : ∀ t ∈ Icc z U,
      |PrimeReciprocalTail.harmonic t-(Real.log (Real.log t)+C)| ≤ PrimeReciprocalTail.delta t) :
    |jDiscreteBox z U 4 F/24-jModelBox z U 4 F/24| ≤
      jWeightLogError z*M*(jWeightLogEnvelope z U)^3/6 := by
  convert jBox_normalized_error 3 F hz hzu hm hF hs hRS using 1

end ArithmeticSupports
end Goldbach
