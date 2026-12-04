import Goldbach.AbelTail

/-! The Rankin moment comparison derived from explicit reciprocal-prime
bounds. Rosser--Schoenfeld itself is an input, not a new axiom. -/
open scoped BigOperators
open MeasureTheory Set
noncomputable section
namespace Goldbach
namespace PrimeReciprocalTail

def coefficient (n : ℕ) : ℝ := if n.Prime then 1/(n : ℝ) else 0
def harmonic (t : ℝ) : ℝ := AbelTail.partialSum coefficient t
def moment (a b σ : ℝ) : ℝ :=
  ∑ k ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, ((k : ℝ)^σ-1)*coefficient k

def delta (t : ℝ) : ℝ := 1/(2*(Real.log t)^2)

theorem delta_nonneg (t : ℝ) : 0 ≤ delta t := by unfold delta; positivity

theorem delta_antitone {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) : delta b ≤ delta a := by
  have hlog := Real.log_pos ha
  have hlogab := Real.log_le_log (by linarith : 0 < a) hab
  unfold delta
  apply one_div_le_one_div_of_le (by positivity)
  gcongr

/-- Actual reciprocal-prime sum, with the upper endpoint included. -/
theorem harmonic_eq_prime_sum (t : ℝ) :
    harmonic t = ∑ p ∈ (Finset.Icc 0 ⌊t⌋₊).filter Nat.Prime, 1/(p : ℝ) := by
  simp only [harmonic, AbelTail.partialSum, coefficient, Finset.sum_filter]

theorem moment_eq_prime_sum (a b σ : ℝ) :
    moment a b σ = ∑ p ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime,
      ((p : ℝ)^σ-1)/(p : ℝ) := by
  unfold moment coefficient
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p hp
  split_ifs <;> simp [div_eq_mul_inv]

/-- Derive the weighted moment bound from the cumulative reciprocal-prime
lower bound throughout [a,b] and upper bound at b. -/
theorem moment_le_of_uniform_error {a b B σ ea eb : ℝ} (ha : 1 < a) (hab : a ≤ b)
    (hσ : 0 ≤ σ)
    (hlower : ∀ t ∈ Icc a b, Real.log (Real.log t)+B-ea ≤ harmonic t)
    (hupper : harmonic b ≤ Real.log (Real.log b)+B+eb) :
    moment a b σ ≤ (∫ t in a..b, (t^σ-1)/(t*Real.log t))+
      (b^σ-1)*(ea+eb) := by
  have ht1 : ∀ t ∈ Icc a b, 1 < t := fun t ht => ha.trans_le ht.1
  have ht0 : ∀ t ∈ Icc a b, 0 < t := fun t ht => lt_trans (by norm_num) (ht1 t ht)
  have hlog : ∀ t ∈ Icc a b, 0 < Real.log t := fun t ht => Real.log_pos (ht1 t ht)
  have hf : ∀ t ∈ Icc a b, HasDerivAt (fun t : ℝ => t^σ-1) (σ*t^(σ-1)) t := by
    intro t ht
    exact (Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt (ht0 t ht)))).sub_const 1
  have hg : ∀ t ∈ Icc a b, HasDerivAt (fun t : ℝ => Real.log (Real.log t)+B)
      (1/(t*Real.log t)) t := by
    intro t ht
    convert ((Real.hasDerivAt_log (ne_of_gt (ht0 t ht))).log (ne_of_gt (hlog t ht))).add_const B using 1
    simp [div_eq_mul_inv, mul_comm]
  have hf' : ContinuousOn (fun t : ℝ => σ*t^(σ-1)) (Icc a b) :=
    continuousOn_const.mul (continuousOn_id.rpow_const (fun t ht => Or.inl (ne_of_gt (ht0 t ht))))
  have hlc : ContinuousOn Real.log (Icc a b) :=
    continuousOn_id.log (fun t ht => ne_of_gt (ht0 t ht))
  have hg' : ContinuousOn (fun t : ℝ => 1/(t*Real.log t)) (Icc a b) :=
    continuousOn_const.div (continuousOn_id.mul hlc)
      (fun t ht => mul_ne_zero (ne_of_gt (ht0 t ht)) (ne_of_gt (hlog t ht)))
  have hw := AbelTail.weighted_sum_le coefficient (by linarith : 0 ≤ a) hab hf hg hf' hg'
    (sub_nonneg.mpr (Real.one_le_rpow ha.le hσ))
    (sub_nonneg.mpr (Real.one_le_rpow (ha.le.trans hab) hσ))
    (fun t ht => mul_nonneg hσ (Real.rpow_nonneg (ht0 t ht).le _))
    hlower hupper
  simpa only [moment, mul_one_div] using hw

/-- A decreasing reciprocal-prime error envelope is controlled at the left endpoint. -/
theorem moment_le_of_reciprocal_bounds {a b B σ : ℝ} (ha : 1 < a) (hab : a ≤ b)
    (hσ : 0 ≤ σ)
    (hlower : ∀ t ∈ Icc a b, Real.log (Real.log t)+B-delta t ≤ harmonic t)
    (hupper : harmonic b ≤ Real.log (Real.log b)+B+delta b) :
    moment a b σ ≤ (∫ t in a..b, (t^σ-1)/(t*Real.log t))+
      (b^σ-1)*(delta a+delta b) :=
  moment_le_of_uniform_error ha hab hσ
    (fun t ht => (sub_le_sub_left (delta_antitone ha ht.1) _).trans (hlower t ht)) hupper

/-- A two-sided reciprocal-prime discrepancy envelope is sufficient. -/
theorem moment_le_of_envelope {a b B σ : ℝ} (ha : 1 < a) (hab : a ≤ b) (hσ : 0 ≤ σ)
    (hRS : ∀ t ∈ Icc a b, |harmonic t-(Real.log (Real.log t)+B)| ≤ delta t) :
    moment a b σ ≤ (∫ t in a..b, (t^σ-1)/(t*Real.log t))+
      (b^σ-1)*(delta a+delta b) := by
  apply moment_le_of_reciprocal_bounds ha hab hσ
  · intro t ht
    have hh := (abs_le.mp (hRS t ht)).1
    linarith
  · have hh := (abs_le.mp (hRS b ⟨hab,le_rfl⟩)).2
    linarith

/-- Normalization turns the right-endpoint power into exp(alpha). -/
theorem scaled_moment_le_of_envelope {a z α B : ℝ} (ha : 1 < a) (haz : a ≤ z)
    (hα : 0 ≤ α)
    (hRS : ∀ t ∈ Icc a z, |harmonic t-(Real.log (Real.log t)+B)| ≤ delta t) :
    moment a z (α/Real.log z) ≤
      (∫ t in a..z, (t^(α/Real.log z)-1)/(t*Real.log t))+
      (Real.exp α-1)*(delta a+delta z) := by
  have hz1 : 1 < z := ha.trans_le haz
  have hl := Real.log_pos hz1
  have hpow : z^(α/Real.log z) = Real.exp α := by
    rw [Real.rpow_def_of_pos (by linarith : 0 < z)]
    congr 1
    field_simp
  simpa only [hpow] using moment_le_of_envelope ha haz (div_nonneg hα hl.le) hRS

end PrimeReciprocalTail
end Goldbach
