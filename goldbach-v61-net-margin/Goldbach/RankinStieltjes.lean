import Goldbach.PrimeReciprocalTail

/-! Connection from a reciprocal-prime envelope to the actual finite Rankin
support, preserving strict prime endpoints and the final error factor. -/
open scoped BigOperators
open MeasureTheory Set
noncomputable section
namespace Goldbach
namespace PrimeReciprocalTail

/-- A prime support in (a,b] is bounded by the actual weighted prime sum.
In particular a strict upper endpoint p<b may safely be included here. -/
theorem support_moment_le {P : Finset ℕ} {a b σ : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hσ : 0 ≤ σ) (hprime : ∀ p ∈ P, p.Prime)
    (hlow : ∀ p ∈ P, a < (p : ℝ)) (hhigh : ∀ p ∈ P, (p : ℝ) ≤ b) :
    (∑ p ∈ P, ((p : ℝ)^σ-1)/(p : ℝ)) ≤ moment a b σ := by
  rw [moment_eq_prime_sum]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro p hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr
      ⟨(Nat.floor_lt ha).mpr (hlow p hp), (Nat.le_floor_iff (ha.trans hab)).mpr (hhigh p hp)⟩,
      hprime p hp⟩
  · intro p hp _
    have hpp := (Finset.mem_filter.mp hp).2
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hpp.one_le
    exact div_nonneg (sub_nonneg.mpr (Real.one_le_rpow hp1 hσ)) (Nat.cast_nonneg p)

/-- Since 20,000 is composite, every prime outside the small support is
strictly above the Abel-summation lower endpoint. -/
theorem tail_prime_gt_20k {P : Finset ℕ}
    (hprime : ∀ p ∈ P, p.Prime) (hP5 : ∀ p ∈ P, 5 ≤ p)
    {p : ℕ} (hp : p ∈ P \ RankinSeries.Cutoff.primes 20000) : 20000 < p := by
  have hmem := Finset.mem_sdiff.mp hp
  have hpp := hprime p hmem.1
  have hge : 20000 ≤ p := by
    by_contra! hlt
    exact hmem.2 (ArithmeticSupports.mem_roughPrimes.mpr ⟨hlt,hP5 p hmem.1,hpp⟩)
  have hne : p ≠ 20000 := by
    intro he
    subst p
    have hodd := Nat.odd_iff.mp (hpp.odd_of_ne_two (by norm_num))
    norm_num at hodd
  omega

/-- The real-valued error certified here is twice the undoubled moment error. -/
def logError (α zeff : ℝ) : ℝ :=
  2*((Real.exp α-1)*(delta 20000+delta zeff))

theorem logError_eq (α zeff : ℝ) :
    logError α zeff = (Real.exp α-1)*
      (1/(Real.log zeff)^2+1/(Real.log (20000 : ℝ))^2) := by
  unfold logError delta
  simp only [one_div, mul_inv_rev]
  ring

theorem moment_error_mono {α a b : ℝ} (hα : 0 ≤ α) (ha : 1 < a) (hab : a ≤ b) :
    (Real.exp α-1)*(delta 20000+delta b) ≤
      (Real.exp α-1)*(delta 20000+delta a) := by
  apply mul_le_mul_of_nonneg_left (add_le_add_left (delta_antitone ha hab) _)
  exact sub_nonneg.mpr (Real.one_le_exp_iff.mpr hα)

/-- The actual tail support is now bounded from the reciprocal-prime
hypothesis itself, rather than from a pre-assumed weighted-tail inequality. -/
theorem tail_moment_le_of_envelope {P : Finset ℕ}
    (hprime : ∀ p ∈ P, p.Prime) (hP5 : ∀ p ∈ P, 5 ≤ p)
    {α zeff z B : ℝ} (hα : 0 ≤ α) (heff : 20000 ≤ zeff) (hz : zeff ≤ z)
    (hPz : ∀ p ∈ P, (p : ℝ) < z)
    (hRS : ∀ t ∈ Icc 20000 z, |harmonic t-(Real.log (Real.log t)+B)| ≤ delta t) :
    (∑ p ∈ P \ RankinSeries.Cutoff.primes 20000,
      ((p : ℝ)^(α/Real.log z)-1)/(p : ℝ)) ≤
      (∫ t in (20000 : ℝ)..z, (t^(α/Real.log z)-1)/(t*Real.log t))+
      (Real.exp α-1)*(delta 20000+delta zeff) := by
  have hz1 : 1 < z := by linarith
  have hs := support_moment_le (P := P \ RankinSeries.Cutoff.primes 20000)
    (by norm_num : (0 : ℝ) ≤ 20000) (heff.trans hz)
    (div_nonneg hα (Real.log_pos hz1).le)
    (fun p hp => hprime p (Finset.mem_sdiff.mp hp).1)
    (fun p hp => by exact_mod_cast tail_prime_gt_20k hprime hP5 hp)
    (fun p hp => (hPz p (Finset.mem_sdiff.mp hp).1).le)
  have hm := scaled_moment_le_of_envelope (by norm_num : (1 : ℝ) < 20000)
    (heff.trans hz) hα hRS
  exact hs.trans (hm.trans (add_le_add_left (moment_error_mono hα (by linarith) hz) _))

end PrimeReciprocalTail

namespace RankinSeries
namespace Revision4

/-- The remaining analytic hypothesis is now the reciprocal-prime envelope.
All weighted partial summation and endpoint steps are proved. -/
theorem log_bound_of_reciprocal_envelope {P : Finset ℕ}
    (hprime : ∀ p ∈ P, p.Prime) (hP5 : ∀ p ∈ P, 5 ≤ p)
    (hS : Cutoff.primes 20000 ⊆ P) {α zeff z B : ℝ}
    (hα : 0 ≤ α) (hα4 : α ≤ 4) (heff : 20000 ≤ zeff) (hz : zeff ≤ z)
    (hPz : ∀ p ∈ P, (p : ℝ) < z)
    (hRS : ∀ t ∈ Icc 20000 z,
      |PrimeReciprocalTail.harmonic t-(Real.log (Real.log t)+B)| ≤ PrimeReciprocalTail.delta t) :
    LogDP.rankinLog P (α/Real.log z) ≤
      upperConstant α zeff (PrimeReciprocalTail.logError α zeff) :=
  log_bound_of_prime_moment (fun p hp => le_trans (by norm_num) (hP5 p hp)) hS hα hα4 heff hz
    (PrimeReciprocalTail.tail_moment_le_of_envelope hprime hP5 hα heff hz hPz hRS)

theorem candidate_of_reciprocal_envelope {P : Finset ℕ}
    (hprime : ∀ p ∈ P, p.Prime) (hP5 : ∀ p ∈ P, 5 ≤ p)
    (hS : Cutoff.primes 20000 ⊆ P) {α zeff z u W B : ℝ}
    (hα : 0 ≤ α) (hα4 : α ≤ 4) (heff : 20000 ≤ zeff) (hz : zeff ≤ z)
    (hPz : ∀ p ∈ P, (p : ℝ) < z) (hW : z^u ≤ W)
    (hRS : ∀ t ∈ Icc 20000 z,
      |PrimeReciprocalTail.harmonic t-(Real.log (Real.log t)+B)| ≤ PrimeReciprocalTail.delta t) :
    1-Real.exp (upperConstant α zeff (PrimeReciprocalTail.logError α zeff)-α*u) ≤
      LogDP.normalizedJ P W :=
  LogDP.rankin_kernel_candidate (fun p hp => le_trans (by norm_num) (hP5 p hp))
    (by linarith) hα hW (log_bound_of_reciprocal_envelope hprime hP5 hS hα hα4 heff hz hPz hRS)

end Revision4
end RankinSeries
end Goldbach
