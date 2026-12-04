import Pass72Eta
import BrunTitchmarsh.Table4Enclosures47

namespace TwinBrunSieve.Certificate73
open BrunTitchmarsh

private theorem prime_log_split :
    (∑' p : Nat.Primes, Real.log (p : ℕ)/((p : ℝ)*((p : ℝ)-1))) =
    Real.log 2/2 + Real.log 3/6 + (1/2 : ℝ)*(∑' p : Nat.Primes, largePrimeSlopeTerm p) := by
  have h2 : HasSum (fun p : Nat.Primes => if (p : ℕ)=2 then Real.log 2/2 else 0) (Real.log 2/2) := by
    simpa only [Subtype.ext_iff] using (hasSum_ite_eq (⟨2,Nat.prime_two⟩ : Nat.Primes) (Real.log 2/2))
  have h3 : HasSum (fun p : Nat.Primes => if (p : ℕ)=3 then Real.log 3/6 else 0) (Real.log 3/6) := by
    simpa only [Subtype.ext_iff] using (hasSum_ite_eq (⟨3,Nat.prime_three⟩ : Nat.Primes) (Real.log 3/6))
  have hs := (h2.add h3).add (primeSlopeSeries_summable.hasSum.mul_left (1/2 : ℝ))
  rw [← hs.tsum_eq]
  apply tsum_congr
  intro p
  by_cases h : (p : ℕ) = 2
  · norm_num [h,largePrimeSlopeTerm]
  by_cases k : (p : ℕ) = 3
  · norm_num [k,largePrimeSlopeTerm]
  have h5 : 5 ≤ (p : ℕ) := by
    have := p.property.two_le
    have := p.property.eq_two_or_odd.resolve_left h
    omega
  simp only [if_neg h,if_neg k,zero_add,largePrimeSlopeTerm,if_pos h5]
  ring

theorem eta_identity : Certificate72.etaRatio =
    4*selbergEta 1 + 2*Real.log 2 + (4/3 : ℝ)*Real.log 3 := by
  rw [Certificate72.etaRatio,laurent_linear_coefficient_ratio]
  simp only [manuscriptS1,selbergEta, Nat.primeFactors_one, Finset.sum_empty,add_zero]
  rw [prime_log_split]
  ring

theorem eta_ratio_enclosure : (81814394783/10^10:ℝ) < Certificate72.etaRatio ∧
    Certificate72.etaRatio < 81814408521/10^10 := by
  rw [eta_identity]
  have h := selbergEta_bounds47_1
  have a := precisionLogRows_sound ⟨0,by decide⟩
  change (693147180559/1000000000000:ℝ) ≤ Real.log 2 ∧ Real.log 2 ≤ 693147180560/1000000000000 at a
  have b := precisionLogRows_sound ⟨1,by decide⟩
  change (1098612288664/1000000000000:ℝ) ≤ Real.log 3 ∧ Real.log 3 ≤ 1098612288669/1000000000000 at b
  constructor <;> linarith only [h.1,h.2,a.1,a.2,b.1,b.2]
end TwinBrunSieve.Certificate73
