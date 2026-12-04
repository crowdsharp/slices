import BrunTitchmarsh.CoprimePrimeRawList
import BrunTitchmarsh.CoprimePrimeCertification
import BrunTitchmarsh.FastSieveConnection
import Mathlib.Tactic.FinCases

set_option Elab.async false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
namespace BrunTitchmarsh

attribute [local irreducible] coprimePrimeSegment

theorem coprimeTrialPrimes_eq : coprimeTrialPrimes=extendedBasePrimes 2000 := by decide +kernel

theorem coprimeTrialPrimes_covers : PrimeListCovers 1 2000 coprimeTrialPrimes := by
  rw [coprimeTrialPrimes_eq]
  exact extendedBasePrimes_covers (by norm_num)

theorem coprimeTrialPrimes_sorted : coprimeTrialPrimes.Pairwise (· < ·) := by
  rw [coprimeTrialPrimes_eq]
  exact extendedBasePrimes_sorted _

theorem coprimePrimeGroups_valid : ∀ i : Fin 30,
    coprimePrimeSegment coprimeTrialProduct (2001+i.val*100000) 100000=
      coprimePrimeGroups[i.val]! := by
  intro i
  fin_cases i
  · exact coprimePrimeGroup0_certificate
  · exact coprimePrimeGroup1_certificate
  · exact coprimePrimeGroup2_certificate
  · exact coprimePrimeGroup3_certificate
  · exact coprimePrimeGroup4_certificate
  · exact coprimePrimeGroup5_certificate
  · exact coprimePrimeGroup6_certificate
  · exact coprimePrimeGroup7_certificate
  · exact coprimePrimeGroup8_certificate
  · exact coprimePrimeGroup9_certificate
  · exact coprimePrimeGroup10_certificate
  · exact coprimePrimeGroup11_certificate
  · exact coprimePrimeGroup12_certificate
  · exact coprimePrimeGroup13_certificate
  · exact coprimePrimeGroup14_certificate
  · exact coprimePrimeGroup15_certificate
  · exact coprimePrimeGroup16_certificate
  · exact coprimePrimeGroup17_certificate
  · exact coprimePrimeGroup18_certificate
  · exact coprimePrimeGroup19_certificate
  · exact coprimePrimeGroup20_certificate
  · exact coprimePrimeGroup21_certificate
  · exact coprimePrimeGroup22_certificate
  · exact coprimePrimeGroup23_certificate
  · exact coprimePrimeGroup24_certificate
  · exact coprimePrimeGroup25_certificate
  · exact coprimePrimeGroup26_certificate
  · exact coprimePrimeGroup27_certificate
  · exact coprimePrimeGroup28_certificate
  · exact coprimePrimeGroup29_certificate

theorem coprimePrimeTail_eq :
    coprimePrimeSegment coprimeTrialProduct 2001 (30*100000)=coprimePrimeTail := by
  rw [coprimePrimeSegment_blocks]
  unfold coprimePrimeTail
  apply List.flatMap_congr
  intro i hi
  exact coprimePrimeGroups_valid ⟨i,List.mem_range.mp hi⟩

theorem coprimePrimeList_covers : PrimeListCovers 1 3002000 coprimePrimeList := by
  unfold coprimePrimeList
  rw [← coprimePrimeTail_eq]
  exact extend_primes_by_coprime_covers coprimeTrialPrimes_covers (by norm_num)
    (by norm_num) (by norm_num) coprimeTrialProduct_eq

theorem coprimePrimeList_sorted : coprimePrimeList.Pairwise (· < ·) := by
  unfold coprimePrimeList
  rw [← coprimePrimeTail_eq]
  exact extend_primes_by_coprime_sorted (W := 3002000) coprimeTrialPrimes_covers coprimeTrialPrimes_sorted

theorem coprimeBasePrimes_covers {W : ℕ} (hW : W ≤ 3002000) :
    PrimeListCovers 1 W (coprimeBasePrimes W) := by
  unfold coprimeBasePrimes
  rw [← sorted_filter_le_eq_takeWhile coprimePrimeList_sorted W]
  exact coprimePrimeList_covers.filter_le hW

theorem coprimeBasePrimes_sorted (W : ℕ) : (coprimeBasePrimes W).Pairwise (· < ·) := by
  unfold coprimeBasePrimes
  rw [← sorted_filter_le_eq_takeWhile coprimePrimeList_sorted W]
  exact coprimePrimeList_sorted.filter _

theorem coprimeWheelPrimes_covers {W : ℕ} (hW : W ≤ 3002000) :
    PrimeListCovers 210 W (coprimeWheelPrimes W) := (coprimeBasePrimes_covers hW).filter_coprime 210

theorem coprimeWheelPrimes_sorted (W : ℕ) : (coprimeWheelPrimes W).Pairwise (· < ·) :=
  (coprimeBasePrimes_sorted W).filter _

end BrunTitchmarsh
