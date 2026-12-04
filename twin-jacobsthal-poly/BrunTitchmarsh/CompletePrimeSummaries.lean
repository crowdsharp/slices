import BrunTitchmarsh.CoprimePrimeList
import BrunTitchmarsh.CompletePrimeSummaryGroup0
import BrunTitchmarsh.CompletePrimeSummaryGroup1
import BrunTitchmarsh.CompletePrimeSummaryGroup2
import BrunTitchmarsh.CompletePrimeSummaryGroup3
import BrunTitchmarsh.CompletePrimeSummaryGroup4
import BrunTitchmarsh.CompletePrimeSummaryGroup5
import BrunTitchmarsh.CompletePrimeSummaryGroup6
import BrunTitchmarsh.CompletePrimeSummaryGroup7
import BrunTitchmarsh.CompletePrimeSummaryGroup8
import BrunTitchmarsh.CompletePrimeSummaryGroup9
import BrunTitchmarsh.CompletePrimeSummaryGroup10
import BrunTitchmarsh.CompletePrimeSummaryGroup11
import BrunTitchmarsh.CompletePrimeSummaryGroup12
import BrunTitchmarsh.CompletePrimeSummaryGroup13
import BrunTitchmarsh.CompletePrimeSummaryGroup14
import BrunTitchmarsh.CompletePrimeSummaryGroup15
import BrunTitchmarsh.CompletePrimeSummaryGroup16
import BrunTitchmarsh.CompletePrimeSummaryGroup17
import BrunTitchmarsh.CompletePrimeSummaryGroup18
import BrunTitchmarsh.CompletePrimeSummaryGroup19
import BrunTitchmarsh.CompletePrimeSummaryGroup20
import BrunTitchmarsh.CompletePrimeSummaryGroup21
import BrunTitchmarsh.CompletePrimeSummaryGroup22
import BrunTitchmarsh.CompletePrimeSummaryGroup23
import BrunTitchmarsh.CompletePrimeSummaryGroup24
import BrunTitchmarsh.CompletePrimeSummaryGroup25
import BrunTitchmarsh.CompletePrimeSummaryGroup26
import BrunTitchmarsh.CompletePrimeSummaryGroup27
import BrunTitchmarsh.CompletePrimeSummaryGroup28
import BrunTitchmarsh.CompletePrimeSummaryGroup29

set_option Elab.async false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
namespace BrunTitchmarsh

attribute [local irreducible] primeSummary primeTailTotals List.filter List.takeWhile

def completePrimeTrialValues : Array ((ℕ × ℕ) × ℕ) := #[((1148880164845,301297760330114),303), ((1148880164845,301297760330114),303), ((1148880164845,301297760330114),303), ((1148880164845,301297760330114),303), ((1148880164845,301297760330114),303), ((1148880164845,301297760330114),303), ((1148880164845,301297760330114),303), ((1148880164845,301297760330114),303), ((1148880164845,301297760330114),303), ((1148880164845,301297760330114),303), ((1148880164845,301297760330114),303), ((1148880164845,301297760330114),303), ((1148880164845,301297760330114),303), ((1148880164845,301297760330114),303), ((1148880164845,301297760330114),303)]
def completePrimeGroupValues : Array (Array ((ℕ × ℕ) × ℕ)) := #[completePrimeGroupValues0, completePrimeGroupValues1, completePrimeGroupValues2, completePrimeGroupValues3, completePrimeGroupValues4, completePrimeGroupValues5, completePrimeGroupValues6, completePrimeGroupValues7, completePrimeGroupValues8, completePrimeGroupValues9, completePrimeGroupValues10, completePrimeGroupValues11, completePrimeGroupValues12, completePrimeGroupValues13, completePrimeGroupValues14, completePrimeGroupValues15, completePrimeGroupValues16, completePrimeGroupValues17, completePrimeGroupValues18, completePrimeGroupValues19, completePrimeGroupValues20, completePrimeGroupValues21, completePrimeGroupValues22, completePrimeGroupValues23, completePrimeGroupValues24, completePrimeGroupValues25, completePrimeGroupValues26, completePrimeGroupValues27, completePrimeGroupValues28, completePrimeGroupValues29]
def completePrimeSummaryValues : Array ((ℕ × ℕ) × ℕ) := #[((1580878789574,11733161757596660),11734), ((1601690073299,14682203380168551),14683), ((1620103745731,17983240207518351),17984), ((1638224700764,22043276449434511),22044), ((1657844811827,27607315689664961),27608), ((1675290087547,33859350580225793),33860), ((1692421731502,41537384843525204),41538), ((1712183401186,52830424366881498),52831), ((1727578352336,63950455156800475),63951), ((1743817995120,78497487636107870),78498), ((1759865060978,96468519730266627),96469), ((1777265654940,121126554531491555),121127), ((1792782387453,148932585564998307),148933), ((1808023999935,183071616048274495),183072), ((1820331513803,216815640663352853),216816)]

theorem completePrimeTrial_summaries : ∀ k : Fin 15,
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimeTrialPrimes = completePrimeTrialValues[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeSummary_arithmetic : ∀ k : Fin 15,
    completePrimeTrialValues[k.val]! +
      ((List.range 30).map (fun i => (completePrimeGroupValues[i]!)[k.val]!)).sum =
        completePrimeSummaryValues[k.val]! := by decide +kernel

theorem completePrimeSummary_certificate (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeList = completePrimeSummaryValues[k.val]! := by
  have h : ∀ i : Fin 30,
      primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeGroups[i.val]! =
        (completePrimeGroupValues[i.val]!)[k.val]! := by
    exact (Fin.cases (completePrimeGroup0_summaries k) (Fin.cases (completePrimeGroup1_summaries k) (Fin.cases (completePrimeGroup2_summaries k) (Fin.cases (completePrimeGroup3_summaries k) (Fin.cases (completePrimeGroup4_summaries k) (Fin.cases (completePrimeGroup5_summaries k) (Fin.cases (completePrimeGroup6_summaries k) (Fin.cases (completePrimeGroup7_summaries k) (Fin.cases (completePrimeGroup8_summaries k) (Fin.cases (completePrimeGroup9_summaries k) (Fin.cases (completePrimeGroup10_summaries k) (Fin.cases (completePrimeGroup11_summaries k) (Fin.cases (completePrimeGroup12_summaries k) (Fin.cases (completePrimeGroup13_summaries k) (Fin.cases (completePrimeGroup14_summaries k) (Fin.cases (completePrimeGroup15_summaries k) (Fin.cases (completePrimeGroup16_summaries k) (Fin.cases (completePrimeGroup17_summaries k) (Fin.cases (completePrimeGroup18_summaries k) (Fin.cases (completePrimeGroup19_summaries k) (Fin.cases (completePrimeGroup20_summaries k) (Fin.cases (completePrimeGroup21_summaries k) (Fin.cases (completePrimeGroup22_summaries k) (Fin.cases (completePrimeGroup23_summaries k) (Fin.cases (completePrimeGroup24_summaries k) (Fin.cases (completePrimeGroup25_summaries k) (Fin.cases (completePrimeGroup26_summaries k) (Fin.cases (completePrimeGroup27_summaries k) (Fin.cases (completePrimeGroup28_summaries k) (Fin.cases (completePrimeGroup29_summaries k) (fun i => Fin.elim0 i)))))))))))))))))))))))))))))))
  unfold coprimePrimeList
  rw [primeSummary_append,completePrimeTrial_summaries]
  unfold coprimePrimeTail
  rw [primeSummary_flatMap]
  have hm : ((List.range 30).map (fun i => primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeGroups[i]!)) =
      ((List.range 30).map (fun i => (completePrimeGroupValues[i]!)[k.val]!)) := by
    apply List.map_congr_left
    intro i hi
    exact h ⟨i,List.mem_range.mp hi⟩
  rw [hm]
  exact completePrimeSummary_arithmetic k

theorem completeRung125000_prime_summary :
    primeTailTotals 1000000000000 125000 (coprimeWheelPrimes 125000) 1 1 = (1580878789574,11733161757596660) ∧
      (coprimeBasePrimes 125000).length = 11734 := by
  have h := completePrimeSummary_certificate ⟨0,by decide⟩
  change primeSummary 1000000000000 125000 coprimePrimeList = ((1580878789574,11733161757596660),11734) at h
  rw [primeSummary_eq,sorted_filter_le_eq_takeWhile coprimePrimeList_sorted 125000] at h
  exact ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩

theorem completeRung160000_prime_summary :
    primeTailTotals 1000000000000 160000 (coprimeWheelPrimes 160000) 1 1 = (1601690073299,14682203380168551) ∧
      (coprimeBasePrimes 160000).length = 14683 := by
  have h := completePrimeSummary_certificate ⟨1,by decide⟩
  change primeSummary 1000000000000 160000 coprimePrimeList = ((1601690073299,14682203380168551),14683) at h
  rw [primeSummary_eq,sorted_filter_le_eq_takeWhile coprimePrimeList_sorted 160000] at h
  exact ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩

theorem completeRung200000_prime_summary :
    primeTailTotals 1000000000000 200000 (coprimeWheelPrimes 200000) 1 1 = (1620103745731,17983240207518351) ∧
      (coprimeBasePrimes 200000).length = 17984 := by
  have h := completePrimeSummary_certificate ⟨2,by decide⟩
  change primeSummary 1000000000000 200000 coprimePrimeList = ((1620103745731,17983240207518351),17984) at h
  rw [primeSummary_eq,sorted_filter_le_eq_takeWhile coprimePrimeList_sorted 200000] at h
  exact ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩

theorem completeRung250000_prime_summary :
    primeTailTotals 1000000000000 250000 (coprimeWheelPrimes 250000) 1 1 = (1638224700764,22043276449434511) ∧
      (coprimeBasePrimes 250000).length = 22044 := by
  have h := completePrimeSummary_certificate ⟨3,by decide⟩
  change primeSummary 1000000000000 250000 coprimePrimeList = ((1638224700764,22043276449434511),22044) at h
  rw [primeSummary_eq,sorted_filter_le_eq_takeWhile coprimePrimeList_sorted 250000] at h
  exact ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩

theorem completeRung320000_prime_summary :
    primeTailTotals 1000000000000 320000 (coprimeWheelPrimes 320000) 1 1 = (1657844811827,27607315689664961) ∧
      (coprimeBasePrimes 320000).length = 27608 := by
  have h := completePrimeSummary_certificate ⟨4,by decide⟩
  change primeSummary 1000000000000 320000 coprimePrimeList = ((1657844811827,27607315689664961),27608) at h
  rw [primeSummary_eq,sorted_filter_le_eq_takeWhile coprimePrimeList_sorted 320000] at h
  exact ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩

theorem completeRung400000_prime_summary :
    primeTailTotals 1000000000000 400000 (coprimeWheelPrimes 400000) 1 1 = (1675290087547,33859350580225793) ∧
      (coprimeBasePrimes 400000).length = 33860 := by
  have h := completePrimeSummary_certificate ⟨5,by decide⟩
  change primeSummary 1000000000000 400000 coprimePrimeList = ((1675290087547,33859350580225793),33860) at h
  rw [primeSummary_eq,sorted_filter_le_eq_takeWhile coprimePrimeList_sorted 400000] at h
  exact ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩

theorem completeRung500000_prime_summary :
    primeTailTotals 1000000000000 500000 (coprimeWheelPrimes 500000) 1 1 = (1692421731502,41537384843525204) ∧
      (coprimeBasePrimes 500000).length = 41538 := by
  have h := completePrimeSummary_certificate ⟨6,by decide⟩
  change primeSummary 1000000000000 500000 coprimePrimeList = ((1692421731502,41537384843525204),41538) at h
  rw [primeSummary_eq,sorted_filter_le_eq_takeWhile coprimePrimeList_sorted 500000] at h
  exact ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩

theorem completeRung650000_prime_summary :
    primeTailTotals 1000000000000 650000 (coprimeWheelPrimes 650000) 1 1 = (1712183401186,52830424366881498) ∧
      (coprimeBasePrimes 650000).length = 52831 := by
  have h := completePrimeSummary_certificate ⟨7,by decide⟩
  change primeSummary 1000000000000 650000 coprimePrimeList = ((1712183401186,52830424366881498),52831) at h
  rw [primeSummary_eq,sorted_filter_le_eq_takeWhile coprimePrimeList_sorted 650000] at h
  exact ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩

theorem completeRung800000_prime_summary :
    primeTailTotals 1000000000000 800000 (coprimeWheelPrimes 800000) 1 1 = (1727578352336,63950455156800475) ∧
      (coprimeBasePrimes 800000).length = 63951 := by
  have h := completePrimeSummary_certificate ⟨8,by decide⟩
  change primeSummary 1000000000000 800000 coprimePrimeList = ((1727578352336,63950455156800475),63951) at h
  rw [primeSummary_eq,sorted_filter_le_eq_takeWhile coprimePrimeList_sorted 800000] at h
  exact ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩

theorem completeRung1000000_prime_summary :
    primeTailTotals 1000000000000 1000000 (coprimeWheelPrimes 1000000) 1 1 = (1743817995120,78497487636107870) ∧
      (coprimeBasePrimes 1000000).length = 78498 := by
  have h := completePrimeSummary_certificate ⟨9,by decide⟩
  change primeSummary 1000000000000 1000000 coprimePrimeList = ((1743817995120,78497487636107870),78498) at h
  rw [primeSummary_eq,sorted_filter_le_eq_takeWhile coprimePrimeList_sorted 1000000] at h
  exact ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩

theorem completeRung1250000_prime_summary :
    primeTailTotals 1000000000000 1250000 (coprimeWheelPrimes 1250000) 1 1 = (1759865060978,96468519730266627) ∧
      (coprimeBasePrimes 1250000).length = 96469 := by
  have h := completePrimeSummary_certificate ⟨10,by decide⟩
  change primeSummary 1000000000000 1250000 coprimePrimeList = ((1759865060978,96468519730266627),96469) at h
  rw [primeSummary_eq,sorted_filter_le_eq_takeWhile coprimePrimeList_sorted 1250000] at h
  exact ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩

theorem completeRung1600000_prime_summary :
    primeTailTotals 1000000000000 1600000 (coprimeWheelPrimes 1600000) 1 1 = (1777265654940,121126554531491555) ∧
      (coprimeBasePrimes 1600000).length = 121127 := by
  have h := completePrimeSummary_certificate ⟨11,by decide⟩
  change primeSummary 1000000000000 1600000 coprimePrimeList = ((1777265654940,121126554531491555),121127) at h
  rw [primeSummary_eq,sorted_filter_le_eq_takeWhile coprimePrimeList_sorted 1600000] at h
  exact ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩

theorem completeRung2000000_prime_summary :
    primeTailTotals 1000000000000 2000000 (coprimeWheelPrimes 2000000) 1 1 = (1792782387453,148932585564998307) ∧
      (coprimeBasePrimes 2000000).length = 148933 := by
  have h := completePrimeSummary_certificate ⟨12,by decide⟩
  change primeSummary 1000000000000 2000000 coprimePrimeList = ((1792782387453,148932585564998307),148933) at h
  rw [primeSummary_eq,sorted_filter_le_eq_takeWhile coprimePrimeList_sorted 2000000] at h
  exact ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩

theorem completeRung2500000_prime_summary :
    primeTailTotals 1000000000000 2500000 (coprimeWheelPrimes 2500000) 1 1 = (1808023999935,183071616048274495) ∧
      (coprimeBasePrimes 2500000).length = 183072 := by
  have h := completePrimeSummary_certificate ⟨13,by decide⟩
  change primeSummary 1000000000000 2500000 coprimePrimeList = ((1808023999935,183071616048274495),183072) at h
  rw [primeSummary_eq,sorted_filter_le_eq_takeWhile coprimePrimeList_sorted 2500000] at h
  exact ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩

theorem completeRung3000000_prime_summary :
    primeTailTotals 1000000000000 3000000 (coprimeWheelPrimes 3000000) 1 1 = (1820331513803,216815640663352853) ∧
      (coprimeBasePrimes 3000000).length = 216816 := by
  have h := completePrimeSummary_certificate ⟨14,by decide⟩
  change primeSummary 1000000000000 3000000 coprimePrimeList = ((1820331513803,216815640663352853),216816) at h
  rw [primeSummary_eq,sorted_filter_le_eq_takeWhile coprimePrimeList_sorted 3000000] at h
  exact ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩

end BrunTitchmarsh
