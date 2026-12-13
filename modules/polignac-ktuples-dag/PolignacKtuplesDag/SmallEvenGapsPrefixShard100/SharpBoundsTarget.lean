import PolignacKtuplesDag.Specs
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.IntervalCases

open scoped Classical

namespace PolignacKtuplesDag.SmallEvenGapsPrefixShard100

open PolignacKtuplesDag.Specs

private theorem gap1 : IsConsecutivePrimeGap 101 1 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro m hm
  obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hm
  norm_num at hlo hhi
  interval_cases m
  all_goals norm_num

private theorem gap2 : IsConsecutivePrimeGap 103 2 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro m hm
  obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hm
  norm_num at hlo hhi
  interval_cases m
  all_goals norm_num

private theorem gap3 : IsConsecutivePrimeGap 131 3 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro m hm
  obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hm
  norm_num at hlo hhi
  interval_cases m
  all_goals norm_num

private theorem gap4 : IsConsecutivePrimeGap 359 4 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro m hm
  obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hm
  norm_num at hlo hhi
  interval_cases m
  all_goals norm_num

private theorem gap5 : IsConsecutivePrimeGap 139 5 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro m hm
  obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hm
  norm_num at hlo hhi
  interval_cases m
  all_goals norm_num
theorem small_even_gaps_100_ok : PolignacKtuplesDag.Specs.SmallEvenGapsPrefixShard100Spec := by
  intro k N hk h5 hN
  interval_cases k
  · exact ⟨101, by omega, gap1⟩
  · exact ⟨103, by omega, gap2⟩
  · exact ⟨131, by omega, gap3⟩
  · exact ⟨359, by omega, gap4⟩
  · exact ⟨139, by omega, gap5⟩

end PolignacKtuplesDag.SmallEvenGapsPrefixShard100
