import BrunTitchmarsh.CompletePrimeSummaryData
import BrunTitchmarsh.CoprimePrimeGroup8

set_option Elab.async false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
namespace BrunTitchmarsh

attribute [local irreducible] primeSummary

def completePrimeBlockValues80 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((905802492,731001811606087),731), ((905802492,731001811606087),731), ((905802492,731001811606087),731), ((905802492,731001811606087),731), ((905802492,731001811606087),731), ((905802492,731001811606087),731)]

theorem completePrimeBlock80_range : ∀ p ∈ coprimePrimeBlock80, 802000 < p ∧ p ≤ 812000 := by decide +kernel

theorem completePrimeBlock80_full_summary :
    primeSummary 1000000000000 812000 coprimePrimeBlock80 = ((905802492,731001811606087),731) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock80_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 802000 then 0 else
      if 812000 ≤ completePrimeRungs[k.val]! then ((905802492,731001811606087),731) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock80) = completePrimeBlockValues80[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock80_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock80 = completePrimeBlockValues80[k.val]! := by
  rw [primeSummary_clip completePrimeBlock80_range,completePrimeBlock80_full_summary]
  exact completePrimeBlock80_clipped_summaries k

def completePrimeBlockValues81 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((893498255,730001786997620),730), ((893498255,730001786997620),730), ((893498255,730001786997620),730), ((893498255,730001786997620),730), ((893498255,730001786997620),730), ((893498255,730001786997620),730)]

theorem completePrimeBlock81_range : ∀ p ∈ coprimePrimeBlock81, 812000 < p ∧ p ≤ 822000 := by decide +kernel

theorem completePrimeBlock81_full_summary :
    primeSummary 1000000000000 822000 coprimePrimeBlock81 = ((893498255,730001786997620),730) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock81_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 812000 then 0 else
      if 822000 ≤ completePrimeRungs[k.val]! then ((893498255,730001786997620),730) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock81) = completePrimeBlockValues81[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock81_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock81 = completePrimeBlockValues81[k.val]! := by
  rw [primeSummary_clip completePrimeBlock81_range,completePrimeBlock81_full_summary]
  exact completePrimeBlock81_clipped_summaries k

def completePrimeBlockValues82 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((910602480,753001821206081),753), ((910602480,753001821206081),753), ((910602480,753001821206081),753), ((910602480,753001821206081),753), ((910602480,753001821206081),753), ((910602480,753001821206081),753)]

theorem completePrimeBlock82_range : ∀ p ∈ coprimePrimeBlock82, 822000 < p ∧ p ≤ 832000 := by decide +kernel

theorem completePrimeBlock82_full_summary :
    primeSummary 1000000000000 832000 coprimePrimeBlock82 = ((910602480,753001821206081),753) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock82_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 822000 then 0 else
      if 832000 ≤ completePrimeRungs[k.val]! then ((910602480,753001821206081),753) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock82) = completePrimeBlockValues82[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock82_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock82 = completePrimeBlockValues82[k.val]! := by
  rw [primeSummary_clip completePrimeBlock82_range,completePrimeBlock82_full_summary]
  exact completePrimeBlock82_clipped_summaries k

def completePrimeBlockValues83 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((851902012,713001703805075),713), ((851902012,713001703805075),713), ((851902012,713001703805075),713), ((851902012,713001703805075),713), ((851902012,713001703805075),713), ((851902012,713001703805075),713)]

theorem completePrimeBlock83_range : ∀ p ∈ coprimePrimeBlock83, 832000 < p ∧ p ≤ 842000 := by decide +kernel

theorem completePrimeBlock83_full_summary :
    primeSummary 1000000000000 842000 coprimePrimeBlock83 = ((851902012,713001703805075),713) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock83_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 832000 then 0 else
      if 842000 ≤ completePrimeRungs[k.val]! then ((851902012,713001703805075),713) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock83) = completePrimeBlockValues83[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock83_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock83 = completePrimeBlockValues83[k.val]! := by
  rw [primeSummary_clip completePrimeBlock83_range,completePrimeBlock83_full_summary]
  exact completePrimeBlock83_clipped_summaries k

def completePrimeBlockValues84 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((867834440,735001735669980),735), ((867834440,735001735669980),735), ((867834440,735001735669980),735), ((867834440,735001735669980),735), ((867834440,735001735669980),735), ((867834440,735001735669980),735)]

theorem completePrimeBlock84_range : ∀ p ∈ coprimePrimeBlock84, 842000 < p ∧ p ≤ 852000 := by decide +kernel

theorem completePrimeBlock84_full_summary :
    primeSummary 1000000000000 852000 coprimePrimeBlock84 = ((867834440,735001735669980),735) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock84_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 842000 then 0 else
      if 852000 ≤ completePrimeRungs[k.val]! then ((867834440,735001735669980),735) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock84) = completePrimeBlockValues84[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock84_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock84 = completePrimeBlockValues84[k.val]! := by
  rw [primeSummary_clip completePrimeBlock84_range,completePrimeBlock84_full_summary]
  exact completePrimeBlock84_clipped_summaries k

def completePrimeBlockValues85 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((850599868,729001701200847),729), ((850599868,729001701200847),729), ((850599868,729001701200847),729), ((850599868,729001701200847),729), ((850599868,729001701200847),729), ((850599868,729001701200847),729)]

theorem completePrimeBlock85_range : ∀ p ∈ coprimePrimeBlock85, 852000 < p ∧ p ≤ 862000 := by decide +kernel

theorem completePrimeBlock85_full_summary :
    primeSummary 1000000000000 862000 coprimePrimeBlock85 = ((850599868,729001701200847),729) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock85_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 852000 then 0 else
      if 862000 ≤ completePrimeRungs[k.val]! then ((850599868,729001701200847),729) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock85) = completePrimeBlockValues85[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock85_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock85 = completePrimeBlockValues85[k.val]! := by
  rw [primeSummary_clip completePrimeBlock85_range,completePrimeBlock85_full_summary]
  exact completePrimeBlock85_clipped_summaries k

def completePrimeBlockValues86 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((852456291,739001704913703),739), ((852456291,739001704913703),739), ((852456291,739001704913703),739), ((852456291,739001704913703),739), ((852456291,739001704913703),739), ((852456291,739001704913703),739)]

theorem completePrimeBlock86_range : ∀ p ∈ coprimePrimeBlock86, 862000 < p ∧ p ≤ 872000 := by decide +kernel

theorem completePrimeBlock86_full_summary :
    primeSummary 1000000000000 872000 coprimePrimeBlock86 = ((852456291,739001704913703),739) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock86_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 862000 then 0 else
      if 872000 ≤ completePrimeRungs[k.val]! then ((852456291,739001704913703),739) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock86) = completePrimeBlockValues86[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock86_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock86 = completePrimeBlockValues86[k.val]! := by
  rw [primeSummary_clip completePrimeBlock86_range,completePrimeBlock86_full_summary]
  exact completePrimeBlock86_clipped_summaries k

def completePrimeBlockValues87 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((843794165,740001687589450),740), ((843794165,740001687589450),740), ((843794165,740001687589450),740), ((843794165,740001687589450),740), ((843794165,740001687589450),740), ((843794165,740001687589450),740)]

theorem completePrimeBlock87_range : ∀ p ∈ coprimePrimeBlock87, 872000 < p ∧ p ≤ 882000 := by decide +kernel

theorem completePrimeBlock87_full_summary :
    primeSummary 1000000000000 882000 coprimePrimeBlock87 = ((843794165,740001687589450),740) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock87_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 872000 then 0 else
      if 882000 ≤ completePrimeRungs[k.val]! then ((843794165,740001687589450),740) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock87) = completePrimeBlockValues87[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock87_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock87 = completePrimeBlockValues87[k.val]! := by
  rw [primeSummary_clip completePrimeBlock87_range,completePrimeBlock87_full_summary]
  exact completePrimeBlock87_clipped_summaries k

def completePrimeBlockValues88 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((824111256,731001648223625),731), ((824111256,731001648223625),731), ((824111256,731001648223625),731), ((824111256,731001648223625),731), ((824111256,731001648223625),731), ((824111256,731001648223625),731)]

theorem completePrimeBlock88_range : ∀ p ∈ coprimePrimeBlock88, 882000 < p ∧ p ≤ 892000 := by decide +kernel

theorem completePrimeBlock88_full_summary :
    primeSummary 1000000000000 892000 coprimePrimeBlock88 = ((824111256,731001648223625),731) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock88_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 882000 then 0 else
      if 892000 ≤ completePrimeRungs[k.val]! then ((824111256,731001648223625),731) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock88) = completePrimeBlockValues88[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock88_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock88 = completePrimeBlockValues88[k.val]! := by
  rw [primeSummary_clip completePrimeBlock88_range,completePrimeBlock88_full_summary]
  exact completePrimeBlock88_clipped_summaries k

def completePrimeBlockValues89 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((800480345,718001600961765),718), ((800480345,718001600961765),718), ((800480345,718001600961765),718), ((800480345,718001600961765),718), ((800480345,718001600961765),718), ((800480345,718001600961765),718)]

theorem completePrimeBlock89_range : ∀ p ∈ coprimePrimeBlock89, 892000 < p ∧ p ≤ 902000 := by decide +kernel

theorem completePrimeBlock89_full_summary :
    primeSummary 1000000000000 902000 coprimePrimeBlock89 = ((800480345,718001600961765),718) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock89_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 892000 then 0 else
      if 902000 ≤ completePrimeRungs[k.val]! then ((800480345,718001600961765),718) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock89) = completePrimeBlockValues89[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock89_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock89 = completePrimeBlockValues89[k.val]! := by
  rw [primeSummary_clip completePrimeBlock89_range,completePrimeBlock89_full_summary]
  exact completePrimeBlock89_clipped_summaries k

def completePrimeGroupBlockValues8 : Array (Array ((ℕ × ℕ) × ℕ)) := #[completePrimeBlockValues80, completePrimeBlockValues81, completePrimeBlockValues82, completePrimeBlockValues83, completePrimeBlockValues84, completePrimeBlockValues85, completePrimeBlockValues86, completePrimeBlockValues87, completePrimeBlockValues88, completePrimeBlockValues89]
def completePrimeGroupValues8 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((8601081604,7319017202174233),7319), ((8601081604,7319017202174233),7319), ((8601081604,7319017202174233),7319), ((8601081604,7319017202174233),7319), ((8601081604,7319017202174233),7319), ((8601081604,7319017202174233),7319)]

theorem completePrimeGroup8_summary_arithmetic : ∀ k : Fin 15,
    ((List.range 10).map (fun i => completePrimeGroupBlockValues8[i]![k.val]!)).sum =
      completePrimeGroupValues8[k.val]! := by decide +kernel

theorem completePrimeGroup8_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeGroupList8 = completePrimeGroupValues8[k.val]! := by
  have h : ∀ i : Fin 10,
      primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeGroupBlocks8[i.val]! =
        completePrimeGroupBlockValues8[i.val]![k.val]! := by
    exact (Fin.cases (completePrimeBlock80_summaries k) (Fin.cases (completePrimeBlock81_summaries k) (Fin.cases (completePrimeBlock82_summaries k) (Fin.cases (completePrimeBlock83_summaries k) (Fin.cases (completePrimeBlock84_summaries k) (Fin.cases (completePrimeBlock85_summaries k) (Fin.cases (completePrimeBlock86_summaries k) (Fin.cases (completePrimeBlock87_summaries k) (Fin.cases (completePrimeBlock88_summaries k) (Fin.cases (completePrimeBlock89_summaries k) (fun i => Fin.elim0 i)))))))))))
  unfold coprimePrimeGroupList8
  rw [primeSummary_flatMap]
  trans ((List.range 10).map (fun i => completePrimeGroupBlockValues8[i]![k.val]!)).sum
  · congr 1
    apply List.map_congr_left
    intro i hi
    exact h ⟨i,List.mem_range.mp hi⟩
  · exact completePrimeGroup8_summary_arithmetic k

end BrunTitchmarsh
