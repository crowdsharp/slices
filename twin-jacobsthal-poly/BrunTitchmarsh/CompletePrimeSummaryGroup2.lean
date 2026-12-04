import BrunTitchmarsh.CompletePrimeSummaryData
import BrunTitchmarsh.CoprimePrimeGroup2

set_option Elab.async false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
namespace BrunTitchmarsh

attribute [local irreducible] primeSummary

def completePrimeBlockValues20 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((4003615874,829008007232986),829), ((4003615874,829008007232986),829), ((4003615874,829008007232986),829), ((4003615874,829008007232986),829), ((4003615874,829008007232986),829), ((4003615874,829008007232986),829), ((4003615874,829008007232986),829), ((4003615874,829008007232986),829), ((4003615874,829008007232986),829), ((4003615874,829008007232986),829), ((4003615874,829008007232986),829), ((4003615874,829008007232986),829)]

theorem completePrimeBlock20_range : ∀ p ∈ coprimePrimeBlock20, 202000 < p ∧ p ≤ 212000 := by decide +kernel

theorem completePrimeBlock20_full_summary :
    primeSummary 1000000000000 212000 coprimePrimeBlock20 = ((4003615874,829008007232986),829) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock20_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 202000 then 0 else
      if 212000 ≤ completePrimeRungs[k.val]! then ((4003615874,829008007232986),829) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock20) = completePrimeBlockValues20[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock20_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock20 = completePrimeBlockValues20[k.val]! := by
  rw [primeSummary_clip completePrimeBlock20_range,completePrimeBlock20_full_summary]
  exact completePrimeBlock20_clipped_summaries k

def completePrimeBlockValues21 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((3681046235,799007362093669),799), ((3681046235,799007362093669),799), ((3681046235,799007362093669),799), ((3681046235,799007362093669),799), ((3681046235,799007362093669),799), ((3681046235,799007362093669),799), ((3681046235,799007362093669),799), ((3681046235,799007362093669),799), ((3681046235,799007362093669),799), ((3681046235,799007362093669),799), ((3681046235,799007362093669),799), ((3681046235,799007362093669),799)]

theorem completePrimeBlock21_range : ∀ p ∈ coprimePrimeBlock21, 212000 < p ∧ p ≤ 222000 := by decide +kernel

theorem completePrimeBlock21_full_summary :
    primeSummary 1000000000000 222000 coprimePrimeBlock21 = ((3681046235,799007362093669),799) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock21_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 212000 then 0 else
      if 222000 ≤ completePrimeRungs[k.val]! then ((3681046235,799007362093669),799) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock21) = completePrimeBlockValues21[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock21_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock21 = completePrimeBlockValues21[k.val]! := by
  rw [primeSummary_clip completePrimeBlock21_range,completePrimeBlock21_full_summary]
  exact completePrimeBlock21_clipped_summaries k

def completePrimeBlockValues22 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((3625785928,823007251573113),823), ((3625785928,823007251573113),823), ((3625785928,823007251573113),823), ((3625785928,823007251573113),823), ((3625785928,823007251573113),823), ((3625785928,823007251573113),823), ((3625785928,823007251573113),823), ((3625785928,823007251573113),823), ((3625785928,823007251573113),823), ((3625785928,823007251573113),823), ((3625785928,823007251573113),823), ((3625785928,823007251573113),823)]

theorem completePrimeBlock22_range : ∀ p ∈ coprimePrimeBlock22, 222000 < p ∧ p ≤ 232000 := by decide +kernel

theorem completePrimeBlock22_full_summary :
    primeSummary 1000000000000 232000 coprimePrimeBlock22 = ((3625785928,823007251573113),823) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock22_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 222000 then 0 else
      if 232000 ≤ completePrimeRungs[k.val]! then ((3625785928,823007251573113),823) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock22) = completePrimeBlockValues22[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock22_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock22 = completePrimeBlockValues22[k.val]! := by
  rw [primeSummary_clip completePrimeBlock22_range,completePrimeBlock22_full_summary]
  exact completePrimeBlock22_clipped_summaries k

def completePrimeBlockValues23 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((3344719127,793006689439435),793), ((3344719127,793006689439435),793), ((3344719127,793006689439435),793), ((3344719127,793006689439435),793), ((3344719127,793006689439435),793), ((3344719127,793006689439435),793), ((3344719127,793006689439435),793), ((3344719127,793006689439435),793), ((3344719127,793006689439435),793), ((3344719127,793006689439435),793), ((3344719127,793006689439435),793), ((3344719127,793006689439435),793)]

theorem completePrimeBlock23_range : ∀ p ∈ coprimePrimeBlock23, 232000 < p ∧ p ≤ 242000 := by decide +kernel

theorem completePrimeBlock23_full_summary :
    primeSummary 1000000000000 242000 coprimePrimeBlock23 = ((3344719127,793006689439435),793) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock23_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 232000 then 0 else
      if 242000 ≤ completePrimeRungs[k.val]! then ((3344719127,793006689439435),793) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock23) = completePrimeBlockValues23[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock23_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock23 = completePrimeBlockValues23[k.val]! := by
  rw [primeSummary_clip completePrimeBlock23_range,completePrimeBlock23_full_summary]
  exact completePrimeBlock23_clipped_summaries k

def completePrimeBlockValues24 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((2650046277,652005300093528),652), ((3283382787,811006566766779),811), ((3283382787,811006566766779),811), ((3283382787,811006566766779),811), ((3283382787,811006566766779),811), ((3283382787,811006566766779),811), ((3283382787,811006566766779),811), ((3283382787,811006566766779),811), ((3283382787,811006566766779),811), ((3283382787,811006566766779),811), ((3283382787,811006566766779),811), ((3283382787,811006566766779),811)]

theorem completePrimeBlock24_range : ∀ p ∈ coprimePrimeBlock24, 242000 < p ∧ p ≤ 252000 := by decide +kernel

theorem completePrimeBlock24_full_summary :
    primeSummary 1000000000000 252000 coprimePrimeBlock24 = ((3283382787,811006566766779),811) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock24_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 242000 then 0 else
      if 252000 ≤ completePrimeRungs[k.val]! then ((3283382787,811006566766779),811) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock24) = completePrimeBlockValues24[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock24_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock24 = completePrimeBlockValues24[k.val]! := by
  rw [primeSummary_clip completePrimeBlock24_range,completePrimeBlock24_full_summary]
  exact completePrimeBlock24_clipped_summaries k

def completePrimeBlockValues25 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((3051392538,784006102786230),784), ((3051392538,784006102786230),784), ((3051392538,784006102786230),784), ((3051392538,784006102786230),784), ((3051392538,784006102786230),784), ((3051392538,784006102786230),784), ((3051392538,784006102786230),784), ((3051392538,784006102786230),784), ((3051392538,784006102786230),784), ((3051392538,784006102786230),784), ((3051392538,784006102786230),784)]

theorem completePrimeBlock25_range : ∀ p ∈ coprimePrimeBlock25, 252000 < p ∧ p ≤ 262000 := by decide +kernel

theorem completePrimeBlock25_full_summary :
    primeSummary 1000000000000 262000 coprimePrimeBlock25 = ((3051392538,784006102786230),784) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock25_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 252000 then 0 else
      if 262000 ≤ completePrimeRungs[k.val]! then ((3051392538,784006102786230),784) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock25) = completePrimeBlockValues25[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock25_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock25 = completePrimeBlockValues25[k.val]! := by
  rw [primeSummary_clip completePrimeBlock25_range,completePrimeBlock25_full_summary]
  exact completePrimeBlock25_clipped_summaries k

def completePrimeBlockValues26 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((3060406449,817006120814123),817), ((3060406449,817006120814123),817), ((3060406449,817006120814123),817), ((3060406449,817006120814123),817), ((3060406449,817006120814123),817), ((3060406449,817006120814123),817), ((3060406449,817006120814123),817), ((3060406449,817006120814123),817), ((3060406449,817006120814123),817), ((3060406449,817006120814123),817), ((3060406449,817006120814123),817)]

theorem completePrimeBlock26_range : ∀ p ∈ coprimePrimeBlock26, 262000 < p ∧ p ≤ 272000 := by decide +kernel

theorem completePrimeBlock26_full_summary :
    primeSummary 1000000000000 272000 coprimePrimeBlock26 = ((3060406449,817006120814123),817) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock26_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 262000 then 0 else
      if 272000 ≤ completePrimeRungs[k.val]! then ((3060406449,817006120814123),817) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock26) = completePrimeBlockValues26[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock26_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock26 = completePrimeBlockValues26[k.val]! := by
  rw [primeSummary_clip completePrimeBlock26_range,completePrimeBlock26_full_summary]
  exact completePrimeBlock26_clipped_summaries k

def completePrimeBlockValues27 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((2887837390,800005775675973),800), ((2887837390,800005775675973),800), ((2887837390,800005775675973),800), ((2887837390,800005775675973),800), ((2887837390,800005775675973),800), ((2887837390,800005775675973),800), ((2887837390,800005775675973),800), ((2887837390,800005775675973),800), ((2887837390,800005775675973),800), ((2887837390,800005775675973),800), ((2887837390,800005775675973),800)]

theorem completePrimeBlock27_range : ∀ p ∈ coprimePrimeBlock27, 272000 < p ∧ p ≤ 282000 := by decide +kernel

theorem completePrimeBlock27_full_summary :
    primeSummary 1000000000000 282000 coprimePrimeBlock27 = ((2887837390,800005775675973),800) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock27_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 272000 then 0 else
      if 282000 ≤ completePrimeRungs[k.val]! then ((2887837390,800005775675973),800) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock27) = completePrimeBlockValues27[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock27_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock27 = completePrimeBlockValues27[k.val]! := by
  rw [primeSummary_clip completePrimeBlock27_range,completePrimeBlock27_full_summary]
  exact completePrimeBlock27_clipped_summaries k

def completePrimeBlockValues28 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((2721254246,781005442509649),781), ((2721254246,781005442509649),781), ((2721254246,781005442509649),781), ((2721254246,781005442509649),781), ((2721254246,781005442509649),781), ((2721254246,781005442509649),781), ((2721254246,781005442509649),781), ((2721254246,781005442509649),781), ((2721254246,781005442509649),781), ((2721254246,781005442509649),781), ((2721254246,781005442509649),781)]

theorem completePrimeBlock28_range : ∀ p ∈ coprimePrimeBlock28, 282000 < p ∧ p ≤ 292000 := by decide +kernel

theorem completePrimeBlock28_full_summary :
    primeSummary 1000000000000 292000 coprimePrimeBlock28 = ((2721254246,781005442509649),781) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock28_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 282000 then 0 else
      if 292000 ≤ completePrimeRungs[k.val]! then ((2721254246,781005442509649),781) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock28) = completePrimeBlockValues28[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock28_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock28 = completePrimeBlockValues28[k.val]! := by
  rw [primeSummary_clip completePrimeBlock28_range,completePrimeBlock28_full_summary]
  exact completePrimeBlock28_clipped_summaries k

def completePrimeBlockValues29 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((2625800590,780005251602369),780), ((2625800590,780005251602369),780), ((2625800590,780005251602369),780), ((2625800590,780005251602369),780), ((2625800590,780005251602369),780), ((2625800590,780005251602369),780), ((2625800590,780005251602369),780), ((2625800590,780005251602369),780), ((2625800590,780005251602369),780), ((2625800590,780005251602369),780), ((2625800590,780005251602369),780)]

theorem completePrimeBlock29_range : ∀ p ∈ coprimePrimeBlock29, 292000 < p ∧ p ≤ 302000 := by decide +kernel

theorem completePrimeBlock29_full_summary :
    primeSummary 1000000000000 302000 coprimePrimeBlock29 = ((2625800590,780005251602369),780) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock29_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 292000 then 0 else
      if 302000 ≤ completePrimeRungs[k.val]! then ((2625800590,780005251602369),780) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock29) = completePrimeBlockValues29[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock29_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock29 = completePrimeBlockValues29[k.val]! := by
  rw [primeSummary_clip completePrimeBlock29_range,completePrimeBlock29_full_summary]
  exact completePrimeBlock29_clipped_summaries k

def completePrimeGroupBlockValues2 : Array (Array ((ℕ × ℕ) × ℕ)) := #[completePrimeBlockValues20, completePrimeBlockValues21, completePrimeBlockValues22, completePrimeBlockValues23, completePrimeBlockValues24, completePrimeBlockValues25, completePrimeBlockValues26, completePrimeBlockValues27, completePrimeBlockValues28, completePrimeBlockValues29]
def completePrimeGroupValues2 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((17305213441,3896034610432731),3896), ((32285241164,8017064570494326),8017), ((32285241164,8017064570494326),8017), ((32285241164,8017064570494326),8017), ((32285241164,8017064570494326),8017), ((32285241164,8017064570494326),8017), ((32285241164,8017064570494326),8017), ((32285241164,8017064570494326),8017), ((32285241164,8017064570494326),8017), ((32285241164,8017064570494326),8017), ((32285241164,8017064570494326),8017), ((32285241164,8017064570494326),8017)]

theorem completePrimeGroup2_summary_arithmetic : ∀ k : Fin 15,
    ((List.range 10).map (fun i => completePrimeGroupBlockValues2[i]![k.val]!)).sum =
      completePrimeGroupValues2[k.val]! := by decide +kernel

theorem completePrimeGroup2_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeGroupList2 = completePrimeGroupValues2[k.val]! := by
  have h : ∀ i : Fin 10,
      primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeGroupBlocks2[i.val]! =
        completePrimeGroupBlockValues2[i.val]![k.val]! := by
    exact (Fin.cases (completePrimeBlock20_summaries k) (Fin.cases (completePrimeBlock21_summaries k) (Fin.cases (completePrimeBlock22_summaries k) (Fin.cases (completePrimeBlock23_summaries k) (Fin.cases (completePrimeBlock24_summaries k) (Fin.cases (completePrimeBlock25_summaries k) (Fin.cases (completePrimeBlock26_summaries k) (Fin.cases (completePrimeBlock27_summaries k) (Fin.cases (completePrimeBlock28_summaries k) (Fin.cases (completePrimeBlock29_summaries k) (fun i => Fin.elim0 i)))))))))))
  unfold coprimePrimeGroupList2
  rw [primeSummary_flatMap]
  trans ((List.range 10).map (fun i => completePrimeGroupBlockValues2[i]![k.val]!)).sum
  · congr 1
    apply List.map_congr_left
    intro i hi
    exact h ⟨i,List.mem_range.mp hi⟩
  · exact completePrimeGroup2_summary_arithmetic k

end BrunTitchmarsh
