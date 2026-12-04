import BrunTitchmarsh.CompletePrimeSummaryData
import BrunTitchmarsh.CoprimePrimeGroup27

set_option Elab.async false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
namespace BrunTitchmarsh

attribute [local irreducible] primeSummary

def completePrimeBlockValues270 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((248985759,674000497972504),674)]

theorem completePrimeBlock270_range : ∀ p ∈ coprimePrimeBlock270, 2702000 < p ∧ p ≤ 2712000 := by decide +kernel

theorem completePrimeBlock270_full_summary :
    primeSummary 1000000000000 2712000 coprimePrimeBlock270 = ((248985759,674000497972504),674) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock270_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 2702000 then 0 else
      if 2712000 ≤ completePrimeRungs[k.val]! then ((248985759,674000497972504),674) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock270) = completePrimeBlockValues270[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock270_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock270 = completePrimeBlockValues270[k.val]! := by
  rw [primeSummary_clip completePrimeBlock270_range,completePrimeBlock270_full_summary]
  exact completePrimeBlock270_clipped_summaries k

def completePrimeBlockValues271 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((252127577,685000504256197),685)]

theorem completePrimeBlock271_range : ∀ p ∈ coprimePrimeBlock271, 2712000 < p ∧ p ≤ 2722000 := by decide +kernel

theorem completePrimeBlock271_full_summary :
    primeSummary 1000000000000 2722000 coprimePrimeBlock271 = ((252127577,685000504256197),685) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock271_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 2712000 then 0 else
      if 2722000 ≤ completePrimeRungs[k.val]! then ((252127577,685000504256197),685) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock271) = completePrimeBlockValues271[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock271_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock271 = completePrimeBlockValues271[k.val]! := by
  rw [primeSummary_clip completePrimeBlock271_range,completePrimeBlock271_full_summary]
  exact completePrimeBlock271_clipped_summaries k

def completePrimeBlockValues272 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((243486408,664000486973803),664)]

theorem completePrimeBlock272_range : ∀ p ∈ coprimePrimeBlock272, 2722000 < p ∧ p ≤ 2732000 := by decide +kernel

theorem completePrimeBlock272_full_summary :
    primeSummary 1000000000000 2732000 coprimePrimeBlock272 = ((243486408,664000486973803),664) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock272_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 2722000 then 0 else
      if 2732000 ≤ completePrimeRungs[k.val]! then ((243486408,664000486973803),664) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock272) = completePrimeBlockValues272[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock272_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock272 = completePrimeBlockValues272[k.val]! := by
  rw [primeSummary_clip completePrimeBlock272_range,completePrimeBlock272_full_summary]
  exact completePrimeBlock272_clipped_summaries k

def completePrimeBlockValues273 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((240764955,659000481530867),659)]

theorem completePrimeBlock273_range : ∀ p ∈ coprimePrimeBlock273, 2732000 < p ∧ p ≤ 2742000 := by decide +kernel

theorem completePrimeBlock273_full_summary :
    primeSummary 1000000000000 2742000 coprimePrimeBlock273 = ((240764955,659000481530867),659) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock273_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 2732000 then 0 else
      if 2742000 ≤ completePrimeRungs[k.val]! then ((240764955,659000481530867),659) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock273) = completePrimeBlockValues273[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock273_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock273 = completePrimeBlockValues273[k.val]! := by
  rw [primeSummary_clip completePrimeBlock273_range,completePrimeBlock273_full_summary]
  exact completePrimeBlock273_clipped_summaries k

def completePrimeBlockValues274 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((243906680,670000487814386),670)]

theorem completePrimeBlock274_range : ∀ p ∈ coprimePrimeBlock274, 2742000 < p ∧ p ≤ 2752000 := by decide +kernel

theorem completePrimeBlock274_full_summary :
    primeSummary 1000000000000 2752000 coprimePrimeBlock274 = ((243906680,670000487814386),670) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock274_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 2742000 then 0 else
      if 2752000 ≤ completePrimeRungs[k.val]! then ((243906680,670000487814386),670) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock274) = completePrimeBlockValues274[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock274_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock274 = completePrimeBlockValues274[k.val]! := by
  rw [primeSummary_clip completePrimeBlock274_range,completePrimeBlock274_full_summary]
  exact completePrimeBlock274_clipped_summaries k

def completePrimeBlockValues275 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((244823457,675000489647918),675)]

theorem completePrimeBlock275_range : ∀ p ∈ coprimePrimeBlock275, 2752000 < p ∧ p ≤ 2762000 := by decide +kernel

theorem completePrimeBlock275_full_summary :
    primeSummary 1000000000000 2762000 coprimePrimeBlock275 = ((244823457,675000489647918),675) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock275_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 2752000 then 0 else
      if 2762000 ≤ completePrimeRungs[k.val]! then ((244823457,675000489647918),675) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock275) = completePrimeBlockValues275[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock275_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock275 = completePrimeBlockValues275[k.val]! := by
  rw [primeSummary_clip completePrimeBlock275_range,completePrimeBlock275_full_summary]
  exact completePrimeBlock275_clipped_summaries k

def completePrimeBlockValues276 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((245032347,678000490065712),678)]

theorem completePrimeBlock276_range : ∀ p ∈ coprimePrimeBlock276, 2762000 < p ∧ p ≤ 2772000 := by decide +kernel

theorem completePrimeBlock276_full_summary :
    primeSummary 1000000000000 2772000 coprimePrimeBlock276 = ((245032347,678000490065712),678) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock276_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 2762000 then 0 else
      if 2772000 ≤ completePrimeRungs[k.val]! then ((245032347,678000490065712),678) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock276) = completePrimeBlockValues276[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock276_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock276 = completePrimeBlockValues276[k.val]! := by
  rw [primeSummary_clip completePrimeBlock276_range,completePrimeBlock276_full_summary]
  exact completePrimeBlock276_clipped_summaries k

def completePrimeBlockValues277 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((238029293,661000476059589),661)]

theorem completePrimeBlock277_range : ∀ p ∈ coprimePrimeBlock277, 2772000 < p ∧ p ≤ 2782000 := by decide +kernel

theorem completePrimeBlock277_full_summary :
    primeSummary 1000000000000 2782000 coprimePrimeBlock277 = ((238029293,661000476059589),661) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock277_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 2772000 then 0 else
      if 2782000 ≤ completePrimeRungs[k.val]! then ((238029293,661000476059589),661) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock277) = completePrimeBlockValues277[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock277_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock277 = completePrimeBlockValues277[k.val]! := by
  rw [primeSummary_clip completePrimeBlock277_range,completePrimeBlock277_full_summary]
  exact completePrimeBlock277_clipped_summaries k

def completePrimeBlockValues278 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((240408075,670000480817162),670)]

theorem completePrimeBlock278_range : ∀ p ∈ coprimePrimeBlock278, 2782000 < p ∧ p ≤ 2792000 := by decide +kernel

theorem completePrimeBlock278_full_summary :
    primeSummary 1000000000000 2792000 coprimePrimeBlock278 = ((240408075,670000480817162),670) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock278_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 2782000 then 0 else
      if 2792000 ≤ completePrimeRungs[k.val]! then ((240408075,670000480817162),670) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock278) = completePrimeBlockValues278[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock278_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock278 = completePrimeBlockValues278[k.val]! := by
  rw [primeSummary_clip completePrimeBlock278_range,completePrimeBlock278_full_summary]
  exact completePrimeBlock278_clipped_summaries k

def completePrimeBlockValues279 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((242041740,677000484084479),677)]

theorem completePrimeBlock279_range : ∀ p ∈ coprimePrimeBlock279, 2792000 < p ∧ p ≤ 2802000 := by decide +kernel

theorem completePrimeBlock279_full_summary :
    primeSummary 1000000000000 2802000 coprimePrimeBlock279 = ((242041740,677000484084479),677) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock279_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 2792000 then 0 else
      if 2802000 ≤ completePrimeRungs[k.val]! then ((242041740,677000484084479),677) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock279) = completePrimeBlockValues279[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock279_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock279 = completePrimeBlockValues279[k.val]! := by
  rw [primeSummary_clip completePrimeBlock279_range,completePrimeBlock279_full_summary]
  exact completePrimeBlock279_clipped_summaries k

def completePrimeGroupBlockValues27 : Array (Array ((ℕ × ℕ) × ℕ)) := #[completePrimeBlockValues270, completePrimeBlockValues271, completePrimeBlockValues272, completePrimeBlockValues273, completePrimeBlockValues274, completePrimeBlockValues275, completePrimeBlockValues276, completePrimeBlockValues277, completePrimeBlockValues278, completePrimeBlockValues279]
def completePrimeGroupValues27 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((2439606291,6713004879222617),6713)]

theorem completePrimeGroup27_summary_arithmetic : ∀ k : Fin 15,
    ((List.range 10).map (fun i => completePrimeGroupBlockValues27[i]![k.val]!)).sum =
      completePrimeGroupValues27[k.val]! := by decide +kernel

theorem completePrimeGroup27_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeGroupList27 = completePrimeGroupValues27[k.val]! := by
  have h : ∀ i : Fin 10,
      primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeGroupBlocks27[i.val]! =
        completePrimeGroupBlockValues27[i.val]![k.val]! := by
    exact (Fin.cases (completePrimeBlock270_summaries k) (Fin.cases (completePrimeBlock271_summaries k) (Fin.cases (completePrimeBlock272_summaries k) (Fin.cases (completePrimeBlock273_summaries k) (Fin.cases (completePrimeBlock274_summaries k) (Fin.cases (completePrimeBlock275_summaries k) (Fin.cases (completePrimeBlock276_summaries k) (Fin.cases (completePrimeBlock277_summaries k) (Fin.cases (completePrimeBlock278_summaries k) (Fin.cases (completePrimeBlock279_summaries k) (fun i => Fin.elim0 i)))))))))))
  unfold coprimePrimeGroupList27
  rw [primeSummary_flatMap]
  trans ((List.range 10).map (fun i => completePrimeGroupBlockValues27[i]![k.val]!)).sum
  · congr 1
    apply List.map_congr_left
    intro i hi
    exact h ⟨i,List.mem_range.mp hi⟩
  · exact completePrimeGroup27_summary_arithmetic k

end BrunTitchmarsh
