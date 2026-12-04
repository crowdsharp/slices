import BrunTitchmarsh.CompletePrimeSummaryData
import BrunTitchmarsh.CoprimePrimeGroup12

set_option Elab.async false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
namespace BrunTitchmarsh

attribute [local irreducible] primeSummary

def completePrimeBlockValues120 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((575785639,695001151572329),695), ((575785639,695001151572329),695), ((575785639,695001151572329),695), ((575785639,695001151572329),695), ((575785639,695001151572329),695)]

theorem completePrimeBlock120_range : ∀ p ∈ coprimePrimeBlock120, 1202000 < p ∧ p ≤ 1212000 := by decide +kernel

theorem completePrimeBlock120_full_summary :
    primeSummary 1000000000000 1212000 coprimePrimeBlock120 = ((575785639,695001151572329),695) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock120_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 1202000 then 0 else
      if 1212000 ≤ completePrimeRungs[k.val]! then ((575785639,695001151572329),695) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock120) = completePrimeBlockValues120[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock120_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock120 = completePrimeBlockValues120[k.val]! := by
  rw [primeSummary_clip completePrimeBlock120_range,completePrimeBlock120_full_summary]
  exact completePrimeBlock120_clipped_summaries k

def completePrimeBlockValues121 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((591667148,720001183335372),720), ((591667148,720001183335372),720), ((591667148,720001183335372),720), ((591667148,720001183335372),720), ((591667148,720001183335372),720)]

theorem completePrimeBlock121_range : ∀ p ∈ coprimePrimeBlock121, 1212000 < p ∧ p ≤ 1222000 := by decide +kernel

theorem completePrimeBlock121_full_summary :
    primeSummary 1000000000000 1222000 coprimePrimeBlock121 = ((591667148,720001183335372),720) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock121_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 1212000 then 0 else
      if 1222000 ≤ completePrimeRungs[k.val]! then ((591667148,720001183335372),720) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock121) = completePrimeBlockValues121[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock121_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock121 = completePrimeBlockValues121[k.val]! := by
  rw [primeSummary_clip completePrimeBlock121_range,completePrimeBlock121_full_summary]
  exact completePrimeBlock121_clipped_summaries k

def completePrimeBlockValues122 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((583509844,716001167020778),716), ((583509844,716001167020778),716), ((583509844,716001167020778),716), ((583509844,716001167020778),716), ((583509844,716001167020778),716)]

theorem completePrimeBlock122_range : ∀ p ∈ coprimePrimeBlock122, 1222000 < p ∧ p ≤ 1232000 := by decide +kernel

theorem completePrimeBlock122_full_summary :
    primeSummary 1000000000000 1232000 coprimePrimeBlock122 = ((583509844,716001167020778),716) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock122_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 1222000 then 0 else
      if 1232000 ≤ completePrimeRungs[k.val]! then ((583509844,716001167020778),716) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock122) = completePrimeBlockValues122[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock122_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock122 = completePrimeBlockValues122[k.val]! := by
  rw [primeSummary_clip completePrimeBlock122_range,completePrimeBlock122_full_summary]
  exact completePrimeBlock122_clipped_summaries k

def completePrimeBlockValues123 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((553690865,685001107382785),685), ((553690865,685001107382785),685), ((553690865,685001107382785),685), ((553690865,685001107382785),685), ((553690865,685001107382785),685)]

theorem completePrimeBlock123_range : ∀ p ∈ coprimePrimeBlock123, 1232000 < p ∧ p ≤ 1242000 := by decide +kernel

theorem completePrimeBlock123_full_summary :
    primeSummary 1000000000000 1242000 coprimePrimeBlock123 = ((553690865,685001107382785),685) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock123_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 1232000 then 0 else
      if 1242000 ≤ completePrimeRungs[k.val]! then ((553690865,685001107382785),685) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock123) = completePrimeBlockValues123[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock123_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock123 = completePrimeBlockValues123[k.val]! := by
  rw [primeSummary_clip completePrimeBlock123_range,completePrimeBlock123_full_summary]
  exact completePrimeBlock123_clipped_summaries k

def completePrimeBlockValues124 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((467869040,583000935738957),583), ((574984286,717001149969653),717), ((574984286,717001149969653),717), ((574984286,717001149969653),717), ((574984286,717001149969653),717)]

theorem completePrimeBlock124_range : ∀ p ∈ coprimePrimeBlock124, 1242000 < p ∧ p ≤ 1252000 := by decide +kernel

theorem completePrimeBlock124_full_summary :
    primeSummary 1000000000000 1252000 coprimePrimeBlock124 = ((574984286,717001149969653),717) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock124_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 1242000 then 0 else
      if 1252000 ≤ completePrimeRungs[k.val]! then ((574984286,717001149969653),717) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock124) = completePrimeBlockValues124[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock124_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock124 = completePrimeBlockValues124[k.val]! := by
  rw [primeSummary_clip completePrimeBlock124_range,completePrimeBlock124_full_summary]
  exact completePrimeBlock124_clipped_summaries k

def completePrimeBlockValues125 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((571199904,718001142400894),718), ((571199904,718001142400894),718), ((571199904,718001142400894),718), ((571199904,718001142400894),718)]

theorem completePrimeBlock125_range : ∀ p ∈ coprimePrimeBlock125, 1252000 < p ∧ p ≤ 1262000 := by decide +kernel

theorem completePrimeBlock125_full_summary :
    primeSummary 1000000000000 1262000 coprimePrimeBlock125 = ((571199904,718001142400894),718) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock125_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 1252000 then 0 else
      if 1262000 ≤ completePrimeRungs[k.val]! then ((571199904,718001142400894),718) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock125) = completePrimeBlockValues125[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock125_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock125 = completePrimeBlockValues125[k.val]! := by
  rw [primeSummary_clip completePrimeBlock125_range,completePrimeBlock125_full_summary]
  exact completePrimeBlock125_clipped_summaries k

def completePrimeBlockValues126 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((576951235,731001153903580),731), ((576951235,731001153903580),731), ((576951235,731001153903580),731), ((576951235,731001153903580),731)]

theorem completePrimeBlock126_range : ∀ p ∈ coprimePrimeBlock126, 1262000 < p ∧ p ≤ 1272000 := by decide +kernel

theorem completePrimeBlock126_full_summary :
    primeSummary 1000000000000 1272000 coprimePrimeBlock126 = ((576951235,731001153903580),731) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock126_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 1262000 then 0 else
      if 1272000 ≤ completePrimeRungs[k.val]! then ((576951235,731001153903580),731) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock126) = completePrimeBlockValues126[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock126_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock126 = completePrimeBlockValues126[k.val]! := by
  rw [primeSummary_clip completePrimeBlock126_range,completePrimeBlock126_full_summary]
  exact completePrimeBlock126_clipped_summaries k

def completePrimeBlockValues127 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((544235636,695001088472308),695), ((544235636,695001088472308),695), ((544235636,695001088472308),695), ((544235636,695001088472308),695)]

theorem completePrimeBlock127_range : ∀ p ∈ coprimePrimeBlock127, 1272000 < p ∧ p ≤ 1282000 := by decide +kernel

theorem completePrimeBlock127_full_summary :
    primeSummary 1000000000000 1282000 coprimePrimeBlock127 = ((544235636,695001088472308),695) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock127_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 1272000 then 0 else
      if 1282000 ≤ completePrimeRungs[k.val]! then ((544235636,695001088472308),695) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock127) = completePrimeBlockValues127[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock127_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock127 = completePrimeBlockValues127[k.val]! := by
  rw [primeSummary_clip completePrimeBlock127_range,completePrimeBlock127_full_summary]
  exact completePrimeBlock127_clipped_summaries k

def completePrimeBlockValues128 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((555593398,715001111187870),715), ((555593398,715001111187870),715), ((555593398,715001111187870),715), ((555593398,715001111187870),715)]

theorem completePrimeBlock128_range : ∀ p ∈ coprimePrimeBlock128, 1282000 < p ∧ p ≤ 1292000 := by decide +kernel

theorem completePrimeBlock128_full_summary :
    primeSummary 1000000000000 1292000 coprimePrimeBlock128 = ((555593398,715001111187870),715) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock128_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 1282000 then 0 else
      if 1292000 ≤ completePrimeRungs[k.val]! then ((555593398,715001111187870),715) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock128) = completePrimeBlockValues128[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock128_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock128 = completePrimeBlockValues128[k.val]! := by
  rw [primeSummary_clip completePrimeBlock128_range,completePrimeBlock128_full_summary]
  exact completePrimeBlock128_clipped_summaries k

def completePrimeBlockValues129 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((542788543,704001085578147),704), ((542788543,704001085578147),704), ((542788543,704001085578147),704), ((542788543,704001085578147),704)]

theorem completePrimeBlock129_range : ∀ p ∈ coprimePrimeBlock129, 1292000 < p ∧ p ≤ 1302000 := by decide +kernel

theorem completePrimeBlock129_full_summary :
    primeSummary 1000000000000 1302000 coprimePrimeBlock129 = ((542788543,704001085578147),704) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock129_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 1292000 then 0 else
      if 1302000 ≤ completePrimeRungs[k.val]! then ((542788543,704001085578147),704) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock129) = completePrimeBlockValues129[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock129_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock129 = completePrimeBlockValues129[k.val]! := by
  rw [primeSummary_clip completePrimeBlock129_range,completePrimeBlock129_full_summary]
  exact completePrimeBlock129_clipped_summaries k

def completePrimeGroupBlockValues12 : Array (Array ((ℕ × ℕ) × ℕ)) := #[completePrimeBlockValues120, completePrimeBlockValues121, completePrimeBlockValues122, completePrimeBlockValues123, completePrimeBlockValues124, completePrimeBlockValues125, completePrimeBlockValues126, completePrimeBlockValues127, completePrimeBlockValues128, completePrimeBlockValues129]
def completePrimeGroupValues12 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((2772522536,3399005545050221),3399), ((5670406498,7096011340823716),7096), ((5670406498,7096011340823716),7096), ((5670406498,7096011340823716),7096), ((5670406498,7096011340823716),7096)]

theorem completePrimeGroup12_summary_arithmetic : ∀ k : Fin 15,
    ((List.range 10).map (fun i => completePrimeGroupBlockValues12[i]![k.val]!)).sum =
      completePrimeGroupValues12[k.val]! := by decide +kernel

theorem completePrimeGroup12_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeGroupList12 = completePrimeGroupValues12[k.val]! := by
  have h : ∀ i : Fin 10,
      primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeGroupBlocks12[i.val]! =
        completePrimeGroupBlockValues12[i.val]![k.val]! := by
    exact (Fin.cases (completePrimeBlock120_summaries k) (Fin.cases (completePrimeBlock121_summaries k) (Fin.cases (completePrimeBlock122_summaries k) (Fin.cases (completePrimeBlock123_summaries k) (Fin.cases (completePrimeBlock124_summaries k) (Fin.cases (completePrimeBlock125_summaries k) (Fin.cases (completePrimeBlock126_summaries k) (Fin.cases (completePrimeBlock127_summaries k) (Fin.cases (completePrimeBlock128_summaries k) (Fin.cases (completePrimeBlock129_summaries k) (fun i => Fin.elim0 i)))))))))))
  unfold coprimePrimeGroupList12
  rw [primeSummary_flatMap]
  trans ((List.range 10).map (fun i => completePrimeGroupBlockValues12[i]![k.val]!)).sum
  · congr 1
    apply List.map_congr_left
    intro i hi
    exact h ⟨i,List.mem_range.mp hi⟩
  · exact completePrimeGroup12_summary_arithmetic k

end BrunTitchmarsh
