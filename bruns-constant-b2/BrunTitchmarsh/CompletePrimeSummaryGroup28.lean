import BrunTitchmarsh.CompletePrimeSummaryData
import BrunTitchmarsh.CoprimePrimeGroup28

set_option Elab.async false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
namespace BrunTitchmarsh

attribute [local irreducible] primeSummary

def completePrimeBlockValues280 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((250799968,704000501600985),704)]

theorem completePrimeBlock280_range : ∀ p ∈ coprimePrimeBlock280, 2802000 < p ∧ p ≤ 2812000 := by decide +kernel

theorem completePrimeBlock280_full_summary :
    primeSummary 1000000000000 2812000 coprimePrimeBlock280 = ((250799968,704000501600985),704) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock280_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 2802000 then 0 else
      if 2812000 ≤ completePrimeRungs[k.val]! then ((250799968,704000501600985),704) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock280) = completePrimeBlockValues280[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock280_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock280 = completePrimeBlockValues280[k.val]! := by
  rw [primeSummary_clip completePrimeBlock280_range,completePrimeBlock280_full_summary]
  exact completePrimeBlock280_clipped_summaries k

def completePrimeBlockValues281 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((246359604,694000492720250),694)]

theorem completePrimeBlock281_range : ∀ p ∈ coprimePrimeBlock281, 2812000 < p ∧ p ≤ 2822000 := by decide +kernel

theorem completePrimeBlock281_full_summary :
    primeSummary 1000000000000 2822000 coprimePrimeBlock281 = ((246359604,694000492720250),694) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock281_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 2812000 then 0 else
      if 2822000 ≤ completePrimeRungs[k.val]! then ((246359604,694000492720250),694) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock281) = completePrimeBlockValues281[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock281_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock281 = completePrimeBlockValues281[k.val]! := by
  rw [primeSummary_clip completePrimeBlock281_range,completePrimeBlock281_full_summary]
  exact completePrimeBlock281_clipped_summaries k

def completePrimeBlockValues282 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((233815341,661000467631674),661)]

theorem completePrimeBlock282_range : ∀ p ∈ coprimePrimeBlock282, 2822000 < p ∧ p ≤ 2832000 := by decide +kernel

theorem completePrimeBlock282_full_summary :
    primeSummary 1000000000000 2832000 coprimePrimeBlock282 = ((233815341,661000467631674),661) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock282_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 2822000 then 0 else
      if 2832000 ≤ completePrimeRungs[k.val]! then ((233815341,661000467631674),661) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock282) = completePrimeBlockValues282[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock282_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock282 = completePrimeBlockValues282[k.val]! := by
  rw [primeSummary_clip completePrimeBlock282_range,completePrimeBlock282_full_summary]
  exact completePrimeBlock282_clipped_summaries k

def completePrimeBlockValues283 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((245340766,696000490682557),696)]

theorem completePrimeBlock283_range : ∀ p ∈ coprimePrimeBlock283, 2832000 < p ∧ p ≤ 2842000 := by decide +kernel

theorem completePrimeBlock283_full_summary :
    primeSummary 1000000000000 2842000 coprimePrimeBlock283 = ((245340766,696000490682557),696) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock283_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 2832000 then 0 else
      if 2842000 ≤ completePrimeRungs[k.val]! then ((245340766,696000490682557),696) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock283) = completePrimeBlockValues283[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock283_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock283 = completePrimeBlockValues283[k.val]! := by
  rw [primeSummary_clip completePrimeBlock283_range,completePrimeBlock283_full_summary]
  exact completePrimeBlock283_clipped_summaries k

def completePrimeBlockValues284 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((237791283,677000475583595),677)]

theorem completePrimeBlock284_range : ∀ p ∈ coprimePrimeBlock284, 2842000 < p ∧ p ≤ 2852000 := by decide +kernel

theorem completePrimeBlock284_full_summary :
    primeSummary 1000000000000 2852000 coprimePrimeBlock284 = ((237791283,677000475583595),677) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock284_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 2842000 then 0 else
      if 2852000 ≤ completePrimeRungs[k.val]! then ((237791283,677000475583595),677) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock284) = completePrimeBlockValues284[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock284_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock284 = completePrimeBlockValues284[k.val]! := by
  rw [primeSummary_clip completePrimeBlock284_range,completePrimeBlock284_full_summary]
  exact completePrimeBlock284_clipped_summaries k

def completePrimeBlockValues285 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((229959186,657000459919346),657)]

theorem completePrimeBlock285_range : ∀ p ∈ coprimePrimeBlock285, 2852000 < p ∧ p ≤ 2862000 := by decide +kernel

theorem completePrimeBlock285_full_summary :
    primeSummary 1000000000000 2862000 coprimePrimeBlock285 = ((229959186,657000459919346),657) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock285_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 2852000 then 0 else
      if 2862000 ≤ completePrimeRungs[k.val]! then ((229959186,657000459919346),657) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock285) = completePrimeBlockValues285[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock285_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock285 = completePrimeBlockValues285[k.val]! := by
  rw [primeSummary_clip completePrimeBlock285_range,completePrimeBlock285_full_summary]
  exact completePrimeBlock285_clipped_summaries k

def completePrimeBlockValues286 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((231258856,663000462518695),663)]

theorem completePrimeBlock286_range : ∀ p ∈ coprimePrimeBlock286, 2862000 < p ∧ p ≤ 2872000 := by decide +kernel

theorem completePrimeBlock286_full_summary :
    primeSummary 1000000000000 2872000 coprimePrimeBlock286 = ((231258856,663000462518695),663) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock286_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 2862000 then 0 else
      if 2872000 ≤ completePrimeRungs[k.val]! then ((231258856,663000462518695),663) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock286) = completePrimeBlockValues286[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock286_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock286 = completePrimeBlockValues286[k.val]! := by
  rw [primeSummary_clip completePrimeBlock286_range,completePrimeBlock286_full_summary]
  exact completePrimeBlock286_clipped_summaries k

def completePrimeBlockValues287 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((229409578,660000458820158),660)]

theorem completePrimeBlock287_range : ∀ p ∈ coprimePrimeBlock287, 2872000 < p ∧ p ≤ 2882000 := by decide +kernel

theorem completePrimeBlock287_full_summary :
    primeSummary 1000000000000 2882000 coprimePrimeBlock287 = ((229409578,660000458820158),660) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock287_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 2872000 then 0 else
      if 2882000 ≤ completePrimeRungs[k.val]! then ((229409578,660000458820158),660) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock287) = completePrimeBlockValues287[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock287_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock287 = completePrimeBlockValues287[k.val]! := by
  rw [primeSummary_clip completePrimeBlock287_range,completePrimeBlock287_full_summary]
  exact completePrimeBlock287_clipped_summaries k

def completePrimeBlockValues288 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((233464941,674000466930896),674)]

theorem completePrimeBlock288_range : ∀ p ∈ coprimePrimeBlock288, 2882000 < p ∧ p ≤ 2892000 := by decide +kernel

theorem completePrimeBlock288_full_summary :
    primeSummary 1000000000000 2892000 coprimePrimeBlock288 = ((233464941,674000466930896),674) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock288_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 2882000 then 0 else
      if 2892000 ≤ completePrimeRungs[k.val]! then ((233464941,674000466930896),674) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock288) = completePrimeBlockValues288[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock288_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock288 = completePrimeBlockValues288[k.val]! := by
  rw [primeSummary_clip completePrimeBlock288_range,completePrimeBlock288_full_summary]
  exact completePrimeBlock288_clipped_summaries k

def completePrimeBlockValues289 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((229889646,666000459780258),666)]

theorem completePrimeBlock289_range : ∀ p ∈ coprimePrimeBlock289, 2892000 < p ∧ p ≤ 2902000 := by decide +kernel

theorem completePrimeBlock289_full_summary :
    primeSummary 1000000000000 2902000 coprimePrimeBlock289 = ((229889646,666000459780258),666) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock289_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 2892000 then 0 else
      if 2902000 ≤ completePrimeRungs[k.val]! then ((229889646,666000459780258),666) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock289) = completePrimeBlockValues289[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock289_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock289 = completePrimeBlockValues289[k.val]! := by
  rw [primeSummary_clip completePrimeBlock289_range,completePrimeBlock289_full_summary]
  exact completePrimeBlock289_clipped_summaries k

def completePrimeGroupBlockValues28 : Array (Array ((ℕ × ℕ) × ℕ)) := #[completePrimeBlockValues280, completePrimeBlockValues281, completePrimeBlockValues282, completePrimeBlockValues283, completePrimeBlockValues284, completePrimeBlockValues285, completePrimeBlockValues286, completePrimeBlockValues287, completePrimeBlockValues288, completePrimeBlockValues289]
def completePrimeGroupValues28 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((2368089169,6752004736188414),6752)]

theorem completePrimeGroup28_summary_arithmetic : ∀ k : Fin 15,
    ((List.range 10).map (fun i => completePrimeGroupBlockValues28[i]![k.val]!)).sum =
      completePrimeGroupValues28[k.val]! := by decide +kernel

theorem completePrimeGroup28_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeGroupList28 = completePrimeGroupValues28[k.val]! := by
  have h : ∀ i : Fin 10,
      primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeGroupBlocks28[i.val]! =
        completePrimeGroupBlockValues28[i.val]![k.val]! := by
    exact (Fin.cases (completePrimeBlock280_summaries k) (Fin.cases (completePrimeBlock281_summaries k) (Fin.cases (completePrimeBlock282_summaries k) (Fin.cases (completePrimeBlock283_summaries k) (Fin.cases (completePrimeBlock284_summaries k) (Fin.cases (completePrimeBlock285_summaries k) (Fin.cases (completePrimeBlock286_summaries k) (Fin.cases (completePrimeBlock287_summaries k) (Fin.cases (completePrimeBlock288_summaries k) (Fin.cases (completePrimeBlock289_summaries k) (fun i => Fin.elim0 i)))))))))))
  unfold coprimePrimeGroupList28
  rw [primeSummary_flatMap]
  trans ((List.range 10).map (fun i => completePrimeGroupBlockValues28[i]![k.val]!)).sum
  · congr 1
    apply List.map_congr_left
    intro i hi
    exact h ⟨i,List.mem_range.mp hi⟩
  · exact completePrimeGroup28_summary_arithmetic k

end BrunTitchmarsh
