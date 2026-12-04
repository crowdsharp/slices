import BrunTitchmarsh.CompletePrimeSummaryData
import BrunTitchmarsh.CoprimePrimeGroup23

set_option Elab.async false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
namespace BrunTitchmarsh

attribute [local irreducible] primeSummary

def completePrimeBlockValues230 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((294740997,680000589483016),680), ((294740997,680000589483016),680)]

theorem completePrimeBlock230_range : ∀ p ∈ coprimePrimeBlock230, 2302000 < p ∧ p ≤ 2312000 := by decide +kernel

theorem completePrimeBlock230_full_summary :
    primeSummary 1000000000000 2312000 coprimePrimeBlock230 = ((294740997,680000589483016),680) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock230_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 2302000 then 0 else
      if 2312000 ≤ completePrimeRungs[k.val]! then ((294740997,680000589483016),680) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock230) = completePrimeBlockValues230[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock230_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock230 = completePrimeBlockValues230[k.val]! := by
  rw [primeSummary_clip completePrimeBlock230_range,completePrimeBlock230_full_summary]
  exact completePrimeBlock230_clipped_summaries k

def completePrimeBlockValues231 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((278804188,646000557609322),646), ((278804188,646000557609322),646)]

theorem completePrimeBlock231_range : ∀ p ∈ coprimePrimeBlock231, 2312000 < p ∧ p ≤ 2322000 := by decide +kernel

theorem completePrimeBlock231_full_summary :
    primeSummary 1000000000000 2322000 coprimePrimeBlock231 = ((278804188,646000557609322),646) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock231_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 2312000 then 0 else
      if 2322000 ≤ completePrimeRungs[k.val]! then ((278804188,646000557609322),646) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock231) = completePrimeBlockValues231[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock231_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock231 = completePrimeBlockValues231[k.val]! := by
  rw [primeSummary_clip completePrimeBlock231_range,completePrimeBlock231_full_summary]
  exact completePrimeBlock231_clipped_summaries k

def completePrimeBlockValues232 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((288365484,671000576731955),671), ((288365484,671000576731955),671)]

theorem completePrimeBlock232_range : ∀ p ∈ coprimePrimeBlock232, 2322000 < p ∧ p ≤ 2332000 := by decide +kernel

theorem completePrimeBlock232_full_summary :
    primeSummary 1000000000000 2332000 coprimePrimeBlock232 = ((288365484,671000576731955),671) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock232_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 2322000 then 0 else
      if 2332000 ≤ completePrimeRungs[k.val]! then ((288365484,671000576731955),671) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock232) = completePrimeBlockValues232[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock232_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock232 = completePrimeBlockValues232[k.val]! := by
  rw [primeSummary_clip completePrimeBlock232_range,completePrimeBlock232_full_summary]
  exact completePrimeBlock232_clipped_summaries k

def completePrimeBlockValues233 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((296112250,692000592225539),692), ((296112250,692000592225539),692)]

theorem completePrimeBlock233_range : ∀ p ∈ coprimePrimeBlock233, 2332000 < p ∧ p ≤ 2342000 := by decide +kernel

theorem completePrimeBlock233_full_summary :
    primeSummary 1000000000000 2342000 coprimePrimeBlock233 = ((296112250,692000592225539),692) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock233_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 2332000 then 0 else
      if 2342000 ≤ completePrimeRungs[k.val]! then ((296112250,692000592225539),692) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock233) = completePrimeBlockValues233[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock233_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock233 = completePrimeBlockValues233[k.val]! := by
  rw [primeSummary_clip completePrimeBlock233_range,completePrimeBlock233_full_summary]
  exact completePrimeBlock233_clipped_summaries k

def completePrimeBlockValues234 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((282062935,662000564126881),662), ((282062935,662000564126881),662)]

theorem completePrimeBlock234_range : ∀ p ∈ coprimePrimeBlock234, 2342000 < p ∧ p ≤ 2352000 := by decide +kernel

theorem completePrimeBlock234_full_summary :
    primeSummary 1000000000000 2352000 coprimePrimeBlock234 = ((282062935,662000564126881),662) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock234_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 2342000 then 0 else
      if 2352000 ≤ completePrimeRungs[k.val]! then ((282062935,662000564126881),662) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock234) = completePrimeBlockValues234[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock234_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock234 = completePrimeBlockValues234[k.val]! := by
  rw [primeSummary_clip completePrimeBlock234_range,completePrimeBlock234_full_summary]
  exact completePrimeBlock234_clipped_summaries k

def completePrimeBlockValues235 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((289352381,682000578705797),682), ((289352381,682000578705797),682)]

theorem completePrimeBlock235_range : ∀ p ∈ coprimePrimeBlock235, 2352000 < p ∧ p ≤ 2362000 := by decide +kernel

theorem completePrimeBlock235_full_summary :
    primeSummary 1000000000000 2362000 coprimePrimeBlock235 = ((289352381,682000578705797),682) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock235_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 2352000 then 0 else
      if 2362000 ≤ completePrimeRungs[k.val]! then ((289352381,682000578705797),682) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock235) = completePrimeBlockValues235[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock235_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock235 = completePrimeBlockValues235[k.val]! := by
  rw [primeSummary_clip completePrimeBlock235_range,completePrimeBlock235_full_summary]
  exact completePrimeBlock235_clipped_summaries k

def completePrimeBlockValues236 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((291522161,690000583045372),690), ((291522161,690000583045372),690)]

theorem completePrimeBlock236_range : ∀ p ∈ coprimePrimeBlock236, 2362000 < p ∧ p ≤ 2372000 := by decide +kernel

theorem completePrimeBlock236_full_summary :
    primeSummary 1000000000000 2372000 coprimePrimeBlock236 = ((291522161,690000583045372),690) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock236_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 2362000 then 0 else
      if 2372000 ≤ completePrimeRungs[k.val]! then ((291522161,690000583045372),690) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock236) = completePrimeBlockValues236[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock236_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock236 = completePrimeBlockValues236[k.val]! := by
  rw [primeSummary_clip completePrimeBlock236_range,completePrimeBlock236_full_summary]
  exact completePrimeBlock236_clipped_summaries k

def completePrimeBlockValues237 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((287326551,683000574654129),683), ((287326551,683000574654129),683)]

theorem completePrimeBlock237_range : ∀ p ∈ coprimePrimeBlock237, 2372000 < p ∧ p ≤ 2382000 := by decide +kernel

theorem completePrimeBlock237_full_summary :
    primeSummary 1000000000000 2382000 coprimePrimeBlock237 = ((287326551,683000574654129),683) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock237_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 2372000 then 0 else
      if 2382000 ≤ completePrimeRungs[k.val]! then ((287326551,683000574654129),683) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock237) = completePrimeBlockValues237[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock237_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock237 = completePrimeBlockValues237[k.val]! := by
  rw [primeSummary_clip completePrimeBlock237_range,completePrimeBlock237_full_summary]
  exact completePrimeBlock237_clipped_summaries k

def completePrimeBlockValues238 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((289059606,690000578120263),690), ((289059606,690000578120263),690)]

theorem completePrimeBlock238_range : ∀ p ∈ coprimePrimeBlock238, 2382000 < p ∧ p ≤ 2392000 := by decide +kernel

theorem completePrimeBlock238_full_summary :
    primeSummary 1000000000000 2392000 coprimePrimeBlock238 = ((289059606,690000578120263),690) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock238_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 2382000 then 0 else
      if 2392000 ≤ completePrimeRungs[k.val]! then ((289059606,690000578120263),690) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock238) = completePrimeBlockValues238[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock238_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock238 = completePrimeBlockValues238[k.val]! := by
  rw [primeSummary_clip completePrimeBlock238_range,completePrimeBlock238_full_summary]
  exact completePrimeBlock238_clipped_summaries k

def completePrimeBlockValues239 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((278681195,668000557363387),668), ((278681195,668000557363387),668)]

theorem completePrimeBlock239_range : ∀ p ∈ coprimePrimeBlock239, 2392000 < p ∧ p ≤ 2402000 := by decide +kernel

theorem completePrimeBlock239_full_summary :
    primeSummary 1000000000000 2402000 coprimePrimeBlock239 = ((278681195,668000557363387),668) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock239_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 2392000 then 0 else
      if 2402000 ≤ completePrimeRungs[k.val]! then ((278681195,668000557363387),668) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock239) = completePrimeBlockValues239[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock239_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock239 = completePrimeBlockValues239[k.val]! := by
  rw [primeSummary_clip completePrimeBlock239_range,completePrimeBlock239_full_summary]
  exact completePrimeBlock239_clipped_summaries k

def completePrimeGroupBlockValues23 : Array (Array ((ℕ × ℕ) × ℕ)) := #[completePrimeBlockValues230, completePrimeBlockValues231, completePrimeBlockValues232, completePrimeBlockValues233, completePrimeBlockValues234, completePrimeBlockValues235, completePrimeBlockValues236, completePrimeBlockValues237, completePrimeBlockValues238, completePrimeBlockValues239]
def completePrimeGroupValues23 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((2876027748,6764005752065661),6764), ((2876027748,6764005752065661),6764)]

theorem completePrimeGroup23_summary_arithmetic : ∀ k : Fin 15,
    ((List.range 10).map (fun i => completePrimeGroupBlockValues23[i]![k.val]!)).sum =
      completePrimeGroupValues23[k.val]! := by decide +kernel

theorem completePrimeGroup23_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeGroupList23 = completePrimeGroupValues23[k.val]! := by
  have h : ∀ i : Fin 10,
      primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeGroupBlocks23[i.val]! =
        completePrimeGroupBlockValues23[i.val]![k.val]! := by
    exact (Fin.cases (completePrimeBlock230_summaries k) (Fin.cases (completePrimeBlock231_summaries k) (Fin.cases (completePrimeBlock232_summaries k) (Fin.cases (completePrimeBlock233_summaries k) (Fin.cases (completePrimeBlock234_summaries k) (Fin.cases (completePrimeBlock235_summaries k) (Fin.cases (completePrimeBlock236_summaries k) (Fin.cases (completePrimeBlock237_summaries k) (Fin.cases (completePrimeBlock238_summaries k) (Fin.cases (completePrimeBlock239_summaries k) (fun i => Fin.elim0 i)))))))))))
  unfold coprimePrimeGroupList23
  rw [primeSummary_flatMap]
  trans ((List.range 10).map (fun i => completePrimeGroupBlockValues23[i]![k.val]!)).sum
  · congr 1
    apply List.map_congr_left
    intro i hi
    exact h ⟨i,List.mem_range.mp hi⟩
  · exact completePrimeGroup23_summary_arithmetic k

end BrunTitchmarsh
