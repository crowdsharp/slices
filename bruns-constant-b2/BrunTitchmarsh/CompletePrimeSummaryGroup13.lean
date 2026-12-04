import BrunTitchmarsh.CompletePrimeSummaryData
import BrunTitchmarsh.CoprimePrimeGroup13

set_option Elab.async false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
namespace BrunTitchmarsh

attribute [local irreducible] primeSummary

def completePrimeBlockValues130 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((544749341,712001089499747),712), ((544749341,712001089499747),712), ((544749341,712001089499747),712), ((544749341,712001089499747),712)]

theorem completePrimeBlock130_range : ∀ p ∈ coprimePrimeBlock130, 1302000 < p ∧ p ≤ 1312000 := by decide +kernel

theorem completePrimeBlock130_full_summary :
    primeSummary 1000000000000 1312000 coprimePrimeBlock130 = ((544749341,712001089499747),712) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock130_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 1302000 then 0 else
      if 1312000 ≤ completePrimeRungs[k.val]! then ((544749341,712001089499747),712) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock130) = completePrimeBlockValues130[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock130_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock130 = completePrimeBlockValues130[k.val]! := by
  rw [primeSummary_clip completePrimeBlock130_range,completePrimeBlock130_full_summary]
  exact completePrimeBlock130_clipped_summaries k

def completePrimeBlockValues131 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((531484072,700001062969201),700), ((531484072,700001062969201),700), ((531484072,700001062969201),700), ((531484072,700001062969201),700)]

theorem completePrimeBlock131_range : ∀ p ∈ coprimePrimeBlock131, 1312000 < p ∧ p ≤ 1322000 := by decide +kernel

theorem completePrimeBlock131_full_summary :
    primeSummary 1000000000000 1322000 coprimePrimeBlock131 = ((531484072,700001062969201),700) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock131_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 1312000 then 0 else
      if 1322000 ≤ completePrimeRungs[k.val]! then ((531484072,700001062969201),700) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock131) = completePrimeBlockValues131[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock131_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock131 = completePrimeBlockValues131[k.val]! := by
  rw [primeSummary_clip completePrimeBlock131_range,completePrimeBlock131_full_summary]
  exact completePrimeBlock131_clipped_summaries k

def completePrimeBlockValues132 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((534326138,709001068653335),709), ((534326138,709001068653335),709), ((534326138,709001068653335),709), ((534326138,709001068653335),709)]

theorem completePrimeBlock132_range : ∀ p ∈ coprimePrimeBlock132, 1322000 < p ∧ p ≤ 1332000 := by decide +kernel

theorem completePrimeBlock132_full_summary :
    primeSummary 1000000000000 1332000 coprimePrimeBlock132 = ((534326138,709001068653335),709) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock132_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 1322000 then 0 else
      if 1332000 ≤ completePrimeRungs[k.val]! then ((534326138,709001068653335),709) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock132) = completePrimeBlockValues132[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock132_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock132 = completePrimeBlockValues132[k.val]! := by
  rw [primeSummary_clip completePrimeBlock132_range,completePrimeBlock132_full_summary]
  exact completePrimeBlock132_clipped_summaries k

def completePrimeBlockValues133 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((530277404,709001060555857),709), ((530277404,709001060555857),709), ((530277404,709001060555857),709), ((530277404,709001060555857),709)]

theorem completePrimeBlock133_range : ∀ p ∈ coprimePrimeBlock133, 1332000 < p ∧ p ≤ 1342000 := by decide +kernel

theorem completePrimeBlock133_full_summary :
    primeSummary 1000000000000 1342000 coprimePrimeBlock133 = ((530277404,709001060555857),709) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock133_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 1332000 then 0 else
      if 1342000 ≤ completePrimeRungs[k.val]! then ((530277404,709001060555857),709) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock133) = completePrimeBlockValues133[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock133_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock133 = completePrimeBlockValues133[k.val]! := by
  rw [primeSummary_clip completePrimeBlock133_range,completePrimeBlock133_full_summary]
  exact completePrimeBlock133_clipped_summaries k

def completePrimeBlockValues134 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((519685653,700001039372359),700), ((519685653,700001039372359),700), ((519685653,700001039372359),700), ((519685653,700001039372359),700)]

theorem completePrimeBlock134_range : ∀ p ∈ coprimePrimeBlock134, 1342000 < p ∧ p ≤ 1352000 := by decide +kernel

theorem completePrimeBlock134_full_summary :
    primeSummary 1000000000000 1352000 coprimePrimeBlock134 = ((519685653,700001039372359),700) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock134_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 1342000 then 0 else
      if 1352000 ≤ completePrimeRungs[k.val]! then ((519685653,700001039372359),700) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock134) = completePrimeBlockValues134[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock134_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock134 = completePrimeBlockValues134[k.val]! := by
  rw [primeSummary_clip completePrimeBlock134_range,completePrimeBlock134_full_summary]
  exact completePrimeBlock134_clipped_summaries k

def completePrimeBlockValues135 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((520259440,706001040519927),706), ((520259440,706001040519927),706), ((520259440,706001040519927),706), ((520259440,706001040519927),706)]

theorem completePrimeBlock135_range : ∀ p ∈ coprimePrimeBlock135, 1352000 < p ∧ p ≤ 1362000 := by decide +kernel

theorem completePrimeBlock135_full_summary :
    primeSummary 1000000000000 1362000 coprimePrimeBlock135 = ((520259440,706001040519927),706) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock135_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 1352000 then 0 else
      if 1362000 ≤ completePrimeRungs[k.val]! then ((520259440,706001040519927),706) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock135) = completePrimeBlockValues135[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock135_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock135 = completePrimeBlockValues135[k.val]! := by
  rw [primeSummary_clip completePrimeBlock135_range,completePrimeBlock135_full_summary]
  exact completePrimeBlock135_clipped_summaries k

def completePrimeBlockValues136 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((516465241,706001032931547),706), ((516465241,706001032931547),706), ((516465241,706001032931547),706), ((516465241,706001032931547),706)]

theorem completePrimeBlock136_range : ∀ p ∈ coprimePrimeBlock136, 1362000 < p ∧ p ≤ 1372000 := by decide +kernel

theorem completePrimeBlock136_full_summary :
    primeSummary 1000000000000 1372000 coprimePrimeBlock136 = ((516465241,706001032931547),706) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock136_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 1362000 then 0 else
      if 1372000 ≤ completePrimeRungs[k.val]! then ((516465241,706001032931547),706) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock136) = completePrimeBlockValues136[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock136_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock136 = completePrimeBlockValues136[k.val]! := by
  rw [primeSummary_clip completePrimeBlock136_range,completePrimeBlock136_full_summary]
  exact completePrimeBlock136_clipped_summaries k

def completePrimeBlockValues137 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((529376232,729001058753543),729), ((529376232,729001058753543),729), ((529376232,729001058753543),729), ((529376232,729001058753543),729)]

theorem completePrimeBlock137_range : ∀ p ∈ coprimePrimeBlock137, 1372000 < p ∧ p ≤ 1382000 := by decide +kernel

theorem completePrimeBlock137_full_summary :
    primeSummary 1000000000000 1382000 coprimePrimeBlock137 = ((529376232,729001058753543),729) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock137_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 1372000 then 0 else
      if 1382000 ≤ completePrimeRungs[k.val]! then ((529376232,729001058753543),729) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock137) = completePrimeBlockValues137[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock137_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock137 = completePrimeBlockValues137[k.val]! := by
  rw [primeSummary_clip completePrimeBlock137_range,completePrimeBlock137_full_summary]
  exact completePrimeBlock137_clipped_summaries k

def completePrimeBlockValues138 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((497447544,690000994896123),690), ((497447544,690000994896123),690), ((497447544,690000994896123),690), ((497447544,690000994896123),690)]

theorem completePrimeBlock138_range : ∀ p ∈ coprimePrimeBlock138, 1382000 < p ∧ p ≤ 1392000 := by decide +kernel

theorem completePrimeBlock138_full_summary :
    primeSummary 1000000000000 1392000 coprimePrimeBlock138 = ((497447544,690000994896123),690) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock138_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 1382000 then 0 else
      if 1392000 ≤ completePrimeRungs[k.val]! then ((497447544,690000994896123),690) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock138) = completePrimeBlockValues138[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock138_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock138 = completePrimeBlockValues138[k.val]! := by
  rw [primeSummary_clip completePrimeBlock138_range,completePrimeBlock138_full_summary]
  exact completePrimeBlock138_clipped_summaries k

def completePrimeBlockValues139 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((522545311,730001045091718),730), ((522545311,730001045091718),730), ((522545311,730001045091718),730), ((522545311,730001045091718),730)]

theorem completePrimeBlock139_range : ∀ p ∈ coprimePrimeBlock139, 1392000 < p ∧ p ≤ 1402000 := by decide +kernel

theorem completePrimeBlock139_full_summary :
    primeSummary 1000000000000 1402000 coprimePrimeBlock139 = ((522545311,730001045091718),730) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock139_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 1392000 then 0 else
      if 1402000 ≤ completePrimeRungs[k.val]! then ((522545311,730001045091718),730) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock139) = completePrimeBlockValues139[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock139_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock139 = completePrimeBlockValues139[k.val]! := by
  rw [primeSummary_clip completePrimeBlock139_range,completePrimeBlock139_full_summary]
  exact completePrimeBlock139_clipped_summaries k

def completePrimeGroupBlockValues13 : Array (Array ((ℕ × ℕ) × ℕ)) := #[completePrimeBlockValues130, completePrimeBlockValues131, completePrimeBlockValues132, completePrimeBlockValues133, completePrimeBlockValues134, completePrimeBlockValues135, completePrimeBlockValues136, completePrimeBlockValues137, completePrimeBlockValues138, completePrimeBlockValues139]
def completePrimeGroupValues13 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((5246616376,7091010493243357),7091), ((5246616376,7091010493243357),7091), ((5246616376,7091010493243357),7091), ((5246616376,7091010493243357),7091)]

theorem completePrimeGroup13_summary_arithmetic : ∀ k : Fin 15,
    ((List.range 10).map (fun i => completePrimeGroupBlockValues13[i]![k.val]!)).sum =
      completePrimeGroupValues13[k.val]! := by decide +kernel

theorem completePrimeGroup13_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeGroupList13 = completePrimeGroupValues13[k.val]! := by
  have h : ∀ i : Fin 10,
      primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeGroupBlocks13[i.val]! =
        completePrimeGroupBlockValues13[i.val]![k.val]! := by
    exact (Fin.cases (completePrimeBlock130_summaries k) (Fin.cases (completePrimeBlock131_summaries k) (Fin.cases (completePrimeBlock132_summaries k) (Fin.cases (completePrimeBlock133_summaries k) (Fin.cases (completePrimeBlock134_summaries k) (Fin.cases (completePrimeBlock135_summaries k) (Fin.cases (completePrimeBlock136_summaries k) (Fin.cases (completePrimeBlock137_summaries k) (Fin.cases (completePrimeBlock138_summaries k) (Fin.cases (completePrimeBlock139_summaries k) (fun i => Fin.elim0 i)))))))))))
  unfold coprimePrimeGroupList13
  rw [primeSummary_flatMap]
  trans ((List.range 10).map (fun i => completePrimeGroupBlockValues13[i]![k.val]!)).sum
  · congr 1
    apply List.map_congr_left
    intro i hi
    exact h ⟨i,List.mem_range.mp hi⟩
  · exact completePrimeGroup13_summary_arithmetic k

end BrunTitchmarsh
