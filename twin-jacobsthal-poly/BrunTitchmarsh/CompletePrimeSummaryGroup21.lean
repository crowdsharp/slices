import BrunTitchmarsh.CompletePrimeSummaryData
import BrunTitchmarsh.CoprimePrimeGroup21

set_option Elab.async false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
namespace BrunTitchmarsh

attribute [local irreducible] primeSummary

def completePrimeBlockValues210 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((330331457,696000660663958),696), ((330331457,696000660663958),696)]

theorem completePrimeBlock210_range : ∀ p ∈ coprimePrimeBlock210, 2102000 < p ∧ p ≤ 2112000 := by decide +kernel

theorem completePrimeBlock210_full_summary :
    primeSummary 1000000000000 2112000 coprimePrimeBlock210 = ((330331457,696000660663958),696) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock210_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 2102000 then 0 else
      if 2112000 ≤ completePrimeRungs[k.val]! then ((330331457,696000660663958),696) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock210) = completePrimeBlockValues210[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock210_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock210 = completePrimeBlockValues210[k.val]! := by
  rw [primeSummary_clip completePrimeBlock210_range,completePrimeBlock210_full_summary]
  exact completePrimeBlock210_clipped_summaries k

def completePrimeBlockValues211 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((320264818,678000640530641),678), ((320264818,678000640530641),678)]

theorem completePrimeBlock211_range : ∀ p ∈ coprimePrimeBlock211, 2112000 < p ∧ p ≤ 2122000 := by decide +kernel

theorem completePrimeBlock211_full_summary :
    primeSummary 1000000000000 2122000 coprimePrimeBlock211 = ((320264818,678000640530641),678) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock211_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 2112000 then 0 else
      if 2122000 ≤ completePrimeRungs[k.val]! then ((320264818,678000640530641),678) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock211) = completePrimeBlockValues211[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock211_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock211 = completePrimeBlockValues211[k.val]! := by
  rw [primeSummary_clip completePrimeBlock211_range,completePrimeBlock211_full_summary]
  exact completePrimeBlock211_clipped_summaries k

def completePrimeBlockValues212 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((324399740,690000648800520),690), ((324399740,690000648800520),690)]

theorem completePrimeBlock212_range : ∀ p ∈ coprimePrimeBlock212, 2122000 < p ∧ p ≤ 2132000 := by decide +kernel

theorem completePrimeBlock212_full_summary :
    primeSummary 1000000000000 2132000 coprimePrimeBlock212 = ((324399740,690000648800520),690) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock212_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 2122000 then 0 else
      if 2132000 ≤ completePrimeRungs[k.val]! then ((324399740,690000648800520),690) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock212) = completePrimeBlockValues212[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock212_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock212 = completePrimeBlockValues212[k.val]! := by
  rw [primeSummary_clip completePrimeBlock212_range,completePrimeBlock212_full_summary]
  exact completePrimeBlock212_clipped_summaries k

def completePrimeBlockValues213 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((321475727,687000642952492),687), ((321475727,687000642952492),687)]

theorem completePrimeBlock213_range : ∀ p ∈ coprimePrimeBlock213, 2132000 < p ∧ p ≤ 2142000 := by decide +kernel

theorem completePrimeBlock213_full_summary :
    primeSummary 1000000000000 2142000 coprimePrimeBlock213 = ((321475727,687000642952492),687) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock213_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 2132000 then 0 else
      if 2142000 ≤ completePrimeRungs[k.val]! then ((321475727,687000642952492),687) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock213) = completePrimeBlockValues213[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock213_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock213 = completePrimeBlockValues213[k.val]! := by
  rw [primeSummary_clip completePrimeBlock213_range,completePrimeBlock213_full_summary]
  exact completePrimeBlock213_clipped_summaries k

def completePrimeBlockValues214 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((318599339,684000637199703),684), ((318599339,684000637199703),684)]

theorem completePrimeBlock214_range : ∀ p ∈ coprimePrimeBlock214, 2142000 < p ∧ p ≤ 2152000 := by decide +kernel

theorem completePrimeBlock214_full_summary :
    primeSummary 1000000000000 2152000 coprimePrimeBlock214 = ((318599339,684000637199703),684) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock214_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 2142000 then 0 else
      if 2152000 ≤ completePrimeRungs[k.val]! then ((318599339,684000637199703),684) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock214) = completePrimeBlockValues214[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock214_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock214 = completePrimeBlockValues214[k.val]! := by
  rw [primeSummary_clip completePrimeBlock214_range,completePrimeBlock214_full_summary]
  exact completePrimeBlock214_clipped_summaries k

def completePrimeBlockValues215 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((329167829,710000658336723),710), ((329167829,710000658336723),710)]

theorem completePrimeBlock215_range : ∀ p ∈ coprimePrimeBlock215, 2152000 < p ∧ p ≤ 2162000 := by decide +kernel

theorem completePrimeBlock215_full_summary :
    primeSummary 1000000000000 2162000 coprimePrimeBlock215 = ((329167829,710000658336723),710) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock215_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 2152000 then 0 else
      if 2162000 ≤ completePrimeRungs[k.val]! then ((329167829,710000658336723),710) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock215) = completePrimeBlockValues215[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock215_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock215 = completePrimeBlockValues215[k.val]! := by
  rw [primeSummary_clip completePrimeBlock215_range,completePrimeBlock215_full_summary]
  exact completePrimeBlock215_clipped_summaries k

def completePrimeBlockValues216 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((309645517,671000619292029),671), ((309645517,671000619292029),671)]

theorem completePrimeBlock216_range : ∀ p ∈ coprimePrimeBlock216, 2162000 < p ∧ p ≤ 2172000 := by decide +kernel

theorem completePrimeBlock216_full_summary :
    primeSummary 1000000000000 2172000 coprimePrimeBlock216 = ((309645517,671000619292029),671) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock216_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 2162000 then 0 else
      if 2172000 ≤ completePrimeRungs[k.val]! then ((309645517,671000619292029),671) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock216) = completePrimeBlockValues216[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock216_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock216 = completePrimeBlockValues216[k.val]! := by
  rw [primeSummary_clip completePrimeBlock216_range,completePrimeBlock216_full_summary]
  exact completePrimeBlock216_clipped_summaries k

def completePrimeBlockValues217 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((315586000,687000631173048),687), ((315586000,687000631173048),687)]

theorem completePrimeBlock217_range : ∀ p ∈ coprimePrimeBlock217, 2172000 < p ∧ p ≤ 2182000 := by decide +kernel

theorem completePrimeBlock217_full_summary :
    primeSummary 1000000000000 2182000 coprimePrimeBlock217 = ((315586000,687000631173048),687) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock217_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 2172000 then 0 else
      if 2182000 ≤ completePrimeRungs[k.val]! then ((315586000,687000631173048),687) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock217) = completePrimeBlockValues217[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock217_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock217 = completePrimeBlockValues217[k.val]! := by
  rw [primeSummary_clip completePrimeBlock217_range,completePrimeBlock217_full_summary]
  exact completePrimeBlock217_clipped_summaries k

def completePrimeBlockValues218 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((311385902,681000622772813),681), ((311385902,681000622772813),681)]

theorem completePrimeBlock218_range : ∀ p ∈ coprimePrimeBlock218, 2182000 < p ∧ p ≤ 2192000 := by decide +kernel

theorem completePrimeBlock218_full_summary :
    primeSummary 1000000000000 2192000 coprimePrimeBlock218 = ((311385902,681000622772813),681) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock218_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 2182000 then 0 else
      if 2192000 ≤ completePrimeRungs[k.val]! then ((311385902,681000622772813),681) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock218) = completePrimeBlockValues218[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock218_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock218 = completePrimeBlockValues218[k.val]! := by
  rw [primeSummary_clip completePrimeBlock218_range,completePrimeBlock218_full_summary]
  exact completePrimeBlock218_clipped_summaries k

def completePrimeBlockValues219 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((304065180,668000608131364),668), ((304065180,668000608131364),668)]

theorem completePrimeBlock219_range : ∀ p ∈ coprimePrimeBlock219, 2192000 < p ∧ p ≤ 2202000 := by decide +kernel

theorem completePrimeBlock219_full_summary :
    primeSummary 1000000000000 2202000 coprimePrimeBlock219 = ((304065180,668000608131364),668) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock219_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 2192000 then 0 else
      if 2202000 ≤ completePrimeRungs[k.val]! then ((304065180,668000608131364),668) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock219) = completePrimeBlockValues219[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock219_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock219 = completePrimeBlockValues219[k.val]! := by
  rw [primeSummary_clip completePrimeBlock219_range,completePrimeBlock219_full_summary]
  exact completePrimeBlock219_clipped_summaries k

def completePrimeGroupBlockValues21 : Array (Array ((ℕ × ℕ) × ℕ)) := #[completePrimeBlockValues210, completePrimeBlockValues211, completePrimeBlockValues212, completePrimeBlockValues213, completePrimeBlockValues214, completePrimeBlockValues215, completePrimeBlockValues216, completePrimeBlockValues217, completePrimeBlockValues218, completePrimeBlockValues219]
def completePrimeGroupValues21 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((3184921509,6852006369853291),6852), ((3184921509,6852006369853291),6852)]

theorem completePrimeGroup21_summary_arithmetic : ∀ k : Fin 15,
    ((List.range 10).map (fun i => completePrimeGroupBlockValues21[i]![k.val]!)).sum =
      completePrimeGroupValues21[k.val]! := by decide +kernel

theorem completePrimeGroup21_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeGroupList21 = completePrimeGroupValues21[k.val]! := by
  have h : ∀ i : Fin 10,
      primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeGroupBlocks21[i.val]! =
        completePrimeGroupBlockValues21[i.val]![k.val]! := by
    exact (Fin.cases (completePrimeBlock210_summaries k) (Fin.cases (completePrimeBlock211_summaries k) (Fin.cases (completePrimeBlock212_summaries k) (Fin.cases (completePrimeBlock213_summaries k) (Fin.cases (completePrimeBlock214_summaries k) (Fin.cases (completePrimeBlock215_summaries k) (Fin.cases (completePrimeBlock216_summaries k) (Fin.cases (completePrimeBlock217_summaries k) (Fin.cases (completePrimeBlock218_summaries k) (Fin.cases (completePrimeBlock219_summaries k) (fun i => Fin.elim0 i)))))))))))
  unfold coprimePrimeGroupList21
  rw [primeSummary_flatMap]
  trans ((List.range 10).map (fun i => completePrimeGroupBlockValues21[i]![k.val]!)).sum
  · congr 1
    apply List.map_congr_left
    intro i hi
    exact h ⟨i,List.mem_range.mp hi⟩
  · exact completePrimeGroup21_summary_arithmetic k

end BrunTitchmarsh
