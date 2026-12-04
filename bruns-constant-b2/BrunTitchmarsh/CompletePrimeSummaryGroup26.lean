import BrunTitchmarsh.CompletePrimeSummaryData
import BrunTitchmarsh.CoprimePrimeGroup26

set_option Elab.async false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
namespace BrunTitchmarsh

attribute [local irreducible] primeSummary

def completePrimeBlockValues260 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((254694359,664000509389723),664)]

theorem completePrimeBlock260_range : ∀ p ∈ coprimePrimeBlock260, 2602000 < p ∧ p ≤ 2612000 := by decide +kernel

theorem completePrimeBlock260_full_summary :
    primeSummary 1000000000000 2612000 coprimePrimeBlock260 = ((254694359,664000509389723),664) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock260_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 2602000 then 0 else
      if 2612000 ≤ completePrimeRungs[k.val]! then ((254694359,664000509389723),664) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock260) = completePrimeBlockValues260[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock260_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock260 = completePrimeBlockValues260[k.val]! := by
  rw [primeSummary_clip completePrimeBlock260_range,completePrimeBlock260_full_summary]
  exact completePrimeBlock260_clipped_summaries k

def completePrimeBlockValues261 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((257938952,675000515878920),675)]

theorem completePrimeBlock261_range : ∀ p ∈ coprimePrimeBlock261, 2612000 < p ∧ p ≤ 2622000 := by decide +kernel

theorem completePrimeBlock261_full_summary :
    primeSummary 1000000000000 2622000 coprimePrimeBlock261 = ((257938952,675000515878920),675) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock261_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 2612000 then 0 else
      if 2622000 ≤ completePrimeRungs[k.val]! then ((257938952,675000515878920),675) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock261) = completePrimeBlockValues261[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock261_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock261 = completePrimeBlockValues261[k.val]! := by
  rw [primeSummary_clip completePrimeBlock261_range,completePrimeBlock261_full_summary]
  exact completePrimeBlock261_clipped_summaries k

def completePrimeBlockValues262 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((260368283,684000520737604),684)]

theorem completePrimeBlock262_range : ∀ p ∈ coprimePrimeBlock262, 2622000 < p ∧ p ≤ 2632000 := by decide +kernel

theorem completePrimeBlock262_full_summary :
    primeSummary 1000000000000 2632000 coprimePrimeBlock262 = ((260368283,684000520737604),684) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock262_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 2622000 then 0 else
      if 2632000 ≤ completePrimeRungs[k.val]! then ((260368283,684000520737604),684) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock262) = completePrimeBlockValues262[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock262_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock262 = completePrimeBlockValues262[k.val]! := by
  rw [primeSummary_clip completePrimeBlock262_range,completePrimeBlock262_full_summary]
  exact completePrimeBlock262_clipped_summaries k

def completePrimeBlockValues263 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((257490128,679000514981261),679)]

theorem completePrimeBlock263_range : ∀ p ∈ coprimePrimeBlock263, 2632000 < p ∧ p ≤ 2642000 := by decide +kernel

theorem completePrimeBlock263_full_summary :
    primeSummary 1000000000000 2642000 coprimePrimeBlock263 = ((257490128,679000514981261),679) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock263_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 2632000 then 0 else
      if 2642000 ≤ completePrimeRungs[k.val]! then ((257490128,679000514981261),679) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock263) = completePrimeBlockValues263[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock263_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock263 = completePrimeBlockValues263[k.val]! := by
  rw [primeSummary_clip completePrimeBlock263_range,completePrimeBlock263_full_summary]
  exact completePrimeBlock263_clipped_summaries k

def completePrimeBlockValues264 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((259913648,688000519828382),688)]

theorem completePrimeBlock264_range : ∀ p ∈ coprimePrimeBlock264, 2642000 < p ∧ p ≤ 2652000 := by decide +kernel

theorem completePrimeBlock264_full_summary :
    primeSummary 1000000000000 2652000 coprimePrimeBlock264 = ((259913648,688000519828382),688) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock264_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 2642000 then 0 else
      if 2652000 ≤ completePrimeRungs[k.val]! then ((259913648,688000519828382),688) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock264) = completePrimeBlockValues264[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock264_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock264 = completePrimeBlockValues264[k.val]! := by
  rw [primeSummary_clip completePrimeBlock264_range,completePrimeBlock264_full_summary]
  exact completePrimeBlock264_clipped_summaries k

def completePrimeBlockValues265 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((258185892,686000516372820),686)]

theorem completePrimeBlock265_range : ∀ p ∈ coprimePrimeBlock265, 2652000 < p ∧ p ≤ 2662000 := by decide +kernel

theorem completePrimeBlock265_full_summary :
    primeSummary 1000000000000 2662000 coprimePrimeBlock265 = ((258185892,686000516372820),686) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock265_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 2652000 then 0 else
      if 2662000 ≤ completePrimeRungs[k.val]! then ((258185892,686000516372820),686) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock265) = completePrimeBlockValues265[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock265_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock265 = completePrimeBlockValues265[k.val]! := by
  rw [primeSummary_clip completePrimeBlock265_range,completePrimeBlock265_full_summary]
  exact completePrimeBlock265_clipped_summaries k

def completePrimeBlockValues266 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((244850279,653000489701559),653)]

theorem completePrimeBlock266_range : ∀ p ∈ coprimePrimeBlock266, 2662000 < p ∧ p ≤ 2672000 := by decide +kernel

theorem completePrimeBlock266_full_summary :
    primeSummary 1000000000000 2672000 coprimePrimeBlock266 = ((244850279,653000489701559),653) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock266_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 2662000 then 0 else
      if 2672000 ≤ completePrimeRungs[k.val]! then ((244850279,653000489701559),653) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock266) = completePrimeBlockValues266[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock266_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock266 = completePrimeBlockValues266[k.val]! := by
  rw [primeSummary_clip completePrimeBlock266_range,completePrimeBlock266_full_summary]
  exact completePrimeBlock266_clipped_summaries k

def completePrimeBlockValues267 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((252518941,676000505038887),676)]

theorem completePrimeBlock267_range : ∀ p ∈ coprimePrimeBlock267, 2672000 < p ∧ p ≤ 2682000 := by decide +kernel

theorem completePrimeBlock267_full_summary :
    primeSummary 1000000000000 2682000 coprimePrimeBlock267 = ((252518941,676000505038887),676) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock267_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 2672000 then 0 else
      if 2682000 ≤ completePrimeRungs[k.val]! then ((252518941,676000505038887),676) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock267) = completePrimeBlockValues267[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock267_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock267 = completePrimeBlockValues267[k.val]! := by
  rw [primeSummary_clip completePrimeBlock267_range,completePrimeBlock267_full_summary]
  exact completePrimeBlock267_clipped_summaries k

def completePrimeBlockValues268 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((254184742,683000508370524),683)]

theorem completePrimeBlock268_range : ∀ p ∈ coprimePrimeBlock268, 2682000 < p ∧ p ≤ 2692000 := by decide +kernel

theorem completePrimeBlock268_full_summary :
    primeSummary 1000000000000 2692000 coprimePrimeBlock268 = ((254184742,683000508370524),683) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock268_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 2682000 then 0 else
      if 2692000 ≤ completePrimeRungs[k.val]! then ((254184742,683000508370524),683) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock268) = completePrimeBlockValues268[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock268_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock268 = completePrimeBlockValues268[k.val]! := by
  rw [primeSummary_clip completePrimeBlock268_range,completePrimeBlock268_full_summary]
  exact completePrimeBlock268_clipped_summaries k

def completePrimeBlockValues269 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((253617803,684000507236615),684)]

theorem completePrimeBlock269_range : ∀ p ∈ coprimePrimeBlock269, 2692000 < p ∧ p ≤ 2702000 := by decide +kernel

theorem completePrimeBlock269_full_summary :
    primeSummary 1000000000000 2702000 coprimePrimeBlock269 = ((253617803,684000507236615),684) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock269_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 2692000 then 0 else
      if 2702000 ≤ completePrimeRungs[k.val]! then ((253617803,684000507236615),684) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock269) = completePrimeBlockValues269[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock269_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock269 = completePrimeBlockValues269[k.val]! := by
  rw [primeSummary_clip completePrimeBlock269_range,completePrimeBlock269_full_summary]
  exact completePrimeBlock269_clipped_summaries k

def completePrimeGroupBlockValues26 : Array (Array ((ℕ × ℕ) × ℕ)) := #[completePrimeBlockValues260, completePrimeBlockValues261, completePrimeBlockValues262, completePrimeBlockValues263, completePrimeBlockValues264, completePrimeBlockValues265, completePrimeBlockValues266, completePrimeBlockValues267, completePrimeBlockValues268, completePrimeBlockValues269]
def completePrimeGroupValues26 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((2553763027,6772005107536295),6772)]

theorem completePrimeGroup26_summary_arithmetic : ∀ k : Fin 15,
    ((List.range 10).map (fun i => completePrimeGroupBlockValues26[i]![k.val]!)).sum =
      completePrimeGroupValues26[k.val]! := by decide +kernel

theorem completePrimeGroup26_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeGroupList26 = completePrimeGroupValues26[k.val]! := by
  have h : ∀ i : Fin 10,
      primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeGroupBlocks26[i.val]! =
        completePrimeGroupBlockValues26[i.val]![k.val]! := by
    exact (Fin.cases (completePrimeBlock260_summaries k) (Fin.cases (completePrimeBlock261_summaries k) (Fin.cases (completePrimeBlock262_summaries k) (Fin.cases (completePrimeBlock263_summaries k) (Fin.cases (completePrimeBlock264_summaries k) (Fin.cases (completePrimeBlock265_summaries k) (Fin.cases (completePrimeBlock266_summaries k) (Fin.cases (completePrimeBlock267_summaries k) (Fin.cases (completePrimeBlock268_summaries k) (Fin.cases (completePrimeBlock269_summaries k) (fun i => Fin.elim0 i)))))))))))
  unfold coprimePrimeGroupList26
  rw [primeSummary_flatMap]
  trans ((List.range 10).map (fun i => completePrimeGroupBlockValues26[i]![k.val]!)).sum
  · congr 1
    apply List.map_congr_left
    intro i hi
    exact h ⟨i,List.mem_range.mp hi⟩
  · exact completePrimeGroup26_summary_arithmetic k

end BrunTitchmarsh
