import BrunTitchmarsh.CompletePrimeSummaryData
import BrunTitchmarsh.CoprimePrimeGroup5

set_option Elab.async false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
namespace BrunTitchmarsh

attribute [local irreducible] primeSummary

def completePrimeBlockValues50 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((1487078188,754002974157516),754), ((1487078188,754002974157516),754), ((1487078188,754002974157516),754), ((1487078188,754002974157516),754), ((1487078188,754002974157516),754), ((1487078188,754002974157516),754), ((1487078188,754002974157516),754), ((1487078188,754002974157516),754)]

theorem completePrimeBlock50_range : ∀ p ∈ coprimePrimeBlock50, 502000 < p ∧ p ≤ 512000 := by decide +kernel

theorem completePrimeBlock50_full_summary :
    primeSummary 1000000000000 512000 coprimePrimeBlock50 = ((1487078188,754002974157516),754) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock50_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 502000 then 0 else
      if 512000 ≤ completePrimeRungs[k.val]! then ((1487078188,754002974157516),754) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock50) = completePrimeBlockValues50[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock50_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock50 = completePrimeBlockValues50[k.val]! := by
  rw [primeSummary_clip completePrimeBlock50_range,completePrimeBlock50_full_summary]
  exact completePrimeBlock50_clipped_summaries k

def completePrimeBlockValues51 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((1493078356,772002986157871),772), ((1493078356,772002986157871),772), ((1493078356,772002986157871),772), ((1493078356,772002986157871),772), ((1493078356,772002986157871),772), ((1493078356,772002986157871),772), ((1493078356,772002986157871),772), ((1493078356,772002986157871),772)]

theorem completePrimeBlock51_range : ∀ p ∈ coprimePrimeBlock51, 512000 < p ∧ p ≤ 522000 := by decide +kernel

theorem completePrimeBlock51_full_summary :
    primeSummary 1000000000000 522000 coprimePrimeBlock51 = ((1493078356,772002986157871),772) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock51_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 512000 then 0 else
      if 522000 ≤ completePrimeRungs[k.val]! then ((1493078356,772002986157871),772) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock51) = completePrimeBlockValues51[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock51_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock51 = completePrimeBlockValues51[k.val]! := by
  rw [primeSummary_clip completePrimeBlock51_range,completePrimeBlock51_full_summary]
  exact completePrimeBlock51_clipped_summaries k

def completePrimeBlockValues52 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((1434656838,756002869314814),756), ((1434656838,756002869314814),756), ((1434656838,756002869314814),756), ((1434656838,756002869314814),756), ((1434656838,756002869314814),756), ((1434656838,756002869314814),756), ((1434656838,756002869314814),756), ((1434656838,756002869314814),756)]

theorem completePrimeBlock52_range : ∀ p ∈ coprimePrimeBlock52, 522000 < p ∧ p ≤ 532000 := by decide +kernel

theorem completePrimeBlock52_full_summary :
    primeSummary 1000000000000 532000 coprimePrimeBlock52 = ((1434656838,756002869314814),756) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock52_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 522000 then 0 else
      if 532000 ≤ completePrimeRungs[k.val]! then ((1434656838,756002869314814),756) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock52) = completePrimeBlockValues52[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock52_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock52 = completePrimeBlockValues52[k.val]! := by
  rw [primeSummary_clip completePrimeBlock52_range,completePrimeBlock52_full_summary]
  exact completePrimeBlock52_clipped_summaries k

def completePrimeBlockValues53 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((1394901826,749002789804772),749), ((1394901826,749002789804772),749), ((1394901826,749002789804772),749), ((1394901826,749002789804772),749), ((1394901826,749002789804772),749), ((1394901826,749002789804772),749), ((1394901826,749002789804772),749), ((1394901826,749002789804772),749)]

theorem completePrimeBlock53_range : ∀ p ∈ coprimePrimeBlock53, 532000 < p ∧ p ≤ 542000 := by decide +kernel

theorem completePrimeBlock53_full_summary :
    primeSummary 1000000000000 542000 coprimePrimeBlock53 = ((1394901826,749002789804772),749) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock53_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 532000 then 0 else
      if 542000 ≤ completePrimeRungs[k.val]! then ((1394901826,749002789804772),749) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock53) = completePrimeBlockValues53[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock53_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock53 = completePrimeBlockValues53[k.val]! := by
  rw [primeSummary_clip completePrimeBlock53_range,completePrimeBlock53_full_summary]
  exact completePrimeBlock53_clipped_summaries k

def completePrimeBlockValues54 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((1378408968,754002756819062),754), ((1378408968,754002756819062),754), ((1378408968,754002756819062),754), ((1378408968,754002756819062),754), ((1378408968,754002756819062),754), ((1378408968,754002756819062),754), ((1378408968,754002756819062),754), ((1378408968,754002756819062),754)]

theorem completePrimeBlock54_range : ∀ p ∈ coprimePrimeBlock54, 542000 < p ∧ p ≤ 552000 := by decide +kernel

theorem completePrimeBlock54_full_summary :
    primeSummary 1000000000000 552000 coprimePrimeBlock54 = ((1378408968,754002756819062),754) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock54_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 542000 then 0 else
      if 552000 ≤ completePrimeRungs[k.val]! then ((1378408968,754002756819062),754) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock54) = completePrimeBlockValues54[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock54_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock54 = completePrimeBlockValues54[k.val]! := by
  rw [primeSummary_clip completePrimeBlock54_range,completePrimeBlock54_full_summary]
  exact completePrimeBlock54_clipped_summaries k

def completePrimeBlockValues55 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((1334020978,743002668043079),743), ((1334020978,743002668043079),743), ((1334020978,743002668043079),743), ((1334020978,743002668043079),743), ((1334020978,743002668043079),743), ((1334020978,743002668043079),743), ((1334020978,743002668043079),743), ((1334020978,743002668043079),743)]

theorem completePrimeBlock55_range : ∀ p ∈ coprimePrimeBlock55, 552000 < p ∧ p ≤ 562000 := by decide +kernel

theorem completePrimeBlock55_full_summary :
    primeSummary 1000000000000 562000 coprimePrimeBlock55 = ((1334020978,743002668043079),743) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock55_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 552000 then 0 else
      if 562000 ≤ completePrimeRungs[k.val]! then ((1334020978,743002668043079),743) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock55) = completePrimeBlockValues55[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock55_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock55 = completePrimeBlockValues55[k.val]! := by
  rw [primeSummary_clip completePrimeBlock55_range,completePrimeBlock55_full_summary]
  exact completePrimeBlock55_clipped_summaries k

def completePrimeBlockValues56 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((1335097533,757002670196190),757), ((1335097533,757002670196190),757), ((1335097533,757002670196190),757), ((1335097533,757002670196190),757), ((1335097533,757002670196190),757), ((1335097533,757002670196190),757), ((1335097533,757002670196190),757), ((1335097533,757002670196190),757)]

theorem completePrimeBlock56_range : ∀ p ∈ coprimePrimeBlock56, 562000 < p ∧ p ≤ 572000 := by decide +kernel

theorem completePrimeBlock56_full_summary :
    primeSummary 1000000000000 572000 coprimePrimeBlock56 = ((1335097533,757002670196190),757) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock56_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 562000 then 0 else
      if 572000 ≤ completePrimeRungs[k.val]! then ((1335097533,757002670196190),757) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock56) = completePrimeBlockValues56[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock56_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock56 = completePrimeBlockValues56[k.val]! := by
  rw [primeSummary_clip completePrimeBlock56_range,completePrimeBlock56_full_summary]
  exact completePrimeBlock56_clipped_summaries k

def completePrimeBlockValues57 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((1324131086,764002648263317),764), ((1324131086,764002648263317),764), ((1324131086,764002648263317),764), ((1324131086,764002648263317),764), ((1324131086,764002648263317),764), ((1324131086,764002648263317),764), ((1324131086,764002648263317),764), ((1324131086,764002648263317),764)]

theorem completePrimeBlock57_range : ∀ p ∈ coprimePrimeBlock57, 572000 < p ∧ p ≤ 582000 := by decide +kernel

theorem completePrimeBlock57_full_summary :
    primeSummary 1000000000000 582000 coprimePrimeBlock57 = ((1324131086,764002648263317),764) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock57_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 572000 then 0 else
      if 582000 ≤ completePrimeRungs[k.val]! then ((1324131086,764002648263317),764) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock57) = completePrimeBlockValues57[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock57_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock57 = completePrimeBlockValues57[k.val]! := by
  rw [primeSummary_clip completePrimeBlock57_range,completePrimeBlock57_full_summary]
  exact completePrimeBlock57_clipped_summaries k

def completePrimeBlockValues58 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((1276201421,749002552403982),749), ((1276201421,749002552403982),749), ((1276201421,749002552403982),749), ((1276201421,749002552403982),749), ((1276201421,749002552403982),749), ((1276201421,749002552403982),749), ((1276201421,749002552403982),749), ((1276201421,749002552403982),749)]

theorem completePrimeBlock58_range : ∀ p ∈ coprimePrimeBlock58, 582000 < p ∧ p ≤ 592000 := by decide +kernel

theorem completePrimeBlock58_full_summary :
    primeSummary 1000000000000 592000 coprimePrimeBlock58 = ((1276201421,749002552403982),749) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock58_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 582000 then 0 else
      if 592000 ≤ completePrimeRungs[k.val]! then ((1276201421,749002552403982),749) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock58) = completePrimeBlockValues58[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock58_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock58 = completePrimeBlockValues58[k.val]! := by
  rw [primeSummary_clip completePrimeBlock58_range,completePrimeBlock58_full_summary]
  exact completePrimeBlock58_clipped_summaries k

def completePrimeBlockValues59 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((1269875739,758002539752632),758), ((1269875739,758002539752632),758), ((1269875739,758002539752632),758), ((1269875739,758002539752632),758), ((1269875739,758002539752632),758), ((1269875739,758002539752632),758), ((1269875739,758002539752632),758), ((1269875739,758002539752632),758)]

theorem completePrimeBlock59_range : ∀ p ∈ coprimePrimeBlock59, 592000 < p ∧ p ≤ 602000 := by decide +kernel

theorem completePrimeBlock59_full_summary :
    primeSummary 1000000000000 602000 coprimePrimeBlock59 = ((1269875739,758002539752632),758) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock59_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 592000 then 0 else
      if 602000 ≤ completePrimeRungs[k.val]! then ((1269875739,758002539752632),758) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock59) = completePrimeBlockValues59[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock59_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock59 = completePrimeBlockValues59[k.val]! := by
  rw [primeSummary_clip completePrimeBlock59_range,completePrimeBlock59_full_summary]
  exact completePrimeBlock59_clipped_summaries k

def completePrimeGroupBlockValues5 : Array (Array ((ℕ × ℕ) × ℕ)) := #[completePrimeBlockValues50, completePrimeBlockValues51, completePrimeBlockValues52, completePrimeBlockValues53, completePrimeBlockValues54, completePrimeBlockValues55, completePrimeBlockValues56, completePrimeBlockValues57, completePrimeBlockValues58, completePrimeBlockValues59]
def completePrimeGroupValues5 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((13727450933,7556027454913235),7556), ((13727450933,7556027454913235),7556), ((13727450933,7556027454913235),7556), ((13727450933,7556027454913235),7556), ((13727450933,7556027454913235),7556), ((13727450933,7556027454913235),7556), ((13727450933,7556027454913235),7556), ((13727450933,7556027454913235),7556)]

theorem completePrimeGroup5_summary_arithmetic : ∀ k : Fin 15,
    ((List.range 10).map (fun i => completePrimeGroupBlockValues5[i]![k.val]!)).sum =
      completePrimeGroupValues5[k.val]! := by decide +kernel

theorem completePrimeGroup5_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeGroupList5 = completePrimeGroupValues5[k.val]! := by
  have h : ∀ i : Fin 10,
      primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeGroupBlocks5[i.val]! =
        completePrimeGroupBlockValues5[i.val]![k.val]! := by
    exact (Fin.cases (completePrimeBlock50_summaries k) (Fin.cases (completePrimeBlock51_summaries k) (Fin.cases (completePrimeBlock52_summaries k) (Fin.cases (completePrimeBlock53_summaries k) (Fin.cases (completePrimeBlock54_summaries k) (Fin.cases (completePrimeBlock55_summaries k) (Fin.cases (completePrimeBlock56_summaries k) (Fin.cases (completePrimeBlock57_summaries k) (Fin.cases (completePrimeBlock58_summaries k) (Fin.cases (completePrimeBlock59_summaries k) (fun i => Fin.elim0 i)))))))))))
  unfold coprimePrimeGroupList5
  rw [primeSummary_flatMap]
  trans ((List.range 10).map (fun i => completePrimeGroupBlockValues5[i]![k.val]!)).sum
  · congr 1
    apply List.map_congr_left
    intro i hi
    exact h ⟨i,List.mem_range.mp hi⟩
  · exact completePrimeGroup5_summary_arithmetic k

end BrunTitchmarsh
