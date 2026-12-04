import BrunTitchmarsh.CompletePrimeSummaryData
import BrunTitchmarsh.CoprimePrimeGroup10

set_option Elab.async false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
namespace BrunTitchmarsh

attribute [local irreducible] primeSummary

def completePrimeBlockValues100 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((731919187,737001463839497),737), ((731919187,737001463839497),737), ((731919187,737001463839497),737), ((731919187,737001463839497),737), ((731919187,737001463839497),737)]

theorem completePrimeBlock100_range : ∀ p ∈ coprimePrimeBlock100, 1002000 < p ∧ p ≤ 1012000 := by decide +kernel

theorem completePrimeBlock100_full_summary :
    primeSummary 1000000000000 1012000 coprimePrimeBlock100 = ((731919187,737001463839497),737) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock100_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 1002000 then 0 else
      if 1012000 ≤ completePrimeRungs[k.val]! then ((731919187,737001463839497),737) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock100) = completePrimeBlockValues100[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock100_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock100 = completePrimeBlockValues100[k.val]! := by
  rw [primeSummary_clip completePrimeBlock100_range,completePrimeBlock100_full_summary]
  exact completePrimeBlock100_clipped_summaries k

def completePrimeBlockValues101 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((723702631,736001447406349),736), ((723702631,736001447406349),736), ((723702631,736001447406349),736), ((723702631,736001447406349),736), ((723702631,736001447406349),736)]

theorem completePrimeBlock101_range : ∀ p ∈ coprimePrimeBlock101, 1012000 < p ∧ p ≤ 1022000 := by decide +kernel

theorem completePrimeBlock101_full_summary :
    primeSummary 1000000000000 1022000 coprimePrimeBlock101 = ((723702631,736001447406349),736) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock101_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 1012000 then 0 else
      if 1022000 ≤ completePrimeRungs[k.val]! then ((723702631,736001447406349),736) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock101) = completePrimeBlockValues101[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock101_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock101 = completePrimeBlockValues101[k.val]! := by
  rw [primeSummary_clip completePrimeBlock101_range,completePrimeBlock101_full_summary]
  exact completePrimeBlock101_clipped_summaries k

def completePrimeBlockValues102 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((693332004,712001386665076),712), ((693332004,712001386665076),712), ((693332004,712001386665076),712), ((693332004,712001386665076),712), ((693332004,712001386665076),712)]

theorem completePrimeBlock102_range : ∀ p ∈ coprimePrimeBlock102, 1022000 < p ∧ p ≤ 1032000 := by decide +kernel

theorem completePrimeBlock102_full_summary :
    primeSummary 1000000000000 1032000 coprimePrimeBlock102 = ((693332004,712001386665076),712) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock102_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 1022000 then 0 else
      if 1032000 ≤ completePrimeRungs[k.val]! then ((693332004,712001386665076),712) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock102) = completePrimeBlockValues102[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock102_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock102 = completePrimeBlockValues102[k.val]! := by
  rw [primeSummary_clip completePrimeBlock102_range,completePrimeBlock102_full_summary]
  exact completePrimeBlock102_clipped_summaries k

def completePrimeBlockValues103 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((693375925,719001386752906),719), ((693375925,719001386752906),719), ((693375925,719001386752906),719), ((693375925,719001386752906),719), ((693375925,719001386752906),719)]

theorem completePrimeBlock103_range : ∀ p ∈ coprimePrimeBlock103, 1032000 < p ∧ p ≤ 1042000 := by decide +kernel

theorem completePrimeBlock103_full_summary :
    primeSummary 1000000000000 1042000 coprimePrimeBlock103 = ((693375925,719001386752906),719) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock103_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 1032000 then 0 else
      if 1042000 ≤ completePrimeRungs[k.val]! then ((693375925,719001386752906),719) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock103) = completePrimeBlockValues103[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock103_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock103 = completePrimeBlockValues103[k.val]! := by
  rw [primeSummary_clip completePrimeBlock103_range,completePrimeBlock103_full_summary]
  exact completePrimeBlock103_clipped_summaries k

def completePrimeBlockValues104 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((682933624,715001365868325),715), ((682933624,715001365868325),715), ((682933624,715001365868325),715), ((682933624,715001365868325),715), ((682933624,715001365868325),715)]

theorem completePrimeBlock104_range : ∀ p ∈ coprimePrimeBlock104, 1042000 < p ∧ p ≤ 1052000 := by decide +kernel

theorem completePrimeBlock104_full_summary :
    primeSummary 1000000000000 1052000 coprimePrimeBlock104 = ((682933624,715001365868325),715) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock104_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 1042000 then 0 else
      if 1052000 ≤ completePrimeRungs[k.val]! then ((682933624,715001365868325),715) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock104) = completePrimeBlockValues104[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock104_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock104 = completePrimeBlockValues104[k.val]! := by
  rw [primeSummary_clip completePrimeBlock104_range,completePrimeBlock104_full_summary]
  exact completePrimeBlock104_clipped_summaries k

def completePrimeBlockValues105 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((666966808,705001333934688),705), ((666966808,705001333934688),705), ((666966808,705001333934688),705), ((666966808,705001333934688),705), ((666966808,705001333934688),705)]

theorem completePrimeBlock105_range : ∀ p ∈ coprimePrimeBlock105, 1052000 < p ∧ p ≤ 1062000 := by decide +kernel

theorem completePrimeBlock105_full_summary :
    primeSummary 1000000000000 1062000 coprimePrimeBlock105 = ((666966808,705001333934688),705) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock105_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 1052000 then 0 else
      if 1062000 ≤ completePrimeRungs[k.val]! then ((666966808,705001333934688),705) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock105) = completePrimeBlockValues105[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock105_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock105 = completePrimeBlockValues105[k.val]! := by
  rw [primeSummary_clip completePrimeBlock105_range,completePrimeBlock105_full_summary]
  exact completePrimeBlock105_clipped_summaries k

def completePrimeBlockValues106 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((677548861,723001355098818),723), ((677548861,723001355098818),723), ((677548861,723001355098818),723), ((677548861,723001355098818),723), ((677548861,723001355098818),723)]

theorem completePrimeBlock106_range : ∀ p ∈ coprimePrimeBlock106, 1062000 < p ∧ p ≤ 1072000 := by decide +kernel

theorem completePrimeBlock106_full_summary :
    primeSummary 1000000000000 1072000 coprimePrimeBlock106 = ((677548861,723001355098818),723) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock106_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 1062000 then 0 else
      if 1072000 ≤ completePrimeRungs[k.val]! then ((677548861,723001355098818),723) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock106) = completePrimeBlockValues106[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock106_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock106 = completePrimeBlockValues106[k.val]! := by
  rw [primeSummary_clip completePrimeBlock106_range,completePrimeBlock106_full_summary]
  exact completePrimeBlock106_clipped_summaries k

def completePrimeBlockValues107 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((674038934,726001348078966),726), ((674038934,726001348078966),726), ((674038934,726001348078966),726), ((674038934,726001348078966),726), ((674038934,726001348078966),726)]

theorem completePrimeBlock107_range : ∀ p ∈ coprimePrimeBlock107, 1072000 < p ∧ p ≤ 1082000 := by decide +kernel

theorem completePrimeBlock107_full_summary :
    primeSummary 1000000000000 1082000 coprimePrimeBlock107 = ((674038934,726001348078966),726) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock107_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 1072000 then 0 else
      if 1082000 ≤ completePrimeRungs[k.val]! then ((674038934,726001348078966),726) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock107) = completePrimeBlockValues107[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock107_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock107 = completePrimeBlockValues107[k.val]! := by
  rw [primeSummary_clip completePrimeBlock107_range,completePrimeBlock107_full_summary]
  exact completePrimeBlock107_clipped_summaries k

def completePrimeBlockValues108 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((649479469,706001298959989),706), ((649479469,706001298959989),706), ((649479469,706001298959989),706), ((649479469,706001298959989),706), ((649479469,706001298959989),706)]

theorem completePrimeBlock108_range : ∀ p ∈ coprimePrimeBlock108, 1082000 < p ∧ p ≤ 1092000 := by decide +kernel

theorem completePrimeBlock108_full_summary :
    primeSummary 1000000000000 1092000 coprimePrimeBlock108 = ((649479469,706001298959989),706) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock108_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 1082000 then 0 else
      if 1092000 ≤ completePrimeRungs[k.val]! then ((649479469,706001298959989),706) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock108) = completePrimeBlockValues108[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock108_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock108 = completePrimeBlockValues108[k.val]! := by
  rw [primeSummary_clip completePrimeBlock108_range,completePrimeBlock108_full_summary]
  exact completePrimeBlock108_clipped_summaries k

def completePrimeBlockValues109 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((664600605,729001329202314),729), ((664600605,729001329202314),729), ((664600605,729001329202314),729), ((664600605,729001329202314),729), ((664600605,729001329202314),729)]

theorem completePrimeBlock109_range : ∀ p ∈ coprimePrimeBlock109, 1092000 < p ∧ p ≤ 1102000 := by decide +kernel

theorem completePrimeBlock109_full_summary :
    primeSummary 1000000000000 1102000 coprimePrimeBlock109 = ((664600605,729001329202314),729) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock109_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 1092000 then 0 else
      if 1102000 ≤ completePrimeRungs[k.val]! then ((664600605,729001329202314),729) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock109) = completePrimeBlockValues109[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock109_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock109 = completePrimeBlockValues109[k.val]! := by
  rw [primeSummary_clip completePrimeBlock109_range,completePrimeBlock109_full_summary]
  exact completePrimeBlock109_clipped_summaries k

def completePrimeGroupBlockValues10 : Array (Array ((ℕ × ℕ) × ℕ)) := #[completePrimeBlockValues100, completePrimeBlockValues101, completePrimeBlockValues102, completePrimeBlockValues103, completePrimeBlockValues104, completePrimeBlockValues105, completePrimeBlockValues106, completePrimeBlockValues107, completePrimeBlockValues108, completePrimeBlockValues109]
def completePrimeGroupValues10 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((6857898048,7208013715806928),7208), ((6857898048,7208013715806928),7208), ((6857898048,7208013715806928),7208), ((6857898048,7208013715806928),7208), ((6857898048,7208013715806928),7208)]

theorem completePrimeGroup10_summary_arithmetic : ∀ k : Fin 15,
    ((List.range 10).map (fun i => completePrimeGroupBlockValues10[i]![k.val]!)).sum =
      completePrimeGroupValues10[k.val]! := by decide +kernel

theorem completePrimeGroup10_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeGroupList10 = completePrimeGroupValues10[k.val]! := by
  have h : ∀ i : Fin 10,
      primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeGroupBlocks10[i.val]! =
        completePrimeGroupBlockValues10[i.val]![k.val]! := by
    exact (Fin.cases (completePrimeBlock100_summaries k) (Fin.cases (completePrimeBlock101_summaries k) (Fin.cases (completePrimeBlock102_summaries k) (Fin.cases (completePrimeBlock103_summaries k) (Fin.cases (completePrimeBlock104_summaries k) (Fin.cases (completePrimeBlock105_summaries k) (Fin.cases (completePrimeBlock106_summaries k) (Fin.cases (completePrimeBlock107_summaries k) (Fin.cases (completePrimeBlock108_summaries k) (Fin.cases (completePrimeBlock109_summaries k) (fun i => Fin.elim0 i)))))))))))
  unfold coprimePrimeGroupList10
  rw [primeSummary_flatMap]
  trans ((List.range 10).map (fun i => completePrimeGroupBlockValues10[i]![k.val]!)).sum
  · congr 1
    apply List.map_congr_left
    intro i hi
    exact h ⟨i,List.mem_range.mp hi⟩
  · exact completePrimeGroup10_summary_arithmetic k

end BrunTitchmarsh
