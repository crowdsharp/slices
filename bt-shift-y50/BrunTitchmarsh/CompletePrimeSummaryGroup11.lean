import BrunTitchmarsh.CompletePrimeSummaryData
import BrunTitchmarsh.CoprimePrimeGroup11

set_option Elab.async false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
namespace BrunTitchmarsh

attribute [local irreducible] primeSummary

def completePrimeBlockValues110 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((670283250,742001340567610),742), ((670283250,742001340567610),742), ((670283250,742001340567610),742), ((670283250,742001340567610),742), ((670283250,742001340567610),742)]

theorem completePrimeBlock110_range : ∀ p ∈ coprimePrimeBlock110, 1102000 < p ∧ p ≤ 1112000 := by decide +kernel

theorem completePrimeBlock110_full_summary :
    primeSummary 1000000000000 1112000 coprimePrimeBlock110 = ((670283250,742001340567610),742) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock110_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 1102000 then 0 else
      if 1112000 ≤ completePrimeRungs[k.val]! then ((670283250,742001340567610),742) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock110) = completePrimeBlockValues110[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock110_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock110 = completePrimeBlockValues110[k.val]! := by
  rw [primeSummary_clip completePrimeBlock110_range,completePrimeBlock110_full_summary]
  exact completePrimeBlock110_clipped_summaries k

def completePrimeBlockValues111 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((638358857,713001276718790),713), ((638358857,713001276718790),713), ((638358857,713001276718790),713), ((638358857,713001276718790),713), ((638358857,713001276718790),713)]

theorem completePrimeBlock111_range : ∀ p ∈ coprimePrimeBlock111, 1112000 < p ∧ p ≤ 1122000 := by decide +kernel

theorem completePrimeBlock111_full_summary :
    primeSummary 1000000000000 1122000 coprimePrimeBlock111 = ((638358857,713001276718790),713) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock111_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 1112000 then 0 else
      if 1122000 ≤ completePrimeRungs[k.val]! then ((638358857,713001276718790),713) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock111) = completePrimeBlockValues111[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock111_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock111 = completePrimeBlockValues111[k.val]! := by
  rw [primeSummary_clip completePrimeBlock111_range,completePrimeBlock111_full_summary]
  exact completePrimeBlock111_clipped_summaries k

def completePrimeBlockValues112 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((638806753,720001277614587),720), ((638806753,720001277614587),720), ((638806753,720001277614587),720), ((638806753,720001277614587),720), ((638806753,720001277614587),720)]

theorem completePrimeBlock112_range : ∀ p ∈ coprimePrimeBlock112, 1122000 < p ∧ p ≤ 1132000 := by decide +kernel

theorem completePrimeBlock112_full_summary :
    primeSummary 1000000000000 1132000 coprimePrimeBlock112 = ((638806753,720001277614587),720) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock112_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 1122000 then 0 else
      if 1132000 ≤ completePrimeRungs[k.val]! then ((638806753,720001277614587),720) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock112) = completePrimeBlockValues112[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock112_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock112 = completePrimeBlockValues112[k.val]! := by
  rw [primeSummary_clip completePrimeBlock112_range,completePrimeBlock112_full_summary]
  exact completePrimeBlock112_clipped_summaries k

def completePrimeBlockValues113 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((623593305,709001247187669),709), ((623593305,709001247187669),709), ((623593305,709001247187669),709), ((623593305,709001247187669),709), ((623593305,709001247187669),709)]

theorem completePrimeBlock113_range : ∀ p ∈ coprimePrimeBlock113, 1132000 < p ∧ p ≤ 1142000 := by decide +kernel

theorem completePrimeBlock113_full_summary :
    primeSummary 1000000000000 1142000 coprimePrimeBlock113 = ((623593305,709001247187669),709) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock113_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 1132000 then 0 else
      if 1142000 ≤ completePrimeRungs[k.val]! then ((623593305,709001247187669),709) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock113) = completePrimeBlockValues113[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock113_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock113 = completePrimeBlockValues113[k.val]! := by
  rw [primeSummary_clip completePrimeBlock113_range,completePrimeBlock113_full_summary]
  exact completePrimeBlock113_clipped_summaries k

def completePrimeBlockValues114 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((620711211,712001241423509),712), ((620711211,712001241423509),712), ((620711211,712001241423509),712), ((620711211,712001241423509),712), ((620711211,712001241423509),712)]

theorem completePrimeBlock114_range : ∀ p ∈ coprimePrimeBlock114, 1142000 < p ∧ p ≤ 1152000 := by decide +kernel

theorem completePrimeBlock114_full_summary :
    primeSummary 1000000000000 1152000 coprimePrimeBlock114 = ((620711211,712001241423509),712) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock114_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 1142000 then 0 else
      if 1152000 ≤ completePrimeRungs[k.val]! then ((620711211,712001241423509),712) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock114) = completePrimeBlockValues114[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock114_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock114 = completePrimeBlockValues114[k.val]! := by
  rw [primeSummary_clip completePrimeBlock114_range,completePrimeBlock114_full_summary]
  exact completePrimeBlock114_clipped_summaries k

def completePrimeBlockValues115 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((627453632,726001254908339),726), ((627453632,726001254908339),726), ((627453632,726001254908339),726), ((627453632,726001254908339),726), ((627453632,726001254908339),726)]

theorem completePrimeBlock115_range : ∀ p ∈ coprimePrimeBlock115, 1152000 < p ∧ p ≤ 1162000 := by decide +kernel

theorem completePrimeBlock115_full_summary :
    primeSummary 1000000000000 1162000 coprimePrimeBlock115 = ((627453632,726001254908339),726) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock115_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 1152000 then 0 else
      if 1162000 ≤ completePrimeRungs[k.val]! then ((627453632,726001254908339),726) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock115) = completePrimeBlockValues115[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock115_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock115 = completePrimeBlockValues115[k.val]! := by
  rw [primeSummary_clip completePrimeBlock115_range,completePrimeBlock115_full_summary]
  exact completePrimeBlock115_clipped_summaries k

def completePrimeBlockValues116 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((625590817,730001251182730),730), ((625590817,730001251182730),730), ((625590817,730001251182730),730), ((625590817,730001251182730),730), ((625590817,730001251182730),730)]

theorem completePrimeBlock116_range : ∀ p ∈ coprimePrimeBlock116, 1162000 < p ∧ p ≤ 1172000 := by decide +kernel

theorem completePrimeBlock116_full_summary :
    primeSummary 1000000000000 1172000 coprimePrimeBlock116 = ((625590817,730001251182730),730) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock116_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 1162000 then 0 else
      if 1172000 ≤ completePrimeRungs[k.val]! then ((625590817,730001251182730),730) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock116) = completePrimeBlockValues116[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock116_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock116 = completePrimeBlockValues116[k.val]! := by
  rw [primeSummary_clip completePrimeBlock116_range,completePrimeBlock116_full_summary]
  exact completePrimeBlock116_clipped_summaries k

def completePrimeBlockValues117 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((621869344,732001243739792),732), ((621869344,732001243739792),732), ((621869344,732001243739792),732), ((621869344,732001243739792),732), ((621869344,732001243739792),732)]

theorem completePrimeBlock117_range : ∀ p ∈ coprimePrimeBlock117, 1172000 < p ∧ p ≤ 1182000 := by decide +kernel

theorem completePrimeBlock117_full_summary :
    primeSummary 1000000000000 1182000 coprimePrimeBlock117 = ((621869344,732001243739792),732) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock117_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 1172000 then 0 else
      if 1182000 ≤ completePrimeRungs[k.val]! then ((621869344,732001243739792),732) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock117) = completePrimeBlockValues117[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock117_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock117 = completePrimeBlockValues117[k.val]! := by
  rw [primeSummary_clip completePrimeBlock117_range,completePrimeBlock117_full_summary]
  exact completePrimeBlock117_clipped_summaries k

def completePrimeBlockValues118 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((610791747,725001221584599),725), ((610791747,725001221584599),725), ((610791747,725001221584599),725), ((610791747,725001221584599),725), ((610791747,725001221584599),725)]

theorem completePrimeBlock118_range : ∀ p ∈ coprimePrimeBlock118, 1182000 < p ∧ p ≤ 1192000 := by decide +kernel

theorem completePrimeBlock118_full_summary :
    primeSummary 1000000000000 1192000 coprimePrimeBlock118 = ((610791747,725001221584599),725) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock118_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 1182000 then 0 else
      if 1192000 ≤ completePrimeRungs[k.val]! then ((610791747,725001221584599),725) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock118) = completePrimeBlockValues118[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock118_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock118 = completePrimeBlockValues118[k.val]! := by
  rw [primeSummary_clip completePrimeBlock118_range,completePrimeBlock118_full_summary]
  exact completePrimeBlock118_clipped_summaries k

def completePrimeBlockValues119 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((587336622,703001174674303),703), ((587336622,703001174674303),703), ((587336622,703001174674303),703), ((587336622,703001174674303),703), ((587336622,703001174674303),703)]

theorem completePrimeBlock119_range : ∀ p ∈ coprimePrimeBlock119, 1192000 < p ∧ p ≤ 1202000 := by decide +kernel

theorem completePrimeBlock119_full_summary :
    primeSummary 1000000000000 1202000 coprimePrimeBlock119 = ((587336622,703001174674303),703) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock119_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 1192000 then 0 else
      if 1202000 ≤ completePrimeRungs[k.val]! then ((587336622,703001174674303),703) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock119) = completePrimeBlockValues119[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock119_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock119 = completePrimeBlockValues119[k.val]! := by
  rw [primeSummary_clip completePrimeBlock119_range,completePrimeBlock119_full_summary]
  exact completePrimeBlock119_clipped_summaries k

def completePrimeGroupBlockValues11 : Array (Array ((ℕ × ℕ) × ℕ)) := #[completePrimeBlockValues110, completePrimeBlockValues111, completePrimeBlockValues112, completePrimeBlockValues113, completePrimeBlockValues114, completePrimeBlockValues115, completePrimeBlockValues116, completePrimeBlockValues117, completePrimeBlockValues118, completePrimeBlockValues119]
def completePrimeGroupValues11 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((6264795538,7212012529601928),7212), ((6264795538,7212012529601928),7212), ((6264795538,7212012529601928),7212), ((6264795538,7212012529601928),7212), ((6264795538,7212012529601928),7212)]

theorem completePrimeGroup11_summary_arithmetic : ∀ k : Fin 15,
    ((List.range 10).map (fun i => completePrimeGroupBlockValues11[i]![k.val]!)).sum =
      completePrimeGroupValues11[k.val]! := by decide +kernel

theorem completePrimeGroup11_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeGroupList11 = completePrimeGroupValues11[k.val]! := by
  have h : ∀ i : Fin 10,
      primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeGroupBlocks11[i.val]! =
        completePrimeGroupBlockValues11[i.val]![k.val]! := by
    exact (Fin.cases (completePrimeBlock110_summaries k) (Fin.cases (completePrimeBlock111_summaries k) (Fin.cases (completePrimeBlock112_summaries k) (Fin.cases (completePrimeBlock113_summaries k) (Fin.cases (completePrimeBlock114_summaries k) (Fin.cases (completePrimeBlock115_summaries k) (Fin.cases (completePrimeBlock116_summaries k) (Fin.cases (completePrimeBlock117_summaries k) (Fin.cases (completePrimeBlock118_summaries k) (Fin.cases (completePrimeBlock119_summaries k) (fun i => Fin.elim0 i)))))))))))
  unfold coprimePrimeGroupList11
  rw [primeSummary_flatMap]
  trans ((List.range 10).map (fun i => completePrimeGroupBlockValues11[i]![k.val]!)).sum
  · congr 1
    apply List.map_congr_left
    intro i hi
    exact h ⟨i,List.mem_range.mp hi⟩
  · exact completePrimeGroup11_summary_arithmetic k

end BrunTitchmarsh
