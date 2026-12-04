import BrunTitchmarsh.CompletePrimeSummaryData
import BrunTitchmarsh.CoprimePrimeGroup14

set_option Elab.async false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
namespace BrunTitchmarsh

attribute [local irreducible] primeSummary

def completePrimeBlockValues140 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((491096428,691000982193890),691), ((491096428,691000982193890),691), ((491096428,691000982193890),691), ((491096428,691000982193890),691)]

theorem completePrimeBlock140_range : ∀ p ∈ coprimePrimeBlock140, 1402000 < p ∧ p ≤ 1412000 := by decide +kernel

theorem completePrimeBlock140_full_summary :
    primeSummary 1000000000000 1412000 coprimePrimeBlock140 = ((491096428,691000982193890),691) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock140_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 1402000 then 0 else
      if 1412000 ≤ completePrimeRungs[k.val]! then ((491096428,691000982193890),691) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock140) = completePrimeBlockValues140[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock140_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock140 = completePrimeBlockValues140[k.val]! := by
  rw [primeSummary_clip completePrimeBlock140_range,completePrimeBlock140_full_summary]
  exact completePrimeBlock140_clipped_summaries k

def completePrimeBlockValues141 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((479188877,679000958378825),679), ((479188877,679000958378825),679), ((479188877,679000958378825),679), ((479188877,679000958378825),679)]

theorem completePrimeBlock141_range : ∀ p ∈ coprimePrimeBlock141, 1412000 < p ∧ p ≤ 1422000 := by decide +kernel

theorem completePrimeBlock141_full_summary :
    primeSummary 1000000000000 1422000 coprimePrimeBlock141 = ((479188877,679000958378825),679) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock141_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 1412000 then 0 else
      if 1422000 ≤ completePrimeRungs[k.val]! then ((479188877,679000958378825),679) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock141) = completePrimeBlockValues141[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock141_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock141 = completePrimeBlockValues141[k.val]! := by
  rw [primeSummary_clip completePrimeBlock141_range,completePrimeBlock141_full_summary]
  exact completePrimeBlock141_clipped_summaries k

def completePrimeBlockValues142 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((505950016,722001011901120),722), ((505950016,722001011901120),722), ((505950016,722001011901120),722), ((505950016,722001011901120),722)]

theorem completePrimeBlock142_range : ∀ p ∈ coprimePrimeBlock142, 1422000 < p ∧ p ≤ 1432000 := by decide +kernel

theorem completePrimeBlock142_full_summary :
    primeSummary 1000000000000 1432000 coprimePrimeBlock142 = ((505950016,722001011901120),722) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock142_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 1422000 then 0 else
      if 1432000 ≤ completePrimeRungs[k.val]! then ((505950016,722001011901120),722) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock142) = completePrimeBlockValues142[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock142_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock142 = completePrimeBlockValues142[k.val]! := by
  rw [primeSummary_clip completePrimeBlock142_range,completePrimeBlock142_full_summary]
  exact completePrimeBlock142_clipped_summaries k

def completePrimeBlockValues143 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((500367372,719001000735818),719), ((500367372,719001000735818),719), ((500367372,719001000735818),719), ((500367372,719001000735818),719)]

theorem completePrimeBlock143_range : ∀ p ∈ coprimePrimeBlock143, 1432000 < p ∧ p ≤ 1442000 := by decide +kernel

theorem completePrimeBlock143_full_summary :
    primeSummary 1000000000000 1442000 coprimePrimeBlock143 = ((500367372,719001000735818),719) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock143_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 1432000 then 0 else
      if 1442000 ≤ completePrimeRungs[k.val]! then ((500367372,719001000735818),719) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock143) = completePrimeBlockValues143[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock143_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock143 = completePrimeBlockValues143[k.val]! := by
  rw [primeSummary_clip completePrimeBlock143_range,completePrimeBlock143_full_summary]
  exact completePrimeBlock143_clipped_summaries k

def completePrimeBlockValues144 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((484448907,701000968898870),701), ((484448907,701000968898870),701), ((484448907,701000968898870),701), ((484448907,701000968898870),701)]

theorem completePrimeBlock144_range : ∀ p ∈ coprimePrimeBlock144, 1442000 < p ∧ p ≤ 1452000 := by decide +kernel

theorem completePrimeBlock144_full_summary :
    primeSummary 1000000000000 1452000 coprimePrimeBlock144 = ((484448907,701000968898870),701) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock144_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 1442000 then 0 else
      if 1452000 ≤ completePrimeRungs[k.val]! then ((484448907,701000968898870),701) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock144) = completePrimeBlockValues144[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock144_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock144 = completePrimeBlockValues144[k.val]! := by
  rw [primeSummary_clip completePrimeBlock144_range,completePrimeBlock144_full_summary]
  exact completePrimeBlock144_clipped_summaries k

def completePrimeBlockValues145 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((490053033,714000980107150),714), ((490053033,714000980107150),714), ((490053033,714000980107150),714), ((490053033,714000980107150),714)]

theorem completePrimeBlock145_range : ∀ p ∈ coprimePrimeBlock145, 1452000 < p ∧ p ≤ 1462000 := by decide +kernel

theorem completePrimeBlock145_full_summary :
    primeSummary 1000000000000 1462000 coprimePrimeBlock145 = ((490053033,714000980107150),714) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock145_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 1452000 then 0 else
      if 1462000 ≤ completePrimeRungs[k.val]! then ((490053033,714000980107150),714) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock145) = completePrimeBlockValues145[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock145_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock145 = completePrimeBlockValues145[k.val]! := by
  rw [primeSummary_clip completePrimeBlock145_range,completePrimeBlock145_full_summary]
  exact completePrimeBlock145_clipped_summaries k

def completePrimeBlockValues146 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((474463570,696000948928205),696), ((474463570,696000948928205),696), ((474463570,696000948928205),696), ((474463570,696000948928205),696)]

theorem completePrimeBlock146_range : ∀ p ∈ coprimePrimeBlock146, 1462000 < p ∧ p ≤ 1472000 := by decide +kernel

theorem completePrimeBlock146_full_summary :
    primeSummary 1000000000000 1472000 coprimePrimeBlock146 = ((474463570,696000948928205),696) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock146_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 1462000 then 0 else
      if 1472000 ≤ completePrimeRungs[k.val]! then ((474463570,696000948928205),696) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock146) = completePrimeBlockValues146[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock146_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock146 = completePrimeBlockValues146[k.val]! := by
  rw [primeSummary_clip completePrimeBlock146_range,completePrimeBlock146_full_summary]
  exact completePrimeBlock146_clipped_summaries k

def completePrimeBlockValues147 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((482048216,712000964097492),712), ((482048216,712000964097492),712), ((482048216,712000964097492),712), ((482048216,712000964097492),712)]

theorem completePrimeBlock147_range : ∀ p ∈ coprimePrimeBlock147, 1472000 < p ∧ p ≤ 1482000 := by decide +kernel

theorem completePrimeBlock147_full_summary :
    primeSummary 1000000000000 1482000 coprimePrimeBlock147 = ((482048216,712000964097492),712) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock147_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 1472000 then 0 else
      if 1482000 ≤ completePrimeRungs[k.val]! then ((482048216,712000964097492),712) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock147) = completePrimeBlockValues147[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock147_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock147 = completePrimeBlockValues147[k.val]! := by
  rw [primeSummary_clip completePrimeBlock147_range,completePrimeBlock147_full_summary]
  exact completePrimeBlock147_clipped_summaries k

def completePrimeBlockValues148 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((479475014,713000958951094),713), ((479475014,713000958951094),713), ((479475014,713000958951094),713), ((479475014,713000958951094),713)]

theorem completePrimeBlock148_range : ∀ p ∈ coprimePrimeBlock148, 1482000 < p ∧ p ≤ 1492000 := by decide +kernel

theorem completePrimeBlock148_full_summary :
    primeSummary 1000000000000 1492000 coprimePrimeBlock148 = ((479475014,713000958951094),713) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock148_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 1482000 then 0 else
      if 1492000 ≤ completePrimeRungs[k.val]! then ((479475014,713000958951094),713) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock148) = completePrimeBlockValues148[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock148_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock148 = completePrimeBlockValues148[k.val]! := by
  rw [primeSummary_clip completePrimeBlock148_range,completePrimeBlock148_full_summary]
  exact completePrimeBlock148_clipped_summaries k

def completePrimeBlockValues149 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((469616093,703000939233227),703), ((469616093,703000939233227),703), ((469616093,703000939233227),703), ((469616093,703000939233227),703)]

theorem completePrimeBlock149_range : ∀ p ∈ coprimePrimeBlock149, 1492000 < p ∧ p ≤ 1502000 := by decide +kernel

theorem completePrimeBlock149_full_summary :
    primeSummary 1000000000000 1502000 coprimePrimeBlock149 = ((469616093,703000939233227),703) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock149_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 1492000 then 0 else
      if 1502000 ≤ completePrimeRungs[k.val]! then ((469616093,703000939233227),703) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock149) = completePrimeBlockValues149[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock149_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock149 = completePrimeBlockValues149[k.val]! := by
  rw [primeSummary_clip completePrimeBlock149_range,completePrimeBlock149_full_summary]
  exact completePrimeBlock149_clipped_summaries k

def completePrimeGroupBlockValues14 : Array (Array ((ℕ × ℕ) × ℕ)) := #[completePrimeBlockValues140, completePrimeBlockValues141, completePrimeBlockValues142, completePrimeBlockValues143, completePrimeBlockValues144, completePrimeBlockValues145, completePrimeBlockValues146, completePrimeBlockValues147, completePrimeBlockValues148, completePrimeBlockValues149]
def completePrimeGroupValues14 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((4856707526,7050009713425691),7050), ((4856707526,7050009713425691),7050), ((4856707526,7050009713425691),7050), ((4856707526,7050009713425691),7050)]

theorem completePrimeGroup14_summary_arithmetic : ∀ k : Fin 15,
    ((List.range 10).map (fun i => completePrimeGroupBlockValues14[i]![k.val]!)).sum =
      completePrimeGroupValues14[k.val]! := by decide +kernel

theorem completePrimeGroup14_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeGroupList14 = completePrimeGroupValues14[k.val]! := by
  have h : ∀ i : Fin 10,
      primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeGroupBlocks14[i.val]! =
        completePrimeGroupBlockValues14[i.val]![k.val]! := by
    exact (Fin.cases (completePrimeBlock140_summaries k) (Fin.cases (completePrimeBlock141_summaries k) (Fin.cases (completePrimeBlock142_summaries k) (Fin.cases (completePrimeBlock143_summaries k) (Fin.cases (completePrimeBlock144_summaries k) (Fin.cases (completePrimeBlock145_summaries k) (Fin.cases (completePrimeBlock146_summaries k) (Fin.cases (completePrimeBlock147_summaries k) (Fin.cases (completePrimeBlock148_summaries k) (Fin.cases (completePrimeBlock149_summaries k) (fun i => Fin.elim0 i)))))))))))
  unfold coprimePrimeGroupList14
  rw [primeSummary_flatMap]
  trans ((List.range 10).map (fun i => completePrimeGroupBlockValues14[i]![k.val]!)).sum
  · congr 1
    apply List.map_congr_left
    intro i hi
    exact h ⟨i,List.mem_range.mp hi⟩
  · exact completePrimeGroup14_summary_arithmetic k

end BrunTitchmarsh
