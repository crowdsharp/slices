import BrunTitchmarsh.CompletePrimeSummaryData
import BrunTitchmarsh.CoprimePrimeGroup6

set_option Elab.async false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
namespace BrunTitchmarsh

attribute [local irreducible] primeSummary

def completePrimeBlockValues60 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((1248865968,758002497733049),758), ((1248865968,758002497733049),758), ((1248865968,758002497733049),758), ((1248865968,758002497733049),758), ((1248865968,758002497733049),758), ((1248865968,758002497733049),758), ((1248865968,758002497733049),758), ((1248865968,758002497733049),758)]

theorem completePrimeBlock60_range : ∀ p ∈ coprimePrimeBlock60, 602000 < p ∧ p ≤ 612000 := by decide +kernel

theorem completePrimeBlock60_full_summary :
    primeSummary 1000000000000 612000 coprimePrimeBlock60 = ((1248865968,758002497733049),758) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock60_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 602000 then 0 else
      if 612000 ≤ completePrimeRungs[k.val]! then ((1248865968,758002497733049),758) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock60) = completePrimeBlockValues60[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock60_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock60 = completePrimeBlockValues60[k.val]! := by
  rw [primeSummary_clip completePrimeBlock60_range,completePrimeBlock60_full_summary]
  exact completePrimeBlock60_clipped_summaries k

def completePrimeBlockValues61 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((1222184539,754002444370210),754), ((1222184539,754002444370210),754), ((1222184539,754002444370210),754), ((1222184539,754002444370210),754), ((1222184539,754002444370210),754), ((1222184539,754002444370210),754), ((1222184539,754002444370210),754), ((1222184539,754002444370210),754)]

theorem completePrimeBlock61_range : ∀ p ∈ coprimePrimeBlock61, 612000 < p ∧ p ≤ 622000 := by decide +kernel

theorem completePrimeBlock61_full_summary :
    primeSummary 1000000000000 622000 coprimePrimeBlock61 = ((1222184539,754002444370210),754) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock61_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 612000 then 0 else
      if 622000 ≤ completePrimeRungs[k.val]! then ((1222184539,754002444370210),754) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock61) = completePrimeBlockValues61[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock61_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock61 = completePrimeBlockValues61[k.val]! := by
  rw [primeSummary_clip completePrimeBlock61_range,completePrimeBlock61_full_summary]
  exact completePrimeBlock61_clipped_summaries k

def completePrimeBlockValues62 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((1164284110,730002328569287),730), ((1164284110,730002328569287),730), ((1164284110,730002328569287),730), ((1164284110,730002328569287),730), ((1164284110,730002328569287),730), ((1164284110,730002328569287),730), ((1164284110,730002328569287),730), ((1164284110,730002328569287),730)]

theorem completePrimeBlock62_range : ∀ p ∈ coprimePrimeBlock62, 622000 < p ∧ p ≤ 632000 := by decide +kernel

theorem completePrimeBlock62_full_summary :
    primeSummary 1000000000000 632000 coprimePrimeBlock62 = ((1164284110,730002328569287),730) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock62_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 622000 then 0 else
      if 632000 ≤ completePrimeRungs[k.val]! then ((1164284110,730002328569287),730) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock62) = completePrimeBlockValues62[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock62_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock62 = completePrimeBlockValues62[k.val]! := by
  rw [primeSummary_clip completePrimeBlock62_range,completePrimeBlock62_full_summary]
  exact completePrimeBlock62_clipped_summaries k

def completePrimeBlockValues63 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((1150860961,733002301723037),733), ((1150860961,733002301723037),733), ((1150860961,733002301723037),733), ((1150860961,733002301723037),733), ((1150860961,733002301723037),733), ((1150860961,733002301723037),733), ((1150860961,733002301723037),733), ((1150860961,733002301723037),733)]

theorem completePrimeBlock63_range : ∀ p ∈ coprimePrimeBlock63, 632000 < p ∧ p ≤ 642000 := by decide +kernel

theorem completePrimeBlock63_full_summary :
    primeSummary 1000000000000 642000 coprimePrimeBlock63 = ((1150860961,733002301723037),733) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock63_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 632000 then 0 else
      if 642000 ≤ completePrimeRungs[k.val]! then ((1150860961,733002301723037),733) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock63) = completePrimeBlockValues63[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock63_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock63 = completePrimeBlockValues63[k.val]! := by
  rw [primeSummary_clip completePrimeBlock63_range,completePrimeBlock63_full_summary]
  exact completePrimeBlock63_clipped_summaries k

def completePrimeBlockValues64 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((942611785,609001885224479),609), ((1149968342,744002299937802),744), ((1149968342,744002299937802),744), ((1149968342,744002299937802),744), ((1149968342,744002299937802),744), ((1149968342,744002299937802),744), ((1149968342,744002299937802),744), ((1149968342,744002299937802),744)]

theorem completePrimeBlock64_range : ∀ p ∈ coprimePrimeBlock64, 642000 < p ∧ p ≤ 652000 := by decide +kernel

theorem completePrimeBlock64_full_summary :
    primeSummary 1000000000000 652000 coprimePrimeBlock64 = ((1149968342,744002299937802),744) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock64_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 642000 then 0 else
      if 652000 ≤ completePrimeRungs[k.val]! then ((1149968342,744002299937802),744) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock64) = completePrimeBlockValues64[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock64_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock64 = completePrimeBlockValues64[k.val]! := by
  rw [primeSummary_clip completePrimeBlock64_range,completePrimeBlock64_full_summary]
  exact completePrimeBlock64_clipped_summaries k

def completePrimeBlockValues65 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((1143143269,751002286287669),751), ((1143143269,751002286287669),751), ((1143143269,751002286287669),751), ((1143143269,751002286287669),751), ((1143143269,751002286287669),751), ((1143143269,751002286287669),751), ((1143143269,751002286287669),751)]

theorem completePrimeBlock65_range : ∀ p ∈ coprimePrimeBlock65, 652000 < p ∧ p ≤ 662000 := by decide +kernel

theorem completePrimeBlock65_full_summary :
    primeSummary 1000000000000 662000 coprimePrimeBlock65 = ((1143143269,751002286287669),751) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock65_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 652000 then 0 else
      if 662000 ≤ completePrimeRungs[k.val]! then ((1143143269,751002286287669),751) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock65) = completePrimeBlockValues65[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock65_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock65 = completePrimeBlockValues65[k.val]! := by
  rw [primeSummary_clip completePrimeBlock65_range,completePrimeBlock65_full_summary]
  exact completePrimeBlock65_clipped_summaries k

def completePrimeBlockValues66 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((1114003962,743002228009020),743), ((1114003962,743002228009020),743), ((1114003962,743002228009020),743), ((1114003962,743002228009020),743), ((1114003962,743002228009020),743), ((1114003962,743002228009020),743), ((1114003962,743002228009020),743)]

theorem completePrimeBlock66_range : ∀ p ∈ coprimePrimeBlock66, 662000 < p ∧ p ≤ 672000 := by decide +kernel

theorem completePrimeBlock66_full_summary :
    primeSummary 1000000000000 672000 coprimePrimeBlock66 = ((1114003962,743002228009020),743) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock66_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 662000 then 0 else
      if 672000 ≤ completePrimeRungs[k.val]! then ((1114003962,743002228009020),743) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock66) = completePrimeBlockValues66[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock66_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock66 = completePrimeBlockValues66[k.val]! := by
  rw [primeSummary_clip completePrimeBlock66_range,completePrimeBlock66_full_summary]
  exact completePrimeBlock66_clipped_summaries k

def completePrimeBlockValues67 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((1116639506,756002233280156),756), ((1116639506,756002233280156),756), ((1116639506,756002233280156),756), ((1116639506,756002233280156),756), ((1116639506,756002233280156),756), ((1116639506,756002233280156),756), ((1116639506,756002233280156),756)]

theorem completePrimeBlock67_range : ∀ p ∈ coprimePrimeBlock67, 672000 < p ∧ p ≤ 682000 := by decide +kernel

theorem completePrimeBlock67_full_summary :
    primeSummary 1000000000000 682000 coprimePrimeBlock67 = ((1116639506,756002233280156),756) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock67_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 672000 then 0 else
      if 682000 ≤ completePrimeRungs[k.val]! then ((1116639506,756002233280156),756) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock67) = completePrimeBlockValues67[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock67_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock67 = completePrimeBlockValues67[k.val]! := by
  rw [primeSummary_clip completePrimeBlock67_range,completePrimeBlock67_full_summary]
  exact completePrimeBlock67_clipped_summaries k

def completePrimeBlockValues68 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((1074222298,738002148445728),738), ((1074222298,738002148445728),738), ((1074222298,738002148445728),738), ((1074222298,738002148445728),738), ((1074222298,738002148445728),738), ((1074222298,738002148445728),738), ((1074222298,738002148445728),738)]

theorem completePrimeBlock68_range : ∀ p ∈ coprimePrimeBlock68, 682000 < p ∧ p ≤ 692000 := by decide +kernel

theorem completePrimeBlock68_full_summary :
    primeSummary 1000000000000 692000 coprimePrimeBlock68 = ((1074222298,738002148445728),738) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock68_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 682000 then 0 else
      if 692000 ≤ completePrimeRungs[k.val]! then ((1074222298,738002148445728),738) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock68) = completePrimeBlockValues68[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock68_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock68 = completePrimeBlockValues68[k.val]! := by
  rw [primeSummary_clip completePrimeBlock68_range,completePrimeBlock68_full_summary]
  exact completePrimeBlock68_clipped_summaries k

def completePrimeBlockValues69 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((1054656382,735002109313858),735), ((1054656382,735002109313858),735), ((1054656382,735002109313858),735), ((1054656382,735002109313858),735), ((1054656382,735002109313858),735), ((1054656382,735002109313858),735), ((1054656382,735002109313858),735)]

theorem completePrimeBlock69_range : ∀ p ∈ coprimePrimeBlock69, 692000 < p ∧ p ≤ 702000 := by decide +kernel

theorem completePrimeBlock69_full_summary :
    primeSummary 1000000000000 702000 coprimePrimeBlock69 = ((1054656382,735002109313858),735) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock69_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 692000 then 0 else
      if 702000 ≤ completePrimeRungs[k.val]! then ((1054656382,735002109313858),735) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock69) = completePrimeBlockValues69[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock69_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock69 = completePrimeBlockValues69[k.val]! := by
  rw [primeSummary_clip completePrimeBlock69_range,completePrimeBlock69_full_summary]
  exact completePrimeBlock69_clipped_summaries k

def completePrimeGroupBlockValues6 : Array (Array ((ℕ × ℕ) × ℕ)) := #[completePrimeBlockValues60, completePrimeBlockValues61, completePrimeBlockValues62, completePrimeBlockValues63, completePrimeBlockValues64, completePrimeBlockValues65, completePrimeBlockValues66, completePrimeBlockValues67, completePrimeBlockValues68, completePrimeBlockValues69]
def completePrimeGroupValues6 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((5728807363,3584011457620062),3584), ((11438829337,7442022877669816),7442), ((11438829337,7442022877669816),7442), ((11438829337,7442022877669816),7442), ((11438829337,7442022877669816),7442), ((11438829337,7442022877669816),7442), ((11438829337,7442022877669816),7442), ((11438829337,7442022877669816),7442)]

theorem completePrimeGroup6_summary_arithmetic : ∀ k : Fin 15,
    ((List.range 10).map (fun i => completePrimeGroupBlockValues6[i]![k.val]!)).sum =
      completePrimeGroupValues6[k.val]! := by decide +kernel

theorem completePrimeGroup6_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeGroupList6 = completePrimeGroupValues6[k.val]! := by
  have h : ∀ i : Fin 10,
      primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeGroupBlocks6[i.val]! =
        completePrimeGroupBlockValues6[i.val]![k.val]! := by
    exact (Fin.cases (completePrimeBlock60_summaries k) (Fin.cases (completePrimeBlock61_summaries k) (Fin.cases (completePrimeBlock62_summaries k) (Fin.cases (completePrimeBlock63_summaries k) (Fin.cases (completePrimeBlock64_summaries k) (Fin.cases (completePrimeBlock65_summaries k) (Fin.cases (completePrimeBlock66_summaries k) (Fin.cases (completePrimeBlock67_summaries k) (Fin.cases (completePrimeBlock68_summaries k) (Fin.cases (completePrimeBlock69_summaries k) (fun i => Fin.elim0 i)))))))))))
  unfold coprimePrimeGroupList6
  rw [primeSummary_flatMap]
  trans ((List.range 10).map (fun i => completePrimeGroupBlockValues6[i]![k.val]!)).sum
  · congr 1
    apply List.map_congr_left
    intro i hi
    exact h ⟨i,List.mem_range.mp hi⟩
  · exact completePrimeGroup6_summary_arithmetic k

end BrunTitchmarsh
