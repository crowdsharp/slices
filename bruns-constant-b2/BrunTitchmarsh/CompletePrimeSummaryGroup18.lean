import BrunTitchmarsh.CompletePrimeSummaryData
import BrunTitchmarsh.CoprimePrimeGroup18

set_option Elab.async false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
namespace BrunTitchmarsh

attribute [local irreducible] primeSummary

def completePrimeBlockValues180 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((387925688,701000775852423),701), ((387925688,701000775852423),701), ((387925688,701000775852423),701)]

theorem completePrimeBlock180_range : ∀ p ∈ coprimePrimeBlock180, 1802000 < p ∧ p ≤ 1812000 := by decide +kernel

theorem completePrimeBlock180_full_summary :
    primeSummary 1000000000000 1812000 coprimePrimeBlock180 = ((387925688,701000775852423),701) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock180_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 1802000 then 0 else
      if 1812000 ≤ completePrimeRungs[k.val]! then ((387925688,701000775852423),701) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock180) = completePrimeBlockValues180[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock180_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock180 = completePrimeBlockValues180[k.val]! := by
  rw [primeSummary_clip completePrimeBlock180_range,completePrimeBlock180_full_summary]
  exact completePrimeBlock180_clipped_summaries k

def completePrimeBlockValues181 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((372044867,676000744090752),676), ((372044867,676000744090752),676), ((372044867,676000744090752),676)]

theorem completePrimeBlock181_range : ∀ p ∈ coprimePrimeBlock181, 1812000 < p ∧ p ≤ 1822000 := by decide +kernel

theorem completePrimeBlock181_full_summary :
    primeSummary 1000000000000 1822000 coprimePrimeBlock181 = ((372044867,676000744090752),676) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock181_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 1812000 then 0 else
      if 1822000 ≤ completePrimeRungs[k.val]! then ((372044867,676000744090752),676) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock181) = completePrimeBlockValues181[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock181_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock181 = completePrimeBlockValues181[k.val]! := by
  rw [primeSummary_clip completePrimeBlock181_range,completePrimeBlock181_full_summary]
  exact completePrimeBlock181_clipped_summaries k

def completePrimeBlockValues182 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((397920999,727000795843090),727), ((397920999,727000795843090),727), ((397920999,727000795843090),727)]

theorem completePrimeBlock182_range : ∀ p ∈ coprimePrimeBlock182, 1822000 < p ∧ p ≤ 1832000 := by decide +kernel

theorem completePrimeBlock182_full_summary :
    primeSummary 1000000000000 1832000 coprimePrimeBlock182 = ((397920999,727000795843090),727) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock182_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 1822000 then 0 else
      if 1832000 ≤ completePrimeRungs[k.val]! then ((397920999,727000795843090),727) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock182) = completePrimeBlockValues182[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock182_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock182 = completePrimeBlockValues182[k.val]! := by
  rw [primeSummary_clip completePrimeBlock182_range,completePrimeBlock182_full_summary]
  exact completePrimeBlock182_clipped_summaries k

def completePrimeBlockValues183 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((358196964,658000716394904),658), ((358196964,658000716394904),658), ((358196964,658000716394904),658)]

theorem completePrimeBlock183_range : ∀ p ∈ coprimePrimeBlock183, 1832000 < p ∧ p ≤ 1842000 := by decide +kernel

theorem completePrimeBlock183_full_summary :
    primeSummary 1000000000000 1842000 coprimePrimeBlock183 = ((358196964,658000716394904),658) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock183_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 1832000 then 0 else
      if 1842000 ≤ completePrimeRungs[k.val]! then ((358196964,658000716394904),658) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock183) = completePrimeBlockValues183[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock183_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock183 = completePrimeBlockValues183[k.val]! := by
  rw [primeSummary_clip completePrimeBlock183_range,completePrimeBlock183_full_summary]
  exact completePrimeBlock183_clipped_summaries k

def completePrimeBlockValues184 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((383336325,708000766673708),708), ((383336325,708000766673708),708), ((383336325,708000766673708),708)]

theorem completePrimeBlock184_range : ∀ p ∈ coprimePrimeBlock184, 1842000 < p ∧ p ≤ 1852000 := by decide +kernel

theorem completePrimeBlock184_full_summary :
    primeSummary 1000000000000 1852000 coprimePrimeBlock184 = ((383336325,708000766673708),708) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock184_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 1842000 then 0 else
      if 1852000 ≤ completePrimeRungs[k.val]! then ((383336325,708000766673708),708) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock184) = completePrimeBlockValues184[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock184_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock184 = completePrimeBlockValues184[k.val]! := by
  rw [primeSummary_clip completePrimeBlock184_range,completePrimeBlock184_full_summary]
  exact completePrimeBlock184_clipped_summaries k

def completePrimeBlockValues185 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((381266997,708000762535055),708), ((381266997,708000762535055),708), ((381266997,708000762535055),708)]

theorem completePrimeBlock185_range : ∀ p ∈ coprimePrimeBlock185, 1852000 < p ∧ p ≤ 1862000 := by decide +kernel

theorem completePrimeBlock185_full_summary :
    primeSummary 1000000000000 1862000 coprimePrimeBlock185 = ((381266997,708000762535055),708) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock185_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 1852000 then 0 else
      if 1862000 ≤ completePrimeRungs[k.val]! then ((381266997,708000762535055),708) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock185) = completePrimeBlockValues185[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock185_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock185 = completePrimeBlockValues185[k.val]! := by
  rw [primeSummary_clip completePrimeBlock185_range,completePrimeBlock185_full_summary]
  exact completePrimeBlock185_clipped_summaries k

def completePrimeBlockValues186 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((377617491,705000755236072),705), ((377617491,705000755236072),705), ((377617491,705000755236072),705)]

theorem completePrimeBlock186_range : ∀ p ∈ coprimePrimeBlock186, 1862000 < p ∧ p ≤ 1872000 := by decide +kernel

theorem completePrimeBlock186_full_summary :
    primeSummary 1000000000000 1872000 coprimePrimeBlock186 = ((377617491,705000755236072),705) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock186_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 1862000 then 0 else
      if 1872000 ≤ completePrimeRungs[k.val]! then ((377617491,705000755236072),705) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock186) = completePrimeBlockValues186[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock186_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock186 = completePrimeBlockValues186[k.val]! := by
  rw [primeSummary_clip completePrimeBlock186_range,completePrimeBlock186_full_summary]
  exact completePrimeBlock186_clipped_summaries k

def completePrimeBlockValues187 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((369725277,694000739451574),694), ((369725277,694000739451574),694), ((369725277,694000739451574),694)]

theorem completePrimeBlock187_range : ∀ p ∈ coprimePrimeBlock187, 1872000 < p ∧ p ≤ 1882000 := by decide +kernel

theorem completePrimeBlock187_full_summary :
    primeSummary 1000000000000 1882000 coprimePrimeBlock187 = ((369725277,694000739451574),694) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock187_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 1872000 then 0 else
      if 1882000 ≤ completePrimeRungs[k.val]! then ((369725277,694000739451574),694) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock187) = completePrimeBlockValues187[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock187_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock187 = completePrimeBlockValues187[k.val]! := by
  rw [primeSummary_clip completePrimeBlock187_range,completePrimeBlock187_full_summary]
  exact completePrimeBlock187_clipped_summaries k

def completePrimeBlockValues188 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((368297309,695000736595664),695), ((368297309,695000736595664),695), ((368297309,695000736595664),695)]

theorem completePrimeBlock188_range : ∀ p ∈ coprimePrimeBlock188, 1882000 < p ∧ p ≤ 1892000 := by decide +kernel

theorem completePrimeBlock188_full_summary :
    primeSummary 1000000000000 1892000 coprimePrimeBlock188 = ((368297309,695000736595664),695) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock188_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 1882000 then 0 else
      if 1892000 ≤ completePrimeRungs[k.val]! then ((368297309,695000736595664),695) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock188) = completePrimeBlockValues188[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock188_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock188 = completePrimeBlockValues188[k.val]! := by
  rw [primeSummary_clip completePrimeBlock188_range,completePrimeBlock188_full_summary]
  exact completePrimeBlock188_clipped_summaries k

def completePrimeBlockValues189 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((357422599,678000714846224),678), ((357422599,678000714846224),678), ((357422599,678000714846224),678)]

theorem completePrimeBlock189_range : ∀ p ∈ coprimePrimeBlock189, 1892000 < p ∧ p ≤ 1902000 := by decide +kernel

theorem completePrimeBlock189_full_summary :
    primeSummary 1000000000000 1902000 coprimePrimeBlock189 = ((357422599,678000714846224),678) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock189_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 1892000 then 0 else
      if 1902000 ≤ completePrimeRungs[k.val]! then ((357422599,678000714846224),678) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock189) = completePrimeBlockValues189[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock189_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock189 = completePrimeBlockValues189[k.val]! := by
  rw [primeSummary_clip completePrimeBlock189_range,completePrimeBlock189_full_summary]
  exact completePrimeBlock189_clipped_summaries k

def completePrimeGroupBlockValues18 : Array (Array ((ℕ × ℕ) × ℕ)) := #[completePrimeBlockValues180, completePrimeBlockValues181, completePrimeBlockValues182, completePrimeBlockValues183, completePrimeBlockValues184, completePrimeBlockValues185, completePrimeBlockValues186, completePrimeBlockValues187, completePrimeBlockValues188, completePrimeBlockValues189]
def completePrimeGroupValues18 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((3753754516,6950007507519466),6950), ((3753754516,6950007507519466),6950), ((3753754516,6950007507519466),6950)]

theorem completePrimeGroup18_summary_arithmetic : ∀ k : Fin 15,
    ((List.range 10).map (fun i => completePrimeGroupBlockValues18[i]![k.val]!)).sum =
      completePrimeGroupValues18[k.val]! := by decide +kernel

theorem completePrimeGroup18_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeGroupList18 = completePrimeGroupValues18[k.val]! := by
  have h : ∀ i : Fin 10,
      primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeGroupBlocks18[i.val]! =
        completePrimeGroupBlockValues18[i.val]![k.val]! := by
    exact (Fin.cases (completePrimeBlock180_summaries k) (Fin.cases (completePrimeBlock181_summaries k) (Fin.cases (completePrimeBlock182_summaries k) (Fin.cases (completePrimeBlock183_summaries k) (Fin.cases (completePrimeBlock184_summaries k) (Fin.cases (completePrimeBlock185_summaries k) (Fin.cases (completePrimeBlock186_summaries k) (Fin.cases (completePrimeBlock187_summaries k) (Fin.cases (completePrimeBlock188_summaries k) (Fin.cases (completePrimeBlock189_summaries k) (fun i => Fin.elim0 i)))))))))))
  unfold coprimePrimeGroupList18
  rw [primeSummary_flatMap]
  trans ((List.range 10).map (fun i => completePrimeGroupBlockValues18[i]![k.val]!)).sum
  · congr 1
    apply List.map_congr_left
    intro i hi
    exact h ⟨i,List.mem_range.mp hi⟩
  · exact completePrimeGroup18_summary_arithmetic k

end BrunTitchmarsh
