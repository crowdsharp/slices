import BrunTitchmarsh.CompletePrimeSummaryData
import BrunTitchmarsh.CoprimePrimeGroup3

set_option Elab.async false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
namespace BrunTitchmarsh

attribute [local irreducible] primeSummary

def completePrimeBlockValues30 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((2551400775,783005102802721),783), ((2551400775,783005102802721),783), ((2551400775,783005102802721),783), ((2551400775,783005102802721),783), ((2551400775,783005102802721),783), ((2551400775,783005102802721),783), ((2551400775,783005102802721),783), ((2551400775,783005102802721),783), ((2551400775,783005102802721),783), ((2551400775,783005102802721),783), ((2551400775,783005102802721),783)]

theorem completePrimeBlock30_range : ∀ p ∈ coprimePrimeBlock30, 302000 < p ∧ p ≤ 312000 := by decide +kernel

theorem completePrimeBlock30_full_summary :
    primeSummary 1000000000000 312000 coprimePrimeBlock30 = ((2551400775,783005102802721),783) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock30_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 302000 then 0 else
      if 312000 ≤ completePrimeRungs[k.val]! then ((2551400775,783005102802721),783) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock30) = completePrimeBlockValues30[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock30_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock30 = completePrimeBlockValues30[k.val]! := by
  rw [primeSummary_clip completePrimeBlock30_range,completePrimeBlock30_full_summary]
  exact completePrimeBlock30_clipped_summaries k

def completePrimeBlockValues31 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((2088682565,660004177366134),660), ((2584048899,819005168099036),819), ((2584048899,819005168099036),819), ((2584048899,819005168099036),819), ((2584048899,819005168099036),819), ((2584048899,819005168099036),819), ((2584048899,819005168099036),819), ((2584048899,819005168099036),819), ((2584048899,819005168099036),819), ((2584048899,819005168099036),819), ((2584048899,819005168099036),819)]

theorem completePrimeBlock31_range : ∀ p ∈ coprimePrimeBlock31, 312000 < p ∧ p ≤ 322000 := by decide +kernel

theorem completePrimeBlock31_full_summary :
    primeSummary 1000000000000 322000 coprimePrimeBlock31 = ((2584048899,819005168099036),819) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock31_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 312000 then 0 else
      if 322000 ≤ completePrimeRungs[k.val]! then ((2584048899,819005168099036),819) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock31) = completePrimeBlockValues31[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock31_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock31 = completePrimeBlockValues31[k.val]! := by
  rw [primeSummary_clip completePrimeBlock31_range,completePrimeBlock31_full_summary]
  exact completePrimeBlock31_clipped_summaries k

def completePrimeBlockValues32 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((2443514757,799004887030707),799), ((2443514757,799004887030707),799), ((2443514757,799004887030707),799), ((2443514757,799004887030707),799), ((2443514757,799004887030707),799), ((2443514757,799004887030707),799), ((2443514757,799004887030707),799), ((2443514757,799004887030707),799), ((2443514757,799004887030707),799), ((2443514757,799004887030707),799)]

theorem completePrimeBlock32_range : ∀ p ∈ coprimePrimeBlock32, 322000 < p ∧ p ≤ 332000 := by decide +kernel

theorem completePrimeBlock32_full_summary :
    primeSummary 1000000000000 332000 coprimePrimeBlock32 = ((2443514757,799004887030707),799) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock32_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 322000 then 0 else
      if 332000 ≤ completePrimeRungs[k.val]! then ((2443514757,799004887030707),799) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock32) = completePrimeBlockValues32[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock32_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock32 = completePrimeBlockValues32[k.val]! := by
  rw [primeSummary_clip completePrimeBlock32_range,completePrimeBlock32_full_summary]
  exact completePrimeBlock32_clipped_summaries k

def completePrimeBlockValues33 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((2305749539,777004611500265),777), ((2305749539,777004611500265),777), ((2305749539,777004611500265),777), ((2305749539,777004611500265),777), ((2305749539,777004611500265),777), ((2305749539,777004611500265),777), ((2305749539,777004611500265),777), ((2305749539,777004611500265),777), ((2305749539,777004611500265),777), ((2305749539,777004611500265),777)]

theorem completePrimeBlock33_range : ∀ p ∈ coprimePrimeBlock33, 332000 < p ∧ p ≤ 342000 := by decide +kernel

theorem completePrimeBlock33_full_summary :
    primeSummary 1000000000000 342000 coprimePrimeBlock33 = ((2305749539,777004611500265),777) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock33_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 332000 then 0 else
      if 342000 ≤ completePrimeRungs[k.val]! then ((2305749539,777004611500265),777) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock33) = completePrimeBlockValues33[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock33_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock33 = completePrimeBlockValues33[k.val]! := by
  rw [primeSummary_clip completePrimeBlock33_range,completePrimeBlock33_full_summary]
  exact completePrimeBlock33_clipped_summaries k

def completePrimeBlockValues34 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((2273898452,789004547798099),789), ((2273898452,789004547798099),789), ((2273898452,789004547798099),789), ((2273898452,789004547798099),789), ((2273898452,789004547798099),789), ((2273898452,789004547798099),789), ((2273898452,789004547798099),789), ((2273898452,789004547798099),789), ((2273898452,789004547798099),789), ((2273898452,789004547798099),789)]

theorem completePrimeBlock34_range : ∀ p ∈ coprimePrimeBlock34, 342000 < p ∧ p ≤ 352000 := by decide +kernel

theorem completePrimeBlock34_full_summary :
    primeSummary 1000000000000 352000 coprimePrimeBlock34 = ((2273898452,789004547798099),789) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock34_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 342000 then 0 else
      if 352000 ≤ completePrimeRungs[k.val]! then ((2273898452,789004547798099),789) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock34) = completePrimeBlockValues34[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock34_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock34 = completePrimeBlockValues34[k.val]! := by
  rw [primeSummary_clip completePrimeBlock34_range,completePrimeBlock34_full_summary]
  exact completePrimeBlock34_clipped_summaries k

def completePrimeBlockValues35 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((2163142278,772004326285705),772), ((2163142278,772004326285705),772), ((2163142278,772004326285705),772), ((2163142278,772004326285705),772), ((2163142278,772004326285705),772), ((2163142278,772004326285705),772), ((2163142278,772004326285705),772), ((2163142278,772004326285705),772), ((2163142278,772004326285705),772), ((2163142278,772004326285705),772)]

theorem completePrimeBlock35_range : ∀ p ∈ coprimePrimeBlock35, 352000 < p ∧ p ≤ 362000 := by decide +kernel

theorem completePrimeBlock35_full_summary :
    primeSummary 1000000000000 362000 coprimePrimeBlock35 = ((2163142278,772004326285705),772) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock35_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 352000 then 0 else
      if 362000 ≤ completePrimeRungs[k.val]! then ((2163142278,772004326285705),772) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock35) = completePrimeBlockValues35[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock35_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock35 = completePrimeBlockValues35[k.val]! := by
  rw [primeSummary_clip completePrimeBlock35_range,completePrimeBlock35_full_summary]
  exact completePrimeBlock35_clipped_summaries k

def completePrimeBlockValues36 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((2082562730,764004165126583),764), ((2082562730,764004165126583),764), ((2082562730,764004165126583),764), ((2082562730,764004165126583),764), ((2082562730,764004165126583),764), ((2082562730,764004165126583),764), ((2082562730,764004165126583),764), ((2082562730,764004165126583),764), ((2082562730,764004165126583),764), ((2082562730,764004165126583),764)]

theorem completePrimeBlock36_range : ∀ p ∈ coprimePrimeBlock36, 362000 < p ∧ p ≤ 372000 := by decide +kernel

theorem completePrimeBlock36_full_summary :
    primeSummary 1000000000000 372000 coprimePrimeBlock36 = ((2082562730,764004165126583),764) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock36_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 362000 then 0 else
      if 372000 ≤ completePrimeRungs[k.val]! then ((2082562730,764004165126583),764) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock36) = completePrimeBlockValues36[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock36_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock36 = completePrimeBlockValues36[k.val]! := by
  rw [primeSummary_clip completePrimeBlock36_range,completePrimeBlock36_full_summary]
  exact completePrimeBlock36_clipped_summaries k

def completePrimeBlockValues37 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((2069369517,780004138740225),780), ((2069369517,780004138740225),780), ((2069369517,780004138740225),780), ((2069369517,780004138740225),780), ((2069369517,780004138740225),780), ((2069369517,780004138740225),780), ((2069369517,780004138740225),780), ((2069369517,780004138740225),780), ((2069369517,780004138740225),780), ((2069369517,780004138740225),780)]

theorem completePrimeBlock37_range : ∀ p ∈ coprimePrimeBlock37, 372000 < p ∧ p ≤ 382000 := by decide +kernel

theorem completePrimeBlock37_full_summary :
    primeSummary 1000000000000 382000 coprimePrimeBlock37 = ((2069369517,780004138740225),780) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock37_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 372000 then 0 else
      if 382000 ≤ completePrimeRungs[k.val]! then ((2069369517,780004138740225),780) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock37) = completePrimeBlockValues37[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock37_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock37 = completePrimeBlockValues37[k.val]! := by
  rw [primeSummary_clip completePrimeBlock37_range,completePrimeBlock37_full_summary]
  exact completePrimeBlock37_clipped_summaries k

def completePrimeBlockValues38 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((2012895835,779004025792832),779), ((2012895835,779004025792832),779), ((2012895835,779004025792832),779), ((2012895835,779004025792832),779), ((2012895835,779004025792832),779), ((2012895835,779004025792832),779), ((2012895835,779004025792832),779), ((2012895835,779004025792832),779), ((2012895835,779004025792832),779), ((2012895835,779004025792832),779)]

theorem completePrimeBlock38_range : ∀ p ∈ coprimePrimeBlock38, 382000 < p ∧ p ≤ 392000 := by decide +kernel

theorem completePrimeBlock38_full_summary :
    primeSummary 1000000000000 392000 coprimePrimeBlock38 = ((2012895835,779004025792832),779) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock38_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 382000 then 0 else
      if 392000 ≤ completePrimeRungs[k.val]! then ((2012895835,779004025792832),779) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock38) = completePrimeBlockValues38[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock38_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock38 = completePrimeBlockValues38[k.val]! := by
  rw [primeSummary_clip completePrimeBlock38_range,completePrimeBlock38_full_summary]
  exact completePrimeBlock38_clipped_summaries k

def completePrimeBlockValues39 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((1598776278,633003197553514),633), ((1950403263,774003900807697),774), ((1950403263,774003900807697),774), ((1950403263,774003900807697),774), ((1950403263,774003900807697),774), ((1950403263,774003900807697),774), ((1950403263,774003900807697),774), ((1950403263,774003900807697),774), ((1950403263,774003900807697),774), ((1950403263,774003900807697),774)]

theorem completePrimeBlock39_range : ∀ p ∈ coprimePrimeBlock39, 392000 < p ∧ p ≤ 402000 := by decide +kernel

theorem completePrimeBlock39_full_summary :
    primeSummary 1000000000000 402000 coprimePrimeBlock39 = ((1950403263,774003900807697),774) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock39_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 392000 then 0 else
      if 402000 ≤ completePrimeRungs[k.val]! then ((1950403263,774003900807697),774) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock39) = completePrimeBlockValues39[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock39_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock39 = completePrimeBlockValues39[k.val]! := by
  rw [primeSummary_clip completePrimeBlock39_range,completePrimeBlock39_full_summary]
  exact completePrimeBlock39_clipped_summaries k

def completePrimeGroupBlockValues3 : Array (Array ((ℕ × ℕ) × ℕ)) := #[completePrimeBlockValues30, completePrimeBlockValues31, completePrimeBlockValues32, completePrimeBlockValues33, completePrimeBlockValues34, completePrimeBlockValues35, completePrimeBlockValues36, completePrimeBlockValues37, completePrimeBlockValues38, completePrimeBlockValues39]
def completePrimeGroupValues3 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((4640083340,1443009280168855),1443), ((22085359060,7695044170729687),7695), ((22436986045,7836044873983870),7836), ((22436986045,7836044873983870),7836), ((22436986045,7836044873983870),7836), ((22436986045,7836044873983870),7836), ((22436986045,7836044873983870),7836), ((22436986045,7836044873983870),7836), ((22436986045,7836044873983870),7836), ((22436986045,7836044873983870),7836), ((22436986045,7836044873983870),7836)]

theorem completePrimeGroup3_summary_arithmetic : ∀ k : Fin 15,
    ((List.range 10).map (fun i => completePrimeGroupBlockValues3[i]![k.val]!)).sum =
      completePrimeGroupValues3[k.val]! := by decide +kernel

theorem completePrimeGroup3_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeGroupList3 = completePrimeGroupValues3[k.val]! := by
  have h : ∀ i : Fin 10,
      primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeGroupBlocks3[i.val]! =
        completePrimeGroupBlockValues3[i.val]![k.val]! := by
    exact (Fin.cases (completePrimeBlock30_summaries k) (Fin.cases (completePrimeBlock31_summaries k) (Fin.cases (completePrimeBlock32_summaries k) (Fin.cases (completePrimeBlock33_summaries k) (Fin.cases (completePrimeBlock34_summaries k) (Fin.cases (completePrimeBlock35_summaries k) (Fin.cases (completePrimeBlock36_summaries k) (Fin.cases (completePrimeBlock37_summaries k) (Fin.cases (completePrimeBlock38_summaries k) (Fin.cases (completePrimeBlock39_summaries k) (fun i => Fin.elim0 i)))))))))))
  unfold coprimePrimeGroupList3
  rw [primeSummary_flatMap]
  trans ((List.range 10).map (fun i => completePrimeGroupBlockValues3[i]![k.val]!)).sum
  · congr 1
    apply List.map_congr_left
    intro i hi
    exact h ⟨i,List.mem_range.mp hi⟩
  · exact completePrimeGroup3_summary_arithmetic k

end BrunTitchmarsh
