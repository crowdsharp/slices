import BrunTitchmarsh.CompletePrimeSummaryData
import BrunTitchmarsh.CoprimePrimeGroup29

set_option Elab.async false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
namespace BrunTitchmarsh

attribute [local irreducible] primeSummary

def completePrimeBlockValues290 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((231855597,674000463712204),674)]

theorem completePrimeBlock290_range : ∀ p ∈ coprimePrimeBlock290, 2902000 < p ∧ p ≤ 2912000 := by decide +kernel

theorem completePrimeBlock290_full_summary :
    primeSummary 1000000000000 2912000 coprimePrimeBlock290 = ((231855597,674000463712204),674) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock290_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 2902000 then 0 else
      if 2912000 ≤ completePrimeRungs[k.val]! then ((231855597,674000463712204),674) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock290) = completePrimeBlockValues290[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock290_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock290 = completePrimeBlockValues290[k.val]! := by
  rw [primeSummary_clip completePrimeBlock290_range,completePrimeBlock290_full_summary]
  exact completePrimeBlock290_clipped_summaries k

def completePrimeBlockValues291 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((230368775,672000460738560),672)]

theorem completePrimeBlock291_range : ∀ p ∈ coprimePrimeBlock291, 2912000 < p ∧ p ≤ 2922000 := by decide +kernel

theorem completePrimeBlock291_full_summary :
    primeSummary 1000000000000 2922000 coprimePrimeBlock291 = ((230368775,672000460738560),672) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock291_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 2912000 then 0 else
      if 2922000 ≤ completePrimeRungs[k.val]! then ((230368775,672000460738560),672) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock291) = completePrimeBlockValues291[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock291_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock291 = completePrimeBlockValues291[k.val]! := by
  rw [primeSummary_clip completePrimeBlock291_range,completePrimeBlock291_full_summary]
  exact completePrimeBlock291_clipped_summaries k

def completePrimeBlockValues292 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((227199554,665000454400124),665)]

theorem completePrimeBlock292_range : ∀ p ∈ coprimePrimeBlock292, 2922000 < p ∧ p ≤ 2932000 := by decide +kernel

theorem completePrimeBlock292_full_summary :
    primeSummary 1000000000000 2932000 coprimePrimeBlock292 = ((227199554,665000454400124),665) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock292_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 2922000 then 0 else
      if 2932000 ≤ completePrimeRungs[k.val]! then ((227199554,665000454400124),665) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock292) = completePrimeBlockValues292[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock292_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock292 = completePrimeBlockValues292[k.val]! := by
  rw [primeSummary_clip completePrimeBlock292_range,completePrimeBlock292_full_summary]
  exact completePrimeBlock292_clipped_summaries k

def completePrimeBlockValues293 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((229147244,673000458295499),673)]

theorem completePrimeBlock293_range : ∀ p ∈ coprimePrimeBlock293, 2932000 < p ∧ p ≤ 2942000 := by decide +kernel

theorem completePrimeBlock293_full_summary :
    primeSummary 1000000000000 2942000 coprimePrimeBlock293 = ((229147244,673000458295499),673) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock293_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 2932000 then 0 else
      if 2942000 ≤ completePrimeRungs[k.val]! then ((229147244,673000458295499),673) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock293) = completePrimeBlockValues293[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock293_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock293 = completePrimeBlockValues293[k.val]! := by
  rw [primeSummary_clip completePrimeBlock293_range,completePrimeBlock293_full_summary]
  exact completePrimeBlock293_clipped_summaries k

def completePrimeBlockValues294 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((226320573,667000452642136),667)]

theorem completePrimeBlock294_range : ∀ p ∈ coprimePrimeBlock294, 2942000 < p ∧ p ≤ 2952000 := by decide +kernel

theorem completePrimeBlock294_full_summary :
    primeSummary 1000000000000 2952000 coprimePrimeBlock294 = ((226320573,667000452642136),667) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock294_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 2942000 then 0 else
      if 2952000 ≤ completePrimeRungs[k.val]! then ((226320573,667000452642136),667) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock294) = completePrimeBlockValues294[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock294_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock294 = completePrimeBlockValues294[k.val]! := by
  rw [primeSummary_clip completePrimeBlock294_range,completePrimeBlock294_full_summary]
  exact completePrimeBlock294_clipped_summaries k

def completePrimeBlockValues295 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((220824880,653000441650733),653)]

theorem completePrimeBlock295_range : ∀ p ∈ coprimePrimeBlock295, 2952000 < p ∧ p ≤ 2962000 := by decide +kernel

theorem completePrimeBlock295_full_summary :
    primeSummary 1000000000000 2962000 coprimePrimeBlock295 = ((220824880,653000441650733),653) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock295_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 2952000 then 0 else
      if 2962000 ≤ completePrimeRungs[k.val]! then ((220824880,653000441650733),653) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock295) = completePrimeBlockValues295[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock295_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock295 = completePrimeBlockValues295[k.val]! := by
  rw [primeSummary_clip completePrimeBlock295_range,completePrimeBlock295_full_summary]
  exact completePrimeBlock295_clipped_summaries k

def completePrimeBlockValues296 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((228520005,678000457041021),678)]

theorem completePrimeBlock296_range : ∀ p ∈ coprimePrimeBlock296, 2962000 < p ∧ p ≤ 2972000 := by decide +kernel

theorem completePrimeBlock296_full_summary :
    primeSummary 1000000000000 2972000 coprimePrimeBlock296 = ((228520005,678000457041021),678) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock296_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 2962000 then 0 else
      if 2972000 ≤ completePrimeRungs[k.val]! then ((228520005,678000457041021),678) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock296) = completePrimeBlockValues296[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock296_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock296 = completePrimeBlockValues296[k.val]! := by
  rw [primeSummary_clip completePrimeBlock296_range,completePrimeBlock296_full_summary]
  exact completePrimeBlock296_clipped_summaries k

def completePrimeBlockValues297 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((227740131,678000455481292),678)]

theorem completePrimeBlock297_range : ∀ p ∈ coprimePrimeBlock297, 2972000 < p ∧ p ≤ 2982000 := by decide +kernel

theorem completePrimeBlock297_full_summary :
    primeSummary 1000000000000 2982000 coprimePrimeBlock297 = ((227740131,678000455481292),678) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock297_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 2972000 then 0 else
      if 2982000 ≤ completePrimeRungs[k.val]! then ((227740131,678000455481292),678) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock297) = completePrimeBlockValues297[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock297_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock297 = completePrimeBlockValues297[k.val]! := by
  rw [primeSummary_clip completePrimeBlock297_range,completePrimeBlock297_full_summary]
  exact completePrimeBlock297_clipped_summaries k

def completePrimeBlockValues298 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((221297796,661000442596587),661)]

theorem completePrimeBlock298_range : ∀ p ∈ coprimePrimeBlock298, 2982000 < p ∧ p ≤ 2992000 := by decide +kernel

theorem completePrimeBlock298_full_summary :
    primeSummary 1000000000000 2992000 coprimePrimeBlock298 = ((221297796,661000442596587),661) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock298_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 2982000 then 0 else
      if 2992000 ≤ completePrimeRungs[k.val]! then ((221297796,661000442596587),661) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock298) = completePrimeBlockValues298[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock298_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock298 = completePrimeBlockValues298[k.val]! := by
  rw [primeSummary_clip completePrimeBlock298_range,completePrimeBlock298_full_summary]
  exact completePrimeBlock298_clipped_summaries k

def completePrimeBlockValues299 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((183911517,551000367823861),551)]

theorem completePrimeBlock299_range : ∀ p ∈ coprimePrimeBlock299, 2992000 < p ∧ p ≤ 3002000 := by decide +kernel

theorem completePrimeBlock299_full_summary :
    primeSummary 1000000000000 3002000 coprimePrimeBlock299 = ((227230002,681000454461016),681) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock299_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 2992000 then 0 else
      if 3002000 ≤ completePrimeRungs[k.val]! then ((227230002,681000454461016),681) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock299) = completePrimeBlockValues299[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock299_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock299 = completePrimeBlockValues299[k.val]! := by
  rw [primeSummary_clip completePrimeBlock299_range,completePrimeBlock299_full_summary]
  exact completePrimeBlock299_clipped_summaries k

def completePrimeGroupBlockValues29 : Array (Array ((ℕ × ℕ) × ℕ)) := #[completePrimeBlockValues290, completePrimeBlockValues291, completePrimeBlockValues292, completePrimeBlockValues293, completePrimeBlockValues294, completePrimeBlockValues295, completePrimeBlockValues296, completePrimeBlockValues297, completePrimeBlockValues298, completePrimeBlockValues299]
def completePrimeGroupValues29 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((2227186072,6572004454382017),6572)]

theorem completePrimeGroup29_summary_arithmetic : ∀ k : Fin 15,
    ((List.range 10).map (fun i => completePrimeGroupBlockValues29[i]![k.val]!)).sum =
      completePrimeGroupValues29[k.val]! := by decide +kernel

theorem completePrimeGroup29_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeGroupList29 = completePrimeGroupValues29[k.val]! := by
  have h : ∀ i : Fin 10,
      primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeGroupBlocks29[i.val]! =
        completePrimeGroupBlockValues29[i.val]![k.val]! := by
    exact (Fin.cases (completePrimeBlock290_summaries k) (Fin.cases (completePrimeBlock291_summaries k) (Fin.cases (completePrimeBlock292_summaries k) (Fin.cases (completePrimeBlock293_summaries k) (Fin.cases (completePrimeBlock294_summaries k) (Fin.cases (completePrimeBlock295_summaries k) (Fin.cases (completePrimeBlock296_summaries k) (Fin.cases (completePrimeBlock297_summaries k) (Fin.cases (completePrimeBlock298_summaries k) (Fin.cases (completePrimeBlock299_summaries k) (fun i => Fin.elim0 i)))))))))))
  unfold coprimePrimeGroupList29
  rw [primeSummary_flatMap]
  trans ((List.range 10).map (fun i => completePrimeGroupBlockValues29[i]![k.val]!)).sum
  · congr 1
    apply List.map_congr_left
    intro i hi
    exact h ⟨i,List.mem_range.mp hi⟩
  · exact completePrimeGroup29_summary_arithmetic k

end BrunTitchmarsh
