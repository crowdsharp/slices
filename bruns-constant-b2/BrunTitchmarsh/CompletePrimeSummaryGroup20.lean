import BrunTitchmarsh.CompletePrimeSummaryData
import BrunTitchmarsh.CoprimePrimeGroup20

set_option Elab.async false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
namespace BrunTitchmarsh

attribute [local irreducible] primeSummary

def completePrimeBlockValues200 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((348288813,699000696578647),699), ((348288813,699000696578647),699)]

theorem completePrimeBlock200_range : ∀ p ∈ coprimePrimeBlock200, 2002000 < p ∧ p ≤ 2012000 := by decide +kernel

theorem completePrimeBlock200_full_summary :
    primeSummary 1000000000000 2012000 coprimePrimeBlock200 = ((348288813,699000696578647),699) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock200_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 2002000 then 0 else
      if 2012000 ≤ completePrimeRungs[k.val]! then ((348288813,699000696578647),699) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock200) = completePrimeBlockValues200[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock200_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock200 = completePrimeBlockValues200[k.val]! := by
  rw [primeSummary_clip completePrimeBlock200_range,completePrimeBlock200_full_summary]
  exact completePrimeBlock200_clipped_summaries k

def completePrimeBlockValues201 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((349039527,704000698080117),704), ((349039527,704000698080117),704)]

theorem completePrimeBlock201_range : ∀ p ∈ coprimePrimeBlock201, 2012000 < p ∧ p ≤ 2022000 := by decide +kernel

theorem completePrimeBlock201_full_summary :
    primeSummary 1000000000000 2022000 coprimePrimeBlock201 = ((349039527,704000698080117),704) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock201_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 2012000 then 0 else
      if 2022000 ≤ completePrimeRungs[k.val]! then ((349039527,704000698080117),704) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock201) = completePrimeBlockValues201[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock201_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock201 = completePrimeBlockValues201[k.val]! := by
  rw [primeSummary_clip completePrimeBlock201_range,completePrimeBlock201_full_summary]
  exact completePrimeBlock201_clipped_summaries k

def completePrimeBlockValues202 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((333502750,676000667006516),676), ((333502750,676000667006516),676)]

theorem completePrimeBlock202_range : ∀ p ∈ coprimePrimeBlock202, 2022000 < p ∧ p ≤ 2032000 := by decide +kernel

theorem completePrimeBlock202_full_summary :
    primeSummary 1000000000000 2032000 coprimePrimeBlock202 = ((333502750,676000667006516),676) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock202_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 2022000 then 0 else
      if 2032000 ≤ completePrimeRungs[k.val]! then ((333502750,676000667006516),676) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock202) = completePrimeBlockValues202[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock202_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock202 = completePrimeBlockValues202[k.val]! := by
  rw [primeSummary_clip completePrimeBlock202_range,completePrimeBlock202_full_summary]
  exact completePrimeBlock202_clipped_summaries k

def completePrimeBlockValues203 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((340727186,694000681455412),694), ((340727186,694000681455412),694)]

theorem completePrimeBlock203_range : ∀ p ∈ coprimePrimeBlock203, 2032000 < p ∧ p ≤ 2042000 := by decide +kernel

theorem completePrimeBlock203_full_summary :
    primeSummary 1000000000000 2042000 coprimePrimeBlock203 = ((340727186,694000681455412),694) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock203_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 2032000 then 0 else
      if 2042000 ≤ completePrimeRungs[k.val]! then ((340727186,694000681455412),694) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock203) = completePrimeBlockValues203[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock203_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock203 = completePrimeBlockValues203[k.val]! := by
  rw [primeSummary_clip completePrimeBlock203_range,completePrimeBlock203_full_summary]
  exact completePrimeBlock203_clipped_summaries k

def completePrimeBlockValues204 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((332205557,680000664412142),680), ((332205557,680000664412142),680)]

theorem completePrimeBlock204_range : ∀ p ∈ coprimePrimeBlock204, 2042000 < p ∧ p ≤ 2052000 := by decide +kernel

theorem completePrimeBlock204_full_summary :
    primeSummary 1000000000000 2052000 coprimePrimeBlock204 = ((332205557,680000664412142),680) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock204_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 2042000 then 0 else
      if 2052000 ≤ completePrimeRungs[k.val]! then ((332205557,680000664412142),680) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock204) = completePrimeBlockValues204[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock204_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock204 = completePrimeBlockValues204[k.val]! := by
  rw [primeSummary_clip completePrimeBlock204_range,completePrimeBlock204_full_summary]
  exact completePrimeBlock204_clipped_summaries k

def completePrimeBlockValues205 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((332524512,684000665050037),684), ((332524512,684000665050037),684)]

theorem completePrimeBlock205_range : ∀ p ∈ coprimePrimeBlock205, 2052000 < p ∧ p ≤ 2062000 := by decide +kernel

theorem completePrimeBlock205_full_summary :
    primeSummary 1000000000000 2062000 coprimePrimeBlock205 = ((332524512,684000665050037),684) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock205_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 2052000 then 0 else
      if 2062000 ≤ completePrimeRungs[k.val]! then ((332524512,684000665050037),684) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock205) = completePrimeBlockValues205[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock205_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock205 = completePrimeBlockValues205[k.val]! := by
  rw [primeSummary_clip completePrimeBlock205_range,completePrimeBlock205_full_summary]
  exact completePrimeBlock205_clipped_summaries k

def completePrimeBlockValues206 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((340597450,704000681195961),704), ((340597450,704000681195961),704)]

theorem completePrimeBlock206_range : ∀ p ∈ coprimePrimeBlock206, 2062000 < p ∧ p ≤ 2072000 := by decide +kernel

theorem completePrimeBlock206_full_summary :
    primeSummary 1000000000000 2072000 coprimePrimeBlock206 = ((340597450,704000681195961),704) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock206_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 2062000 then 0 else
      if 2072000 ≤ completePrimeRungs[k.val]! then ((340597450,704000681195961),704) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock206) = completePrimeBlockValues206[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock206_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock206 = completePrimeBlockValues206[k.val]! := by
  rw [primeSummary_clip completePrimeBlock206_range,completePrimeBlock206_full_summary]
  exact completePrimeBlock206_clipped_summaries k

def completePrimeBlockValues207 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((321128688,667000642258367),667), ((321128688,667000642258367),667)]

theorem completePrimeBlock207_range : ∀ p ∈ coprimePrimeBlock207, 2072000 < p ∧ p ≤ 2082000 := by decide +kernel

theorem completePrimeBlock207_full_summary :
    primeSummary 1000000000000 2082000 coprimePrimeBlock207 = ((321128688,667000642258367),667) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock207_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 2072000 then 0 else
      if 2082000 ≤ completePrimeRungs[k.val]! then ((321128688,667000642258367),667) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock207) = completePrimeBlockValues207[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock207_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock207 = completePrimeBlockValues207[k.val]! := by
  rw [primeSummary_clip completePrimeBlock207_range,completePrimeBlock207_full_summary]
  exact completePrimeBlock207_clipped_summaries k

def completePrimeBlockValues208 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((331573903,692000663148831),692), ((331573903,692000663148831),692)]

theorem completePrimeBlock208_range : ∀ p ∈ coprimePrimeBlock208, 2082000 < p ∧ p ≤ 2092000 := by decide +kernel

theorem completePrimeBlock208_full_summary :
    primeSummary 1000000000000 2092000 coprimePrimeBlock208 = ((331573903,692000663148831),692) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock208_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 2082000 then 0 else
      if 2092000 ≤ completePrimeRungs[k.val]! then ((331573903,692000663148831),692) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock208) = completePrimeBlockValues208[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock208_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock208 = completePrimeBlockValues208[k.val]! := by
  rw [primeSummary_clip completePrimeBlock208_range,completePrimeBlock208_full_summary]
  exact completePrimeBlock208_clipped_summaries k

def completePrimeBlockValues209 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((324264934,680000648530889),680), ((324264934,680000648530889),680)]

theorem completePrimeBlock209_range : ∀ p ∈ coprimePrimeBlock209, 2092000 < p ∧ p ≤ 2102000 := by decide +kernel

theorem completePrimeBlock209_full_summary :
    primeSummary 1000000000000 2102000 coprimePrimeBlock209 = ((324264934,680000648530889),680) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock209_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 2092000 then 0 else
      if 2102000 ≤ completePrimeRungs[k.val]! then ((324264934,680000648530889),680) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock209) = completePrimeBlockValues209[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock209_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock209 = completePrimeBlockValues209[k.val]! := by
  rw [primeSummary_clip completePrimeBlock209_range,completePrimeBlock209_full_summary]
  exact completePrimeBlock209_clipped_summaries k

def completePrimeGroupBlockValues20 : Array (Array ((ℕ × ℕ) × ℕ)) := #[completePrimeBlockValues200, completePrimeBlockValues201, completePrimeBlockValues202, completePrimeBlockValues203, completePrimeBlockValues204, completePrimeBlockValues205, completePrimeBlockValues206, completePrimeBlockValues207, completePrimeBlockValues208, completePrimeBlockValues209]
def completePrimeGroupValues20 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((3353853320,6880006707716919),6880), ((3353853320,6880006707716919),6880)]

theorem completePrimeGroup20_summary_arithmetic : ∀ k : Fin 15,
    ((List.range 10).map (fun i => completePrimeGroupBlockValues20[i]![k.val]!)).sum =
      completePrimeGroupValues20[k.val]! := by decide +kernel

theorem completePrimeGroup20_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeGroupList20 = completePrimeGroupValues20[k.val]! := by
  have h : ∀ i : Fin 10,
      primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeGroupBlocks20[i.val]! =
        completePrimeGroupBlockValues20[i.val]![k.val]! := by
    exact (Fin.cases (completePrimeBlock200_summaries k) (Fin.cases (completePrimeBlock201_summaries k) (Fin.cases (completePrimeBlock202_summaries k) (Fin.cases (completePrimeBlock203_summaries k) (Fin.cases (completePrimeBlock204_summaries k) (Fin.cases (completePrimeBlock205_summaries k) (Fin.cases (completePrimeBlock206_summaries k) (Fin.cases (completePrimeBlock207_summaries k) (Fin.cases (completePrimeBlock208_summaries k) (Fin.cases (completePrimeBlock209_summaries k) (fun i => Fin.elim0 i)))))))))))
  unfold coprimePrimeGroupList20
  rw [primeSummary_flatMap]
  trans ((List.range 10).map (fun i => completePrimeGroupBlockValues20[i]![k.val]!)).sum
  · congr 1
    apply List.map_congr_left
    intro i hi
    exact h ⟨i,List.mem_range.mp hi⟩
  · exact completePrimeGroup20_summary_arithmetic k

end BrunTitchmarsh
