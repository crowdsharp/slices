import BrunTitchmarsh.CompletePrimeSummaryData
import BrunTitchmarsh.CoprimePrimeGroup7

set_option Elab.async false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
namespace BrunTitchmarsh

attribute [local irreducible] primeSummary

def completePrimeBlockValues70 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((1090556178,771002181113487),771), ((1090556178,771002181113487),771), ((1090556178,771002181113487),771), ((1090556178,771002181113487),771), ((1090556178,771002181113487),771), ((1090556178,771002181113487),771), ((1090556178,771002181113487),771)]

theorem completePrimeBlock70_range : ∀ p ∈ coprimePrimeBlock70, 702000 < p ∧ p ≤ 712000 := by decide +kernel

theorem completePrimeBlock70_full_summary :
    primeSummary 1000000000000 712000 coprimePrimeBlock70 = ((1090556178,771002181113487),771) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock70_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 702000 then 0 else
      if 712000 ≤ completePrimeRungs[k.val]! then ((1090556178,771002181113487),771) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock70) = completePrimeBlockValues70[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock70_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock70 = completePrimeBlockValues70[k.val]! := by
  rw [primeSummary_clip completePrimeBlock70_range,completePrimeBlock70_full_summary]
  exact completePrimeBlock70_clipped_summaries k

def completePrimeBlockValues71 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((1009701225,724002019403533),724), ((1009701225,724002019403533),724), ((1009701225,724002019403533),724), ((1009701225,724002019403533),724), ((1009701225,724002019403533),724), ((1009701225,724002019403533),724), ((1009701225,724002019403533),724)]

theorem completePrimeBlock71_range : ∀ p ∈ coprimePrimeBlock71, 712000 < p ∧ p ≤ 722000 := by decide +kernel

theorem completePrimeBlock71_full_summary :
    primeSummary 1000000000000 722000 coprimePrimeBlock71 = ((1009701225,724002019403533),724) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock71_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 712000 then 0 else
      if 722000 ≤ completePrimeRungs[k.val]! then ((1009701225,724002019403533),724) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock71) = completePrimeBlockValues71[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock71_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock71 = completePrimeBlockValues71[k.val]! := by
  rw [primeSummary_clip completePrimeBlock71_range,completePrimeBlock71_full_summary]
  exact completePrimeBlock71_clipped_summaries k

def completePrimeBlockValues72 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((1031702399,750002063405921),750), ((1031702399,750002063405921),750), ((1031702399,750002063405921),750), ((1031702399,750002063405921),750), ((1031702399,750002063405921),750), ((1031702399,750002063405921),750), ((1031702399,750002063405921),750)]

theorem completePrimeBlock72_range : ∀ p ∈ coprimePrimeBlock72, 722000 < p ∧ p ≤ 732000 := by decide +kernel

theorem completePrimeBlock72_full_summary :
    primeSummary 1000000000000 732000 coprimePrimeBlock72 = ((1031702399,750002063405921),750) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock72_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 722000 then 0 else
      if 732000 ≤ completePrimeRungs[k.val]! then ((1031702399,750002063405921),750) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock72) = completePrimeBlockValues72[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock72_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock72 = completePrimeBlockValues72[k.val]! := by
  rw [primeSummary_clip completePrimeBlock72_range,completePrimeBlock72_full_summary]
  exact completePrimeBlock72_clipped_summaries k

def completePrimeBlockValues73 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((1001398954,738002002799021),738), ((1001398954,738002002799021),738), ((1001398954,738002002799021),738), ((1001398954,738002002799021),738), ((1001398954,738002002799021),738), ((1001398954,738002002799021),738), ((1001398954,738002002799021),738)]

theorem completePrimeBlock73_range : ∀ p ∈ coprimePrimeBlock73, 732000 < p ∧ p ≤ 742000 := by decide +kernel

theorem completePrimeBlock73_full_summary :
    primeSummary 1000000000000 742000 coprimePrimeBlock73 = ((1001398954,738002002799021),738) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock73_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 732000 then 0 else
      if 742000 ≤ completePrimeRungs[k.val]! then ((1001398954,738002002799021),738) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock73) = completePrimeBlockValues73[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock73_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock73 = completePrimeBlockValues73[k.val]! := by
  rw [primeSummary_clip completePrimeBlock73_range,completePrimeBlock73_full_summary]
  exact completePrimeBlock73_clipped_summaries k

def completePrimeBlockValues74 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((962367854,719001924736798),719), ((962367854,719001924736798),719), ((962367854,719001924736798),719), ((962367854,719001924736798),719), ((962367854,719001924736798),719), ((962367854,719001924736798),719), ((962367854,719001924736798),719)]

theorem completePrimeBlock74_range : ∀ p ∈ coprimePrimeBlock74, 742000 < p ∧ p ≤ 752000 := by decide +kernel

theorem completePrimeBlock74_full_summary :
    primeSummary 1000000000000 752000 coprimePrimeBlock74 = ((962367854,719001924736798),719) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock74_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 742000 then 0 else
      if 752000 ≤ completePrimeRungs[k.val]! then ((962367854,719001924736798),719) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock74) = completePrimeBlockValues74[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock74_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock74 = completePrimeBlockValues74[k.val]! := by
  rw [primeSummary_clip completePrimeBlock74_range,completePrimeBlock74_full_summary]
  exact completePrimeBlock74_clipped_summaries k

def completePrimeBlockValues75 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((982755522,744001965512137),744), ((982755522,744001965512137),744), ((982755522,744001965512137),744), ((982755522,744001965512137),744), ((982755522,744001965512137),744), ((982755522,744001965512137),744), ((982755522,744001965512137),744)]

theorem completePrimeBlock75_range : ∀ p ∈ coprimePrimeBlock75, 752000 < p ∧ p ≤ 762000 := by decide +kernel

theorem completePrimeBlock75_full_summary :
    primeSummary 1000000000000 762000 coprimePrimeBlock75 = ((982755522,744001965512137),744) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock75_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 752000 then 0 else
      if 762000 ≤ completePrimeRungs[k.val]! then ((982755522,744001965512137),744) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock75) = completePrimeBlockValues75[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock75_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock75 = completePrimeBlockValues75[k.val]! := by
  rw [primeSummary_clip completePrimeBlock75_range,completePrimeBlock75_full_summary]
  exact completePrimeBlock75_clipped_summaries k

def completePrimeBlockValues76 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((977827417,750001955655968),750), ((977827417,750001955655968),750), ((977827417,750001955655968),750), ((977827417,750001955655968),750), ((977827417,750001955655968),750), ((977827417,750001955655968),750), ((977827417,750001955655968),750)]

theorem completePrimeBlock76_range : ∀ p ∈ coprimePrimeBlock76, 762000 < p ∧ p ≤ 772000 := by decide +kernel

theorem completePrimeBlock76_full_summary :
    primeSummary 1000000000000 772000 coprimePrimeBlock76 = ((977827417,750001955655968),750) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock76_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 762000 then 0 else
      if 772000 ≤ completePrimeRungs[k.val]! then ((977827417,750001955655968),750) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock76) = completePrimeBlockValues76[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock76_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock76 = completePrimeBlockValues76[k.val]! := by
  rw [primeSummary_clip completePrimeBlock76_range,completePrimeBlock76_full_summary]
  exact completePrimeBlock76_clipped_summaries k

def completePrimeBlockValues77 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((945870093,735001891741287),735), ((945870093,735001891741287),735), ((945870093,735001891741287),735), ((945870093,735001891741287),735), ((945870093,735001891741287),735), ((945870093,735001891741287),735), ((945870093,735001891741287),735)]

theorem completePrimeBlock77_range : ∀ p ∈ coprimePrimeBlock77, 772000 < p ∧ p ≤ 782000 := by decide +kernel

theorem completePrimeBlock77_full_summary :
    primeSummary 1000000000000 782000 coprimePrimeBlock77 = ((945870093,735001891741287),735) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock77_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 772000 then 0 else
      if 782000 ≤ completePrimeRungs[k.val]! then ((945870093,735001891741287),735) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock77) = completePrimeBlockValues77[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock77_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock77 = completePrimeBlockValues77[k.val]! := by
  rw [primeSummary_clip completePrimeBlock77_range,completePrimeBlock77_full_summary]
  exact completePrimeBlock77_clipped_summaries k

def completePrimeBlockValues78 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((933933643,735001867868388),735), ((933933643,735001867868388),735), ((933933643,735001867868388),735), ((933933643,735001867868388),735), ((933933643,735001867868388),735), ((933933643,735001867868388),735), ((933933643,735001867868388),735)]

theorem completePrimeBlock78_range : ∀ p ∈ coprimePrimeBlock78, 782000 < p ∧ p ≤ 792000 := by decide +kernel

theorem completePrimeBlock78_full_summary :
    primeSummary 1000000000000 792000 coprimePrimeBlock78 = ((933933643,735001867868388),735) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock78_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 782000 then 0 else
      if 792000 ≤ completePrimeRungs[k.val]! then ((933933643,735001867868388),735) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock78) = completePrimeBlockValues78[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock78_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock78 = completePrimeBlockValues78[k.val]! := by
  rw [primeSummary_clip completePrimeBlock78_range,completePrimeBlock78_full_summary]
  exact completePrimeBlock78_clipped_summaries k

def completePrimeBlockValues79 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((748815891,596001497632683),596), ((937347265,747001874695654),747), ((937347265,747001874695654),747), ((937347265,747001874695654),747), ((937347265,747001874695654),747), ((937347265,747001874695654),747), ((937347265,747001874695654),747)]

theorem completePrimeBlock79_range : ∀ p ∈ coprimePrimeBlock79, 792000 < p ∧ p ≤ 802000 := by decide +kernel

theorem completePrimeBlock79_full_summary :
    primeSummary 1000000000000 802000 coprimePrimeBlock79 = ((937347265,747001874695654),747) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock79_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 792000 then 0 else
      if 802000 ≤ completePrimeRungs[k.val]! then ((937347265,747001874695654),747) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock79) = completePrimeBlockValues79[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock79_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock79 = completePrimeBlockValues79[k.val]! := by
  rw [primeSummary_clip completePrimeBlock79_range,completePrimeBlock79_full_summary]
  exact completePrimeBlock79_clipped_summaries k

def completePrimeGroupBlockValues7 : Array (Array ((ℕ × ℕ) × ℕ)) := #[completePrimeBlockValues70, completePrimeBlockValues71, completePrimeBlockValues72, completePrimeBlockValues73, completePrimeBlockValues74, completePrimeBlockValues75, completePrimeBlockValues76, completePrimeBlockValues77, completePrimeBlockValues78, completePrimeBlockValues79]
def completePrimeGroupValues7 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((9684929176,7262019369869223),7262), ((9873460550,7413019746932194),7413), ((9873460550,7413019746932194),7413), ((9873460550,7413019746932194),7413), ((9873460550,7413019746932194),7413), ((9873460550,7413019746932194),7413), ((9873460550,7413019746932194),7413)]

theorem completePrimeGroup7_summary_arithmetic : ∀ k : Fin 15,
    ((List.range 10).map (fun i => completePrimeGroupBlockValues7[i]![k.val]!)).sum =
      completePrimeGroupValues7[k.val]! := by decide +kernel

theorem completePrimeGroup7_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeGroupList7 = completePrimeGroupValues7[k.val]! := by
  have h : ∀ i : Fin 10,
      primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeGroupBlocks7[i.val]! =
        completePrimeGroupBlockValues7[i.val]![k.val]! := by
    exact (Fin.cases (completePrimeBlock70_summaries k) (Fin.cases (completePrimeBlock71_summaries k) (Fin.cases (completePrimeBlock72_summaries k) (Fin.cases (completePrimeBlock73_summaries k) (Fin.cases (completePrimeBlock74_summaries k) (Fin.cases (completePrimeBlock75_summaries k) (Fin.cases (completePrimeBlock76_summaries k) (Fin.cases (completePrimeBlock77_summaries k) (Fin.cases (completePrimeBlock78_summaries k) (Fin.cases (completePrimeBlock79_summaries k) (fun i => Fin.elim0 i)))))))))))
  unfold coprimePrimeGroupList7
  rw [primeSummary_flatMap]
  trans ((List.range 10).map (fun i => completePrimeGroupBlockValues7[i]![k.val]!)).sum
  · congr 1
    apply List.map_congr_left
    intro i hi
    exact h ⟨i,List.mem_range.mp hi⟩
  · exact completePrimeGroup7_summary_arithmetic k

end BrunTitchmarsh
