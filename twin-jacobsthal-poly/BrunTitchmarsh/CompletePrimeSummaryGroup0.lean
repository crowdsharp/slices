import BrunTitchmarsh.CompletePrimeSummaryData
import BrunTitchmarsh.CoprimePrimeGroup0

set_option Elab.async false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
namespace BrunTitchmarsh

attribute [local irreducible] primeSummary

def completePrimeBlockValues0 : Array ((ℕ × ℕ) × ℕ) := #[((209724189316,1135419448380331),1135), ((209724189316,1135419448380331),1135), ((209724189316,1135419448380331),1135), ((209724189316,1135419448380331),1135), ((209724189316,1135419448380331),1135), ((209724189316,1135419448380331),1135), ((209724189316,1135419448380331),1135), ((209724189316,1135419448380331),1135), ((209724189316,1135419448380331),1135), ((209724189316,1135419448380331),1135), ((209724189316,1135419448380331),1135), ((209724189316,1135419448380331),1135), ((209724189316,1135419448380331),1135), ((209724189316,1135419448380331),1135), ((209724189316,1135419448380331),1135)]

theorem completePrimeBlock0_range : ∀ p ∈ coprimePrimeBlock0, 2000 < p ∧ p ≤ 12000 := by decide +kernel

theorem completePrimeBlock0_full_summary :
    primeSummary 1000000000000 12000 coprimePrimeBlock0 = ((209724189316,1135419448380331),1135) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock0_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 2000 then 0 else
      if 12000 ≤ completePrimeRungs[k.val]! then ((209724189316,1135419448380331),1135) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock0) = completePrimeBlockValues0[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock0_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock0 = completePrimeBlockValues0[k.val]! := by
  rw [primeSummary_clip completePrimeBlock0_range,completePrimeBlock0_full_summary]
  exact completePrimeBlock0_clipped_summaries k

def completePrimeBlockValues1 : Array ((ℕ × ℕ) × ℕ) := #[((62441243984,1026124882489478),1026), ((62441243984,1026124882489478),1026), ((62441243984,1026124882489478),1026), ((62441243984,1026124882489478),1026), ((62441243984,1026124882489478),1026), ((62441243984,1026124882489478),1026), ((62441243984,1026124882489478),1026), ((62441243984,1026124882489478),1026), ((62441243984,1026124882489478),1026), ((62441243984,1026124882489478),1026), ((62441243984,1026124882489478),1026), ((62441243984,1026124882489478),1026), ((62441243984,1026124882489478),1026), ((62441243984,1026124882489478),1026), ((62441243984,1026124882489478),1026)]

theorem completePrimeBlock1_range : ∀ p ∈ coprimePrimeBlock1, 12000 < p ∧ p ≤ 22000 := by decide +kernel

theorem completePrimeBlock1_full_summary :
    primeSummary 1000000000000 22000 coprimePrimeBlock1 = ((62441243984,1026124882489478),1026) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock1_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 12000 then 0 else
      if 22000 ≤ completePrimeRungs[k.val]! then ((62441243984,1026124882489478),1026) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock1) = completePrimeBlockValues1[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock1_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock1 = completePrimeBlockValues1[k.val]! := by
  rw [primeSummary_clip completePrimeBlock1_range,completePrimeBlock1_full_summary]
  exact completePrimeBlock1_clipped_summaries k

def completePrimeBlockValues2 : Array ((ℕ × ℕ) × ℕ) := #[((36386317813,968072772637080),968), ((36386317813,968072772637080),968), ((36386317813,968072772637080),968), ((36386317813,968072772637080),968), ((36386317813,968072772637080),968), ((36386317813,968072772637080),968), ((36386317813,968072772637080),968), ((36386317813,968072772637080),968), ((36386317813,968072772637080),968), ((36386317813,968072772637080),968), ((36386317813,968072772637080),968), ((36386317813,968072772637080),968), ((36386317813,968072772637080),968), ((36386317813,968072772637080),968), ((36386317813,968072772637080),968)]

theorem completePrimeBlock2_range : ∀ p ∈ coprimePrimeBlock2, 22000 < p ∧ p ≤ 32000 := by decide +kernel

theorem completePrimeBlock2_full_summary :
    primeSummary 1000000000000 32000 coprimePrimeBlock2 = ((36386317813,968072772637080),968) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock2_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 22000 then 0 else
      if 32000 ≤ completePrimeRungs[k.val]! then ((36386317813,968072772637080),968) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock2) = completePrimeBlockValues2[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock2_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock2 = completePrimeBlockValues2[k.val]! := by
  rw [primeSummary_clip completePrimeBlock2_range,completePrimeBlock2_full_summary]
  exact completePrimeBlock2_clipped_summaries k

def completePrimeBlockValues3 : Array ((ℕ × ℕ) × ℕ) := #[((26155603004,960052311207426),960), ((26155603004,960052311207426),960), ((26155603004,960052311207426),960), ((26155603004,960052311207426),960), ((26155603004,960052311207426),960), ((26155603004,960052311207426),960), ((26155603004,960052311207426),960), ((26155603004,960052311207426),960), ((26155603004,960052311207426),960), ((26155603004,960052311207426),960), ((26155603004,960052311207426),960), ((26155603004,960052311207426),960), ((26155603004,960052311207426),960), ((26155603004,960052311207426),960), ((26155603004,960052311207426),960)]

theorem completePrimeBlock3_range : ∀ p ∈ coprimePrimeBlock3, 32000 < p ∧ p ≤ 42000 := by decide +kernel

theorem completePrimeBlock3_full_summary :
    primeSummary 1000000000000 42000 coprimePrimeBlock3 = ((26155603004,960052311207426),960) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock3_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 32000 then 0 else
      if 42000 ≤ completePrimeRungs[k.val]! then ((26155603004,960052311207426),960) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock3) = completePrimeBlockValues3[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock3_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock3 = completePrimeBlockValues3[k.val]! := by
  rw [primeSummary_clip completePrimeBlock3_range,completePrimeBlock3_full_summary]
  exact completePrimeBlock3_clipped_summaries k

def completePrimeBlockValues4 : Array ((ℕ × ℕ) × ℕ) := #[((19797299435,927039594600254),927), ((19797299435,927039594600254),927), ((19797299435,927039594600254),927), ((19797299435,927039594600254),927), ((19797299435,927039594600254),927), ((19797299435,927039594600254),927), ((19797299435,927039594600254),927), ((19797299435,927039594600254),927), ((19797299435,927039594600254),927), ((19797299435,927039594600254),927), ((19797299435,927039594600254),927), ((19797299435,927039594600254),927), ((19797299435,927039594600254),927), ((19797299435,927039594600254),927), ((19797299435,927039594600254),927)]

theorem completePrimeBlock4_range : ∀ p ∈ coprimePrimeBlock4, 42000 < p ∧ p ≤ 52000 := by decide +kernel

theorem completePrimeBlock4_full_summary :
    primeSummary 1000000000000 52000 coprimePrimeBlock4 = ((19797299435,927039594600254),927) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock4_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 42000 then 0 else
      if 52000 ≤ completePrimeRungs[k.val]! then ((19797299435,927039594600254),927) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock4) = completePrimeBlockValues4[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock4_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock4 = completePrimeBlockValues4[k.val]! := by
  rw [primeSummary_clip completePrimeBlock4_range,completePrimeBlock4_full_summary]
  exact completePrimeBlock4_clipped_summaries k

def completePrimeBlockValues5 : Array ((ℕ × ℕ) × ℕ) := #[((16064197807,913032128396963),913), ((16064197807,913032128396963),913), ((16064197807,913032128396963),913), ((16064197807,913032128396963),913), ((16064197807,913032128396963),913), ((16064197807,913032128396963),913), ((16064197807,913032128396963),913), ((16064197807,913032128396963),913), ((16064197807,913032128396963),913), ((16064197807,913032128396963),913), ((16064197807,913032128396963),913), ((16064197807,913032128396963),913), ((16064197807,913032128396963),913), ((16064197807,913032128396963),913), ((16064197807,913032128396963),913)]

theorem completePrimeBlock5_range : ∀ p ∈ coprimePrimeBlock5, 52000 < p ∧ p ≤ 62000 := by decide +kernel

theorem completePrimeBlock5_full_summary :
    primeSummary 1000000000000 62000 coprimePrimeBlock5 = ((16064197807,913032128396963),913) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock5_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 52000 then 0 else
      if 62000 ≤ completePrimeRungs[k.val]! then ((16064197807,913032128396963),913) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock5) = completePrimeBlockValues5[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock5_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock5 = completePrimeBlockValues5[k.val]! := by
  rw [primeSummary_clip completePrimeBlock5_range,completePrimeBlock5_full_summary]
  exact completePrimeBlock5_clipped_summaries k

def completePrimeBlockValues6 : Array ((ℕ × ℕ) × ℕ) := #[((13390194989,896026780391327),896), ((13390194989,896026780391327),896), ((13390194989,896026780391327),896), ((13390194989,896026780391327),896), ((13390194989,896026780391327),896), ((13390194989,896026780391327),896), ((13390194989,896026780391327),896), ((13390194989,896026780391327),896), ((13390194989,896026780391327),896), ((13390194989,896026780391327),896), ((13390194989,896026780391327),896), ((13390194989,896026780391327),896), ((13390194989,896026780391327),896), ((13390194989,896026780391327),896), ((13390194989,896026780391327),896)]

theorem completePrimeBlock6_range : ∀ p ∈ coprimePrimeBlock6, 62000 < p ∧ p ≤ 72000 := by decide +kernel

theorem completePrimeBlock6_full_summary :
    primeSummary 1000000000000 72000 coprimePrimeBlock6 = ((13390194989,896026780391327),896) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock6_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 62000 then 0 else
      if 72000 ≤ completePrimeRungs[k.val]! then ((13390194989,896026780391327),896) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock6) = completePrimeBlockValues6[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock6_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock6 = completePrimeBlockValues6[k.val]! := by
  rw [primeSummary_clip completePrimeBlock6_range,completePrimeBlock6_full_summary]
  exact completePrimeBlock6_clipped_summaries k

def completePrimeBlockValues7 : Array ((ℕ × ℕ) × ℕ) := #[((11558009190,889023116019692),889), ((11558009190,889023116019692),889), ((11558009190,889023116019692),889), ((11558009190,889023116019692),889), ((11558009190,889023116019692),889), ((11558009190,889023116019692),889), ((11558009190,889023116019692),889), ((11558009190,889023116019692),889), ((11558009190,889023116019692),889), ((11558009190,889023116019692),889), ((11558009190,889023116019692),889), ((11558009190,889023116019692),889), ((11558009190,889023116019692),889), ((11558009190,889023116019692),889), ((11558009190,889023116019692),889)]

theorem completePrimeBlock7_range : ∀ p ∈ coprimePrimeBlock7, 72000 < p ∧ p ≤ 82000 := by decide +kernel

theorem completePrimeBlock7_full_summary :
    primeSummary 1000000000000 82000 coprimePrimeBlock7 = ((11558009190,889023116019692),889) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock7_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 72000 then 0 else
      if 82000 ≤ completePrimeRungs[k.val]! then ((11558009190,889023116019692),889) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock7) = completePrimeBlockValues7[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock7_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock7 = completePrimeBlockValues7[k.val]! := by
  rw [primeSummary_clip completePrimeBlock7_range,completePrimeBlock7_full_summary]
  exact completePrimeBlock7_clipped_summaries k

def completePrimeBlockValues8 : Array ((ℕ × ℕ) × ℕ) := #[((10011696150,870020023393605),870), ((10011696150,870020023393605),870), ((10011696150,870020023393605),870), ((10011696150,870020023393605),870), ((10011696150,870020023393605),870), ((10011696150,870020023393605),870), ((10011696150,870020023393605),870), ((10011696150,870020023393605),870), ((10011696150,870020023393605),870), ((10011696150,870020023393605),870), ((10011696150,870020023393605),870), ((10011696150,870020023393605),870), ((10011696150,870020023393605),870), ((10011696150,870020023393605),870), ((10011696150,870020023393605),870)]

theorem completePrimeBlock8_range : ∀ p ∈ coprimePrimeBlock8, 82000 < p ∧ p ≤ 92000 := by decide +kernel

theorem completePrimeBlock8_full_summary :
    primeSummary 1000000000000 92000 coprimePrimeBlock8 = ((10011696150,870020023393605),870) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock8_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 82000 then 0 else
      if 92000 ≤ completePrimeRungs[k.val]! then ((10011696150,870020023393605),870) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock8) = completePrimeBlockValues8[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock8_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock8 = completePrimeBlockValues8[k.val]! := by
  rw [primeSummary_clip completePrimeBlock8_range,completePrimeBlock8_full_summary]
  exact completePrimeBlock8_clipped_summaries k

def completePrimeBlockValues9 : Array ((ℕ × ℕ) × ℕ) := #[((9074701988,879018149405325),879), ((9074701988,879018149405325),879), ((9074701988,879018149405325),879), ((9074701988,879018149405325),879), ((9074701988,879018149405325),879), ((9074701988,879018149405325),879), ((9074701988,879018149405325),879), ((9074701988,879018149405325),879), ((9074701988,879018149405325),879), ((9074701988,879018149405325),879), ((9074701988,879018149405325),879), ((9074701988,879018149405325),879), ((9074701988,879018149405325),879), ((9074701988,879018149405325),879), ((9074701988,879018149405325),879)]

theorem completePrimeBlock9_range : ∀ p ∈ coprimePrimeBlock9, 92000 < p ∧ p ≤ 102000 := by decide +kernel

theorem completePrimeBlock9_full_summary :
    primeSummary 1000000000000 102000 coprimePrimeBlock9 = ((9074701988,879018149405325),879) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock9_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 92000 then 0 else
      if 102000 ≤ completePrimeRungs[k.val]! then ((9074701988,879018149405325),879) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock9) = completePrimeBlockValues9[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock9_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock9 = completePrimeBlockValues9[k.val]! := by
  rw [primeSummary_clip completePrimeBlock9_range,completePrimeBlock9_full_summary]
  exact completePrimeBlock9_clipped_summaries k

def completePrimeGroupBlockValues0 : Array (Array ((ℕ × ℕ) × ℕ)) := #[completePrimeBlockValues0, completePrimeBlockValues1, completePrimeBlockValues2, completePrimeBlockValues3, completePrimeBlockValues4, completePrimeBlockValues5, completePrimeBlockValues6, completePrimeBlockValues7, completePrimeBlockValues8, completePrimeBlockValues9]
def completePrimeGroupValues0 : Array ((ℕ × ℕ) × ℕ) := #[((414603453676,9463829206921481),9463), ((414603453676,9463829206921481),9463), ((414603453676,9463829206921481),9463), ((414603453676,9463829206921481),9463), ((414603453676,9463829206921481),9463), ((414603453676,9463829206921481),9463), ((414603453676,9463829206921481),9463), ((414603453676,9463829206921481),9463), ((414603453676,9463829206921481),9463), ((414603453676,9463829206921481),9463), ((414603453676,9463829206921481),9463), ((414603453676,9463829206921481),9463), ((414603453676,9463829206921481),9463), ((414603453676,9463829206921481),9463), ((414603453676,9463829206921481),9463)]

theorem completePrimeGroup0_summary_arithmetic : ∀ k : Fin 15,
    ((List.range 10).map (fun i => completePrimeGroupBlockValues0[i]![k.val]!)).sum =
      completePrimeGroupValues0[k.val]! := by decide +kernel

theorem completePrimeGroup0_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeGroupList0 = completePrimeGroupValues0[k.val]! := by
  have h : ∀ i : Fin 10,
      primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeGroupBlocks0[i.val]! =
        completePrimeGroupBlockValues0[i.val]![k.val]! := by
    exact (Fin.cases (completePrimeBlock0_summaries k) (Fin.cases (completePrimeBlock1_summaries k) (Fin.cases (completePrimeBlock2_summaries k) (Fin.cases (completePrimeBlock3_summaries k) (Fin.cases (completePrimeBlock4_summaries k) (Fin.cases (completePrimeBlock5_summaries k) (Fin.cases (completePrimeBlock6_summaries k) (Fin.cases (completePrimeBlock7_summaries k) (Fin.cases (completePrimeBlock8_summaries k) (Fin.cases (completePrimeBlock9_summaries k) (fun i => Fin.elim0 i)))))))))))
  unfold coprimePrimeGroupList0
  rw [primeSummary_flatMap]
  trans ((List.range 10).map (fun i => completePrimeGroupBlockValues0[i]![k.val]!)).sum
  · congr 1
    apply List.map_congr_left
    intro i hi
    exact h ⟨i,List.mem_range.mp hi⟩
  · exact completePrimeGroup0_summary_arithmetic k

end BrunTitchmarsh
