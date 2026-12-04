import BrunTitchmarsh.CompletePrimeSummaryData
import BrunTitchmarsh.CoprimePrimeGroup16

set_option Elab.async false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
namespace BrunTitchmarsh

attribute [local irreducible] primeSummary

def completePrimeBlockValues160 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((444959321,715000889919728),715), ((444959321,715000889919728),715), ((444959321,715000889919728),715)]

theorem completePrimeBlock160_range : ∀ p ∈ coprimePrimeBlock160, 1602000 < p ∧ p ≤ 1612000 := by decide +kernel

theorem completePrimeBlock160_full_summary :
    primeSummary 1000000000000 1612000 coprimePrimeBlock160 = ((444959321,715000889919728),715) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock160_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 1602000 then 0 else
      if 1612000 ≤ completePrimeRungs[k.val]! then ((444959321,715000889919728),715) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock160) = completePrimeBlockValues160[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock160_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock160 = completePrimeBlockValues160[k.val]! := by
  rw [primeSummary_clip completePrimeBlock160_range,completePrimeBlock160_full_summary]
  exact completePrimeBlock160_clipped_summaries k

def completePrimeBlockValues161 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((426693389,690000853387811),690), ((426693389,690000853387811),690), ((426693389,690000853387811),690)]

theorem completePrimeBlock161_range : ∀ p ∈ coprimePrimeBlock161, 1612000 < p ∧ p ≤ 1622000 := by decide +kernel

theorem completePrimeBlock161_full_summary :
    primeSummary 1000000000000 1622000 coprimePrimeBlock161 = ((426693389,690000853387811),690) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock161_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 1612000 then 0 else
      if 1622000 ≤ completePrimeRungs[k.val]! then ((426693389,690000853387811),690) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock161) = completePrimeBlockValues161[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock161_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock161 = completePrimeBlockValues161[k.val]! := by
  rw [primeSummary_clip completePrimeBlock161_range,completePrimeBlock161_full_summary]
  exact completePrimeBlock161_clipped_summaries k

def completePrimeBlockValues162 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((434544218,707000869089481),707), ((434544218,707000869089481),707), ((434544218,707000869089481),707)]

theorem completePrimeBlock162_range : ∀ p ∈ coprimePrimeBlock162, 1622000 < p ∧ p ≤ 1632000 := by decide +kernel

theorem completePrimeBlock162_full_summary :
    primeSummary 1000000000000 1632000 coprimePrimeBlock162 = ((434544218,707000869089481),707) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock162_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 1622000 then 0 else
      if 1632000 ≤ completePrimeRungs[k.val]! then ((434544218,707000869089481),707) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock162) = completePrimeBlockValues162[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock162_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock162 = completePrimeBlockValues162[k.val]! := by
  rw [primeSummary_clip completePrimeBlock162_range,completePrimeBlock162_full_summary]
  exact completePrimeBlock162_clipped_summaries k

def completePrimeBlockValues163 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((417886673,684000835774373),684), ((417886673,684000835774373),684), ((417886673,684000835774373),684)]

theorem completePrimeBlock163_range : ∀ p ∈ coprimePrimeBlock163, 1632000 < p ∧ p ≤ 1642000 := by decide +kernel

theorem completePrimeBlock163_full_summary :
    primeSummary 1000000000000 1642000 coprimePrimeBlock163 = ((417886673,684000835774373),684) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock163_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 1632000 then 0 else
      if 1642000 ≤ completePrimeRungs[k.val]! then ((417886673,684000835774373),684) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock163) = completePrimeBlockValues163[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock163_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock163 = completePrimeBlockValues163[k.val]! := by
  rw [primeSummary_clip completePrimeBlock163_range,completePrimeBlock163_full_summary]
  exact completePrimeBlock163_clipped_summaries k

def completePrimeBlockValues164 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((425032337,700000850065722),700), ((425032337,700000850065722),700), ((425032337,700000850065722),700)]

theorem completePrimeBlock164_range : ∀ p ∈ coprimePrimeBlock164, 1642000 < p ∧ p ≤ 1652000 := by decide +kernel

theorem completePrimeBlock164_full_summary :
    primeSummary 1000000000000 1652000 coprimePrimeBlock164 = ((425032337,700000850065722),700) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock164_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 1642000 then 0 else
      if 1652000 ≤ completePrimeRungs[k.val]! then ((425032337,700000850065722),700) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock164) = completePrimeBlockValues164[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock164_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock164 = completePrimeBlockValues164[k.val]! := by
  rw [primeSummary_clip completePrimeBlock164_range,completePrimeBlock164_full_summary]
  exact completePrimeBlock164_clipped_summaries k

def completePrimeBlockValues165 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((420673270,697000841347560),697), ((420673270,697000841347560),697), ((420673270,697000841347560),697)]

theorem completePrimeBlock165_range : ∀ p ∈ coprimePrimeBlock165, 1652000 < p ∧ p ≤ 1662000 := by decide +kernel

theorem completePrimeBlock165_full_summary :
    primeSummary 1000000000000 1662000 coprimePrimeBlock165 = ((420673270,697000841347560),697) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock165_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 1652000 then 0 else
      if 1662000 ≤ completePrimeRungs[k.val]! then ((420673270,697000841347560),697) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock165) = completePrimeBlockValues165[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock165_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock165 = completePrimeBlockValues165[k.val]! := by
  rw [primeSummary_clip completePrimeBlock165_range,completePrimeBlock165_full_summary]
  exact completePrimeBlock165_clipped_summaries k

def completePrimeBlockValues166 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((425922323,710000851845718),710), ((425922323,710000851845718),710), ((425922323,710000851845718),710)]

theorem completePrimeBlock166_range : ∀ p ∈ coprimePrimeBlock166, 1662000 < p ∧ p ≤ 1672000 := by decide +kernel

theorem completePrimeBlock166_full_summary :
    primeSummary 1000000000000 1672000 coprimePrimeBlock166 = ((425922323,710000851845718),710) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock166_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 1662000 then 0 else
      if 1672000 ≤ completePrimeRungs[k.val]! then ((425922323,710000851845718),710) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock166) = completePrimeBlockValues166[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock166_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock166 = completePrimeBlockValues166[k.val]! := by
  rw [primeSummary_clip completePrimeBlock166_range,completePrimeBlock166_full_summary]
  exact completePrimeBlock166_clipped_summaries k

def completePrimeBlockValues167 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((425757395,714000851515858),714), ((425757395,714000851515858),714), ((425757395,714000851515858),714)]

theorem completePrimeBlock167_range : ∀ p ∈ coprimePrimeBlock167, 1672000 < p ∧ p ≤ 1682000 := by decide +kernel

theorem completePrimeBlock167_full_summary :
    primeSummary 1000000000000 1682000 coprimePrimeBlock167 = ((425757395,714000851515858),714) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock167_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 1672000 then 0 else
      if 1682000 ≤ completePrimeRungs[k.val]! then ((425757395,714000851515858),714) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock167) = completePrimeBlockValues167[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock167_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock167 = completePrimeBlockValues167[k.val]! := by
  rw [primeSummary_clip completePrimeBlock167_range,completePrimeBlock167_full_summary]
  exact completePrimeBlock167_clipped_summaries k

def completePrimeBlockValues168 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((401290908,677000802582836),677), ((401290908,677000802582836),677), ((401290908,677000802582836),677)]

theorem completePrimeBlock168_range : ∀ p ∈ coprimePrimeBlock168, 1682000 < p ∧ p ≤ 1692000 := by decide +kernel

theorem completePrimeBlock168_full_summary :
    primeSummary 1000000000000 1692000 coprimePrimeBlock168 = ((401290908,677000802582836),677) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock168_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 1682000 then 0 else
      if 1692000 ≤ completePrimeRungs[k.val]! then ((401290908,677000802582836),677) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock168) = completePrimeBlockValues168[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock168_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock168 = completePrimeBlockValues168[k.val]! := by
  rw [primeSummary_clip completePrimeBlock168_range,completePrimeBlock168_full_summary]
  exact completePrimeBlock168_clipped_summaries k

def completePrimeBlockValues169 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((424256564,720000848514207),720), ((424256564,720000848514207),720), ((424256564,720000848514207),720)]

theorem completePrimeBlock169_range : ∀ p ∈ coprimePrimeBlock169, 1692000 < p ∧ p ≤ 1702000 := by decide +kernel

theorem completePrimeBlock169_full_summary :
    primeSummary 1000000000000 1702000 coprimePrimeBlock169 = ((424256564,720000848514207),720) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock169_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 1692000 then 0 else
      if 1702000 ≤ completePrimeRungs[k.val]! then ((424256564,720000848514207),720) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock169) = completePrimeBlockValues169[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock169_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock169 = completePrimeBlockValues169[k.val]! := by
  rw [primeSummary_clip completePrimeBlock169_range,completePrimeBlock169_full_summary]
  exact completePrimeBlock169_clipped_summaries k

def completePrimeGroupBlockValues16 : Array (Array ((ℕ × ℕ) × ℕ)) := #[completePrimeBlockValues160, completePrimeBlockValues161, completePrimeBlockValues162, completePrimeBlockValues163, completePrimeBlockValues164, completePrimeBlockValues165, completePrimeBlockValues166, completePrimeBlockValues167, completePrimeBlockValues168, completePrimeBlockValues169]
def completePrimeGroupValues16 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((4247016398,7014008494043294),7014), ((4247016398,7014008494043294),7014), ((4247016398,7014008494043294),7014)]

theorem completePrimeGroup16_summary_arithmetic : ∀ k : Fin 15,
    ((List.range 10).map (fun i => completePrimeGroupBlockValues16[i]![k.val]!)).sum =
      completePrimeGroupValues16[k.val]! := by decide +kernel

theorem completePrimeGroup16_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeGroupList16 = completePrimeGroupValues16[k.val]! := by
  have h : ∀ i : Fin 10,
      primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeGroupBlocks16[i.val]! =
        completePrimeGroupBlockValues16[i.val]![k.val]! := by
    exact (Fin.cases (completePrimeBlock160_summaries k) (Fin.cases (completePrimeBlock161_summaries k) (Fin.cases (completePrimeBlock162_summaries k) (Fin.cases (completePrimeBlock163_summaries k) (Fin.cases (completePrimeBlock164_summaries k) (Fin.cases (completePrimeBlock165_summaries k) (Fin.cases (completePrimeBlock166_summaries k) (Fin.cases (completePrimeBlock167_summaries k) (Fin.cases (completePrimeBlock168_summaries k) (Fin.cases (completePrimeBlock169_summaries k) (fun i => Fin.elim0 i)))))))))))
  unfold coprimePrimeGroupList16
  rw [primeSummary_flatMap]
  trans ((List.range 10).map (fun i => completePrimeGroupBlockValues16[i]![k.val]!)).sum
  · congr 1
    apply List.map_congr_left
    intro i hi
    exact h ⟨i,List.mem_range.mp hi⟩
  · exact completePrimeGroup16_summary_arithmetic k

end BrunTitchmarsh
