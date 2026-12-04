import BrunTitchmarsh.CompletePrimeSummaryData
import BrunTitchmarsh.CoprimePrimeGroup17

set_option Elab.async false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
namespace BrunTitchmarsh

attribute [local irreducible] primeSummary

def completePrimeBlockValues170 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((402441473,687000804883956),687), ((402441473,687000804883956),687), ((402441473,687000804883956),687)]

theorem completePrimeBlock170_range : ∀ p ∈ coprimePrimeBlock170, 1702000 < p ∧ p ≤ 1712000 := by decide +kernel

theorem completePrimeBlock170_full_summary :
    primeSummary 1000000000000 1712000 coprimePrimeBlock170 = ((402441473,687000804883956),687) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock170_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 1702000 then 0 else
      if 1712000 ≤ completePrimeRungs[k.val]! then ((402441473,687000804883956),687) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock170) = completePrimeBlockValues170[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock170_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock170 = completePrimeBlockValues170[k.val]! := by
  rw [primeSummary_clip completePrimeBlock170_range,completePrimeBlock170_full_summary]
  exact completePrimeBlock170_clipped_summaries k

def completePrimeBlockValues171 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((399520451,686000799041937),686), ((399520451,686000799041937),686), ((399520451,686000799041937),686)]

theorem completePrimeBlock171_range : ∀ p ∈ coprimePrimeBlock171, 1712000 < p ∧ p ≤ 1722000 := by decide +kernel

theorem completePrimeBlock171_full_summary :
    primeSummary 1000000000000 1722000 coprimePrimeBlock171 = ((399520451,686000799041937),686) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock171_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 1712000 then 0 else
      if 1722000 ≤ completePrimeRungs[k.val]! then ((399520451,686000799041937),686) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock171) = completePrimeBlockValues171[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock171_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock171 = completePrimeBlockValues171[k.val]! := by
  rw [primeSummary_clip completePrimeBlock171_range,completePrimeBlock171_full_summary]
  exact completePrimeBlock171_clipped_summaries k

def completePrimeBlockValues172 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((393742919,680000787486855),680), ((393742919,680000787486855),680), ((393742919,680000787486855),680)]

theorem completePrimeBlock172_range : ∀ p ∈ coprimePrimeBlock172, 1722000 < p ∧ p ≤ 1732000 := by decide +kernel

theorem completePrimeBlock172_full_summary :
    primeSummary 1000000000000 1732000 coprimePrimeBlock172 = ((393742919,680000787486855),680) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock172_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 1722000 then 0 else
      if 1732000 ≤ completePrimeRungs[k.val]! then ((393742919,680000787486855),680) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock172) = completePrimeBlockValues172[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock172_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock172 = completePrimeBlockValues172[k.val]! := by
  rw [primeSummary_clip completePrimeBlock172_range,completePrimeBlock172_full_summary]
  exact completePrimeBlock172_clipped_summaries k

def completePrimeBlockValues173 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((399537356,694000799075742),694), ((399537356,694000799075742),694), ((399537356,694000799075742),694)]

theorem completePrimeBlock173_range : ∀ p ∈ coprimePrimeBlock173, 1732000 < p ∧ p ≤ 1742000 := by decide +kernel

theorem completePrimeBlock173_full_summary :
    primeSummary 1000000000000 1742000 coprimePrimeBlock173 = ((399537356,694000799075742),694) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock173_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 1732000 then 0 else
      if 1742000 ≤ completePrimeRungs[k.val]! then ((399537356,694000799075742),694) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock173) = completePrimeBlockValues173[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock173_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock173 = completePrimeBlockValues173[k.val]! := by
  rw [primeSummary_clip completePrimeBlock173_range,completePrimeBlock173_full_summary]
  exact completePrimeBlock173_clipped_summaries k

def completePrimeBlockValues174 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((407539950,712000815080993),712), ((407539950,712000815080993),712), ((407539950,712000815080993),712)]

theorem completePrimeBlock174_range : ∀ p ∈ coprimePrimeBlock174, 1742000 < p ∧ p ≤ 1752000 := by decide +kernel

theorem completePrimeBlock174_full_summary :
    primeSummary 1000000000000 1752000 coprimePrimeBlock174 = ((407539950,712000815080993),712) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock174_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 1742000 then 0 else
      if 1752000 ≤ completePrimeRungs[k.val]! then ((407539950,712000815080993),712) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock174) = completePrimeBlockValues174[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock174_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock174 = completePrimeBlockValues174[k.val]! := by
  rw [primeSummary_clip completePrimeBlock174_range,completePrimeBlock174_full_summary]
  exact completePrimeBlock174_clipped_summaries k

def completePrimeBlockValues175 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((380797805,669000761596627),669), ((380797805,669000761596627),669), ((380797805,669000761596627),669)]

theorem completePrimeBlock175_range : ∀ p ∈ coprimePrimeBlock175, 1752000 < p ∧ p ≤ 1762000 := by decide +kernel

theorem completePrimeBlock175_full_summary :
    primeSummary 1000000000000 1762000 coprimePrimeBlock175 = ((380797805,669000761596627),669) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock175_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 1752000 then 0 else
      if 1762000 ≤ completePrimeRungs[k.val]! then ((380797805,669000761596627),669) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock175) = completePrimeBlockValues175[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock175_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock175 = completePrimeBlockValues175[k.val]! := by
  rw [primeSummary_clip completePrimeBlock175_range,completePrimeBlock175_full_summary]
  exact completePrimeBlock175_clipped_summaries k

def completePrimeBlockValues176 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((388232037,686000776465119),686), ((388232037,686000776465119),686), ((388232037,686000776465119),686)]

theorem completePrimeBlock176_range : ∀ p ∈ coprimePrimeBlock176, 1762000 < p ∧ p ≤ 1772000 := by decide +kernel

theorem completePrimeBlock176_full_summary :
    primeSummary 1000000000000 1772000 coprimePrimeBlock176 = ((388232037,686000776465119),686) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock176_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 1762000 then 0 else
      if 1772000 ≤ completePrimeRungs[k.val]! then ((388232037,686000776465119),686) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock176) = completePrimeBlockValues176[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock176_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock176 = completePrimeBlockValues176[k.val]! := by
  rw [primeSummary_clip completePrimeBlock176_range,completePrimeBlock176_full_summary]
  exact completePrimeBlock176_clipped_summaries k

def completePrimeBlockValues177 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((401240964,713000802482998),713), ((401240964,713000802482998),713), ((401240964,713000802482998),713)]

theorem completePrimeBlock177_range : ∀ p ∈ coprimePrimeBlock177, 1772000 < p ∧ p ≤ 1782000 := by decide +kernel

theorem completePrimeBlock177_full_summary :
    primeSummary 1000000000000 1782000 coprimePrimeBlock177 = ((401240964,713000802482998),713) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock177_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 1772000 then 0 else
      if 1782000 ≤ completePrimeRungs[k.val]! then ((401240964,713000802482998),713) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock177) = completePrimeBlockValues177[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock177_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock177 = completePrimeBlockValues177[k.val]! := by
  rw [primeSummary_clip completePrimeBlock177_range,completePrimeBlock177_full_summary]
  exact completePrimeBlock177_clipped_summaries k

def completePrimeBlockValues178 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((385002621,688000770006269),688), ((385002621,688000770006269),688), ((385002621,688000770006269),688)]

theorem completePrimeBlock178_range : ∀ p ∈ coprimePrimeBlock178, 1782000 < p ∧ p ≤ 1792000 := by decide +kernel

theorem completePrimeBlock178_full_summary :
    primeSummary 1000000000000 1792000 coprimePrimeBlock178 = ((385002621,688000770006269),688) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock178_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 1782000 then 0 else
      if 1792000 ≤ completePrimeRungs[k.val]! then ((385002621,688000770006269),688) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock178) = completePrimeBlockValues178[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock178_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock178 = completePrimeBlockValues178[k.val]! := by
  rw [primeSummary_clip completePrimeBlock178_range,completePrimeBlock178_full_summary]
  exact completePrimeBlock178_clipped_summaries k

def completePrimeBlockValues179 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((392879656,706000785760380),706), ((392879656,706000785760380),706), ((392879656,706000785760380),706)]

theorem completePrimeBlock179_range : ∀ p ∈ coprimePrimeBlock179, 1792000 < p ∧ p ≤ 1802000 := by decide +kernel

theorem completePrimeBlock179_full_summary :
    primeSummary 1000000000000 1802000 coprimePrimeBlock179 = ((392879656,706000785760380),706) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock179_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 1792000 then 0 else
      if 1802000 ≤ completePrimeRungs[k.val]! then ((392879656,706000785760380),706) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock179) = completePrimeBlockValues179[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock179_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock179 = completePrimeBlockValues179[k.val]! := by
  rw [primeSummary_clip completePrimeBlock179_range,completePrimeBlock179_full_summary]
  exact completePrimeBlock179_clipped_summaries k

def completePrimeGroupBlockValues17 : Array (Array ((ℕ × ℕ) × ℕ)) := #[completePrimeBlockValues170, completePrimeBlockValues171, completePrimeBlockValues172, completePrimeBlockValues173, completePrimeBlockValues174, completePrimeBlockValues175, completePrimeBlockValues176, completePrimeBlockValues177, completePrimeBlockValues178, completePrimeBlockValues179]
def completePrimeGroupValues17 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((3950935232,6921007901880876),6921), ((3950935232,6921007901880876),6921), ((3950935232,6921007901880876),6921)]

theorem completePrimeGroup17_summary_arithmetic : ∀ k : Fin 15,
    ((List.range 10).map (fun i => completePrimeGroupBlockValues17[i]![k.val]!)).sum =
      completePrimeGroupValues17[k.val]! := by decide +kernel

theorem completePrimeGroup17_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeGroupList17 = completePrimeGroupValues17[k.val]! := by
  have h : ∀ i : Fin 10,
      primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeGroupBlocks17[i.val]! =
        completePrimeGroupBlockValues17[i.val]![k.val]! := by
    exact (Fin.cases (completePrimeBlock170_summaries k) (Fin.cases (completePrimeBlock171_summaries k) (Fin.cases (completePrimeBlock172_summaries k) (Fin.cases (completePrimeBlock173_summaries k) (Fin.cases (completePrimeBlock174_summaries k) (Fin.cases (completePrimeBlock175_summaries k) (Fin.cases (completePrimeBlock176_summaries k) (Fin.cases (completePrimeBlock177_summaries k) (Fin.cases (completePrimeBlock178_summaries k) (Fin.cases (completePrimeBlock179_summaries k) (fun i => Fin.elim0 i)))))))))))
  unfold coprimePrimeGroupList17
  rw [primeSummary_flatMap]
  trans ((List.range 10).map (fun i => completePrimeGroupBlockValues17[i]![k.val]!)).sum
  · congr 1
    apply List.map_congr_left
    intro i hi
    exact h ⟨i,List.mem_range.mp hi⟩
  · exact completePrimeGroup17_summary_arithmetic k

end BrunTitchmarsh
