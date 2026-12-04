import BrunTitchmarsh.CompletePrimeSummaryData
import BrunTitchmarsh.CoprimePrimeGroup4

set_option Elab.async false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
namespace BrunTitchmarsh

attribute [local irreducible] primeSummary

def completePrimeBlockValues40 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((1884342141,767003768685439),767), ((1884342141,767003768685439),767), ((1884342141,767003768685439),767), ((1884342141,767003768685439),767), ((1884342141,767003768685439),767), ((1884342141,767003768685439),767), ((1884342141,767003768685439),767), ((1884342141,767003768685439),767), ((1884342141,767003768685439),767)]

theorem completePrimeBlock40_range : ∀ p ∈ coprimePrimeBlock40, 402000 < p ∧ p ≤ 412000 := by decide +kernel

theorem completePrimeBlock40_full_summary :
    primeSummary 1000000000000 412000 coprimePrimeBlock40 = ((1884342141,767003768685439),767) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock40_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 402000 then 0 else
      if 412000 ≤ completePrimeRungs[k.val]! then ((1884342141,767003768685439),767) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock40) = completePrimeBlockValues40[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock40_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock40 = completePrimeBlockValues40[k.val]! := by
  rw [primeSummary_clip completePrimeBlock40_range,completePrimeBlock40_full_summary]
  exact completePrimeBlock40_clipped_summaries k

def completePrimeBlockValues41 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((1846682890,770003693366927),770), ((1846682890,770003693366927),770), ((1846682890,770003693366927),770), ((1846682890,770003693366927),770), ((1846682890,770003693366927),770), ((1846682890,770003693366927),770), ((1846682890,770003693366927),770), ((1846682890,770003693366927),770), ((1846682890,770003693366927),770)]

theorem completePrimeBlock41_range : ∀ p ∈ coprimePrimeBlock41, 412000 < p ∧ p ≤ 422000 := by decide +kernel

theorem completePrimeBlock41_full_summary :
    primeSummary 1000000000000 422000 coprimePrimeBlock41 = ((1846682890,770003693366927),770) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock41_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 412000 then 0 else
      if 422000 ≤ completePrimeRungs[k.val]! then ((1846682890,770003693366927),770) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock41) = completePrimeBlockValues41[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock41_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock41 = completePrimeBlockValues41[k.val]! := by
  rw [primeSummary_clip completePrimeBlock41_range,completePrimeBlock41_full_summary]
  exact completePrimeBlock41_clipped_summaries k

def completePrimeBlockValues42 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((1824403316,779003648807795),779), ((1824403316,779003648807795),779), ((1824403316,779003648807795),779), ((1824403316,779003648807795),779), ((1824403316,779003648807795),779), ((1824403316,779003648807795),779), ((1824403316,779003648807795),779), ((1824403316,779003648807795),779), ((1824403316,779003648807795),779)]

theorem completePrimeBlock42_range : ∀ p ∈ coprimePrimeBlock42, 422000 < p ∧ p ≤ 432000 := by decide +kernel

theorem completePrimeBlock42_full_summary :
    primeSummary 1000000000000 432000 coprimePrimeBlock42 = ((1824403316,779003648807795),779) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock42_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 422000 then 0 else
      if 432000 ≤ completePrimeRungs[k.val]! then ((1824403316,779003648807795),779) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock42) = completePrimeBlockValues42[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock42_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock42 = completePrimeBlockValues42[k.val]! := by
  rw [primeSummary_clip completePrimeBlock42_range,completePrimeBlock42_full_summary]
  exact completePrimeBlock42_clipped_summaries k

def completePrimeBlockValues43 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((1774014654,775003548030472),775), ((1774014654,775003548030472),775), ((1774014654,775003548030472),775), ((1774014654,775003548030472),775), ((1774014654,775003548030472),775), ((1774014654,775003548030472),775), ((1774014654,775003548030472),775), ((1774014654,775003548030472),775), ((1774014654,775003548030472),775)]

theorem completePrimeBlock43_range : ∀ p ∈ coprimePrimeBlock43, 432000 < p ∧ p ≤ 442000 := by decide +kernel

theorem completePrimeBlock43_full_summary :
    primeSummary 1000000000000 442000 coprimePrimeBlock43 = ((1774014654,775003548030472),775) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock43_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 432000 then 0 else
      if 442000 ≤ completePrimeRungs[k.val]! then ((1774014654,775003548030472),775) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock43) = completePrimeBlockValues43[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock43_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock43 = completePrimeBlockValues43[k.val]! := by
  rw [primeSummary_clip completePrimeBlock43_range,completePrimeBlock43_full_summary]
  exact completePrimeBlock43_clipped_summaries k

def completePrimeBlockValues44 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((1749654550,782003499310265),782), ((1749654550,782003499310265),782), ((1749654550,782003499310265),782), ((1749654550,782003499310265),782), ((1749654550,782003499310265),782), ((1749654550,782003499310265),782), ((1749654550,782003499310265),782), ((1749654550,782003499310265),782), ((1749654550,782003499310265),782)]

theorem completePrimeBlock44_range : ∀ p ∈ coprimePrimeBlock44, 442000 < p ∧ p ≤ 452000 := by decide +kernel

theorem completePrimeBlock44_full_summary :
    primeSummary 1000000000000 452000 coprimePrimeBlock44 = ((1749654550,782003499310265),782) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock44_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 442000 then 0 else
      if 452000 ≤ completePrimeRungs[k.val]! then ((1749654550,782003499310265),782) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock44) = completePrimeBlockValues44[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock44_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock44 = completePrimeBlockValues44[k.val]! := by
  rw [primeSummary_clip completePrimeBlock44_range,completePrimeBlock44_full_summary]
  exact completePrimeBlock44_clipped_summaries k

def completePrimeBlockValues45 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((1597347812,730003194696707),730), ((1597347812,730003194696707),730), ((1597347812,730003194696707),730), ((1597347812,730003194696707),730), ((1597347812,730003194696707),730), ((1597347812,730003194696707),730), ((1597347812,730003194696707),730), ((1597347812,730003194696707),730), ((1597347812,730003194696707),730)]

theorem completePrimeBlock45_range : ∀ p ∈ coprimePrimeBlock45, 452000 < p ∧ p ≤ 462000 := by decide +kernel

theorem completePrimeBlock45_full_summary :
    primeSummary 1000000000000 462000 coprimePrimeBlock45 = ((1597347812,730003194696707),730) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock45_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 452000 then 0 else
      if 462000 ≤ completePrimeRungs[k.val]! then ((1597347812,730003194696707),730) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock45) = completePrimeBlockValues45[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock45_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock45 = completePrimeBlockValues45[k.val]! := by
  rw [primeSummary_clip completePrimeBlock45_range,completePrimeBlock45_full_summary]
  exact completePrimeBlock45_clipped_summaries k

def completePrimeBlockValues46 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((1678649276,784003357299722),784), ((1678649276,784003357299722),784), ((1678649276,784003357299722),784), ((1678649276,784003357299722),784), ((1678649276,784003357299722),784), ((1678649276,784003357299722),784), ((1678649276,784003357299722),784), ((1678649276,784003357299722),784), ((1678649276,784003357299722),784)]

theorem completePrimeBlock46_range : ∀ p ∈ coprimePrimeBlock46, 462000 < p ∧ p ≤ 472000 := by decide +kernel

theorem completePrimeBlock46_full_summary :
    primeSummary 1000000000000 472000 coprimePrimeBlock46 = ((1678649276,784003357299722),784) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock46_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 462000 then 0 else
      if 472000 ≤ completePrimeRungs[k.val]! then ((1678649276,784003357299722),784) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock46) = completePrimeBlockValues46[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock46_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock46 = completePrimeBlockValues46[k.val]! := by
  rw [primeSummary_clip completePrimeBlock46_range,completePrimeBlock46_full_summary]
  exact completePrimeBlock46_clipped_summaries k

def completePrimeBlockValues47 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((1618536674,772003237074512),772), ((1618536674,772003237074512),772), ((1618536674,772003237074512),772), ((1618536674,772003237074512),772), ((1618536674,772003237074512),772), ((1618536674,772003237074512),772), ((1618536674,772003237074512),772), ((1618536674,772003237074512),772), ((1618536674,772003237074512),772)]

theorem completePrimeBlock47_range : ∀ p ∈ coprimePrimeBlock47, 472000 < p ∧ p ≤ 482000 := by decide +kernel

theorem completePrimeBlock47_full_summary :
    primeSummary 1000000000000 482000 coprimePrimeBlock47 = ((1618536674,772003237074512),772) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock47_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 472000 then 0 else
      if 482000 ≤ completePrimeRungs[k.val]! then ((1618536674,772003237074512),772) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock47) = completePrimeBlockValues47[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock47_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock47 = completePrimeBlockValues47[k.val]! := by
  rw [primeSummary_clip completePrimeBlock47_range,completePrimeBlock47_full_summary]
  exact completePrimeBlock47_clipped_summaries k

def completePrimeBlockValues48 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((1560459188,760003120919533),760), ((1560459188,760003120919533),760), ((1560459188,760003120919533),760), ((1560459188,760003120919533),760), ((1560459188,760003120919533),760), ((1560459188,760003120919533),760), ((1560459188,760003120919533),760), ((1560459188,760003120919533),760), ((1560459188,760003120919533),760)]

theorem completePrimeBlock48_range : ∀ p ∈ coprimePrimeBlock48, 482000 < p ∧ p ≤ 492000 := by decide +kernel

theorem completePrimeBlock48_full_summary :
    primeSummary 1000000000000 492000 coprimePrimeBlock48 = ((1560459188,760003120919533),760) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock48_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 482000 then 0 else
      if 492000 ≤ completePrimeRungs[k.val]! then ((1560459188,760003120919533),760) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock48) = completePrimeBlockValues48[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock48_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock48 = completePrimeBlockValues48[k.val]! := by
  rw [primeSummary_clip completePrimeBlock48_range,completePrimeBlock48_full_summary]
  exact completePrimeBlock48_clipped_summaries k

def completePrimeBlockValues49 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((1245926469,618002491853856),618), ((1551337857,771003102676853),771), ((1551337857,771003102676853),771), ((1551337857,771003102676853),771), ((1551337857,771003102676853),771), ((1551337857,771003102676853),771), ((1551337857,771003102676853),771), ((1551337857,771003102676853),771), ((1551337857,771003102676853),771)]

theorem completePrimeBlock49_range : ∀ p ∈ coprimePrimeBlock49, 492000 < p ∧ p ≤ 502000 := by decide +kernel

theorem completePrimeBlock49_full_summary :
    primeSummary 1000000000000 502000 coprimePrimeBlock49 = ((1551337857,771003102676853),771) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock49_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 492000 then 0 else
      if 502000 ≤ completePrimeRungs[k.val]! then ((1551337857,771003102676853),771) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock49) = completePrimeBlockValues49[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock49_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock49 = completePrimeBlockValues49[k.val]! := by
  rw [primeSummary_clip completePrimeBlock49_range,completePrimeBlock49_full_summary]
  exact completePrimeBlock49_clipped_summaries k

def completePrimeGroupBlockValues4 : Array (Array ((ℕ × ℕ) × ℕ)) := #[completePrimeBlockValues40, completePrimeBlockValues41, completePrimeBlockValues42, completePrimeBlockValues43, completePrimeBlockValues44, completePrimeBlockValues45, completePrimeBlockValues46, completePrimeBlockValues47, completePrimeBlockValues48, completePrimeBlockValues49]
def completePrimeGroupValues4 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((16780016970,7537033560045228),7537), ((17085428358,7690034170868225),7690), ((17085428358,7690034170868225),7690), ((17085428358,7690034170868225),7690), ((17085428358,7690034170868225),7690), ((17085428358,7690034170868225),7690), ((17085428358,7690034170868225),7690), ((17085428358,7690034170868225),7690), ((17085428358,7690034170868225),7690)]

theorem completePrimeGroup4_summary_arithmetic : ∀ k : Fin 15,
    ((List.range 10).map (fun i => completePrimeGroupBlockValues4[i]![k.val]!)).sum =
      completePrimeGroupValues4[k.val]! := by decide +kernel

theorem completePrimeGroup4_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeGroupList4 = completePrimeGroupValues4[k.val]! := by
  have h : ∀ i : Fin 10,
      primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeGroupBlocks4[i.val]! =
        completePrimeGroupBlockValues4[i.val]![k.val]! := by
    exact (Fin.cases (completePrimeBlock40_summaries k) (Fin.cases (completePrimeBlock41_summaries k) (Fin.cases (completePrimeBlock42_summaries k) (Fin.cases (completePrimeBlock43_summaries k) (Fin.cases (completePrimeBlock44_summaries k) (Fin.cases (completePrimeBlock45_summaries k) (Fin.cases (completePrimeBlock46_summaries k) (Fin.cases (completePrimeBlock47_summaries k) (Fin.cases (completePrimeBlock48_summaries k) (Fin.cases (completePrimeBlock49_summaries k) (fun i => Fin.elim0 i)))))))))))
  unfold coprimePrimeGroupList4
  rw [primeSummary_flatMap]
  trans ((List.range 10).map (fun i => completePrimeGroupBlockValues4[i]![k.val]!)).sum
  · congr 1
    apply List.map_congr_left
    intro i hi
    exact h ⟨i,List.mem_range.mp hi⟩
  · exact completePrimeGroup4_summary_arithmetic k

end BrunTitchmarsh
