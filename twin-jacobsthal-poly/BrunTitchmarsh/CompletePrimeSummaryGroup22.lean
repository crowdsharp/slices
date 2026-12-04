import BrunTitchmarsh.CompletePrimeSummaryData
import BrunTitchmarsh.CoprimePrimeGroup22

set_option Elab.async false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
namespace BrunTitchmarsh

attribute [local irreducible] primeSummary

def completePrimeBlockValues220 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((317625624,701000635252308),701), ((317625624,701000635252308),701)]

theorem completePrimeBlock220_range : ∀ p ∈ coprimePrimeBlock220, 2202000 < p ∧ p ≤ 2212000 := by decide +kernel

theorem completePrimeBlock220_full_summary :
    primeSummary 1000000000000 2212000 coprimePrimeBlock220 = ((317625624,701000635252308),701) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock220_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 2202000 then 0 else
      if 2212000 ≤ completePrimeRungs[k.val]! then ((317625624,701000635252308),701) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock220) = completePrimeBlockValues220[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock220_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock220 = completePrimeBlockValues220[k.val]! := by
  rw [primeSummary_clip completePrimeBlock220_range,completePrimeBlock220_full_summary]
  exact completePrimeBlock220_clipped_summaries k

def completePrimeBlockValues221 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((294091418,652000588183819),652), ((294091418,652000588183819),652)]

theorem completePrimeBlock221_range : ∀ p ∈ coprimePrimeBlock221, 2212000 < p ∧ p ≤ 2222000 := by decide +kernel

theorem completePrimeBlock221_full_summary :
    primeSummary 1000000000000 2222000 coprimePrimeBlock221 = ((294091418,652000588183819),652) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock221_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 2212000 then 0 else
      if 2222000 ≤ completePrimeRungs[k.val]! then ((294091418,652000588183819),652) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock221) = completePrimeBlockValues221[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock221_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock221 = completePrimeBlockValues221[k.val]! := by
  rw [primeSummary_clip completePrimeBlock221_range,completePrimeBlock221_full_summary]
  exact completePrimeBlock221_clipped_summaries k

def completePrimeBlockValues222 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((313879023,699000627759100),699), ((313879023,699000627759100),699)]

theorem completePrimeBlock222_range : ∀ p ∈ coprimePrimeBlock222, 2222000 < p ∧ p ≤ 2232000 := by decide +kernel

theorem completePrimeBlock222_full_summary :
    primeSummary 1000000000000 2232000 coprimePrimeBlock222 = ((313879023,699000627759100),699) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock222_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 2222000 then 0 else
      if 2232000 ≤ completePrimeRungs[k.val]! then ((313879023,699000627759100),699) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock222) = completePrimeBlockValues222[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock222_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock222 = completePrimeBlockValues222[k.val]! := by
  rw [primeSummary_clip completePrimeBlock222_range,completePrimeBlock222_full_summary]
  exact completePrimeBlock222_clipped_summaries k

def completePrimeBlockValues223 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((305771891,684000611544803),684), ((305771891,684000611544803),684)]

theorem completePrimeBlock223_range : ∀ p ∈ coprimePrimeBlock223, 2232000 < p ∧ p ≤ 2242000 := by decide +kernel

theorem completePrimeBlock223_full_summary :
    primeSummary 1000000000000 2242000 coprimePrimeBlock223 = ((305771891,684000611544803),684) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock223_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 2232000 then 0 else
      if 2242000 ≤ completePrimeRungs[k.val]! then ((305771891,684000611544803),684) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock223) = completePrimeBlockValues223[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock223_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock223 = completePrimeBlockValues223[k.val]! := by
  rw [primeSummary_clip completePrimeBlock223_range,completePrimeBlock223_full_summary]
  exact completePrimeBlock223_clipped_summaries k

def completePrimeBlockValues224 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((298623035,671000597247059),671), ((298623035,671000597247059),671)]

theorem completePrimeBlock224_range : ∀ p ∈ coprimePrimeBlock224, 2242000 < p ∧ p ≤ 2252000 := by decide +kernel

theorem completePrimeBlock224_full_summary :
    primeSummary 1000000000000 2252000 coprimePrimeBlock224 = ((298623035,671000597247059),671) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock224_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 2242000 then 0 else
      if 2252000 ≤ completePrimeRungs[k.val]! then ((298623035,671000597247059),671) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock224) = completePrimeBlockValues224[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock224_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock224 = completePrimeBlockValues224[k.val]! := by
  rw [primeSummary_clip completePrimeBlock224_range,completePrimeBlock224_full_summary]
  exact completePrimeBlock224_clipped_summaries k

def completePrimeBlockValues225 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((312803592,706000625608223),706), ((312803592,706000625608223),706)]

theorem completePrimeBlock225_range : ∀ p ∈ coprimePrimeBlock225, 2252000 < p ∧ p ≤ 2262000 := by decide +kernel

theorem completePrimeBlock225_full_summary :
    primeSummary 1000000000000 2262000 coprimePrimeBlock225 = ((312803592,706000625608223),706) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock225_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 2252000 then 0 else
      if 2262000 ≤ completePrimeRungs[k.val]! then ((312803592,706000625608223),706) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock225) = completePrimeBlockValues225[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock225_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock225 = completePrimeBlockValues225[k.val]! := by
  rw [primeSummary_clip completePrimeBlock225_range,completePrimeBlock225_full_summary]
  exact completePrimeBlock225_clipped_summaries k

def completePrimeBlockValues226 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((311852477,707000623706016),707), ((311852477,707000623706016),707)]

theorem completePrimeBlock226_range : ∀ p ∈ coprimePrimeBlock226, 2262000 < p ∧ p ≤ 2272000 := by decide +kernel

theorem completePrimeBlock226_full_summary :
    primeSummary 1000000000000 2272000 coprimePrimeBlock226 = ((311852477,707000623706016),707) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock226_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 2262000 then 0 else
      if 2272000 ≤ completePrimeRungs[k.val]! then ((311852477,707000623706016),707) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock226) = completePrimeBlockValues226[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock226_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock226 = completePrimeBlockValues226[k.val]! := by
  rw [primeSummary_clip completePrimeBlock226_range,completePrimeBlock226_full_summary]
  exact completePrimeBlock226_clipped_summaries k

def completePrimeBlockValues227 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((296456749,675000592914493),675), ((296456749,675000592914493),675)]

theorem completePrimeBlock227_range : ∀ p ∈ coprimePrimeBlock227, 2272000 < p ∧ p ≤ 2282000 := by decide +kernel

theorem completePrimeBlock227_full_summary :
    primeSummary 1000000000000 2282000 coprimePrimeBlock227 = ((296456749,675000592914493),675) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock227_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 2272000 then 0 else
      if 2282000 ≤ completePrimeRungs[k.val]! then ((296456749,675000592914493),675) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock227) = completePrimeBlockValues227[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock227_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock227 = completePrimeBlockValues227[k.val]! := by
  rw [primeSummary_clip completePrimeBlock227_range,completePrimeBlock227_full_summary]
  exact completePrimeBlock227_clipped_summaries k

def completePrimeBlockValues228 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((292945885,670000585892791),670), ((292945885,670000585892791),670)]

theorem completePrimeBlock228_range : ∀ p ∈ coprimePrimeBlock228, 2282000 < p ∧ p ≤ 2292000 := by decide +kernel

theorem completePrimeBlock228_full_summary :
    primeSummary 1000000000000 2292000 coprimePrimeBlock228 = ((292945885,670000585892791),670) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock228_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 2282000 then 0 else
      if 2292000 ≤ completePrimeRungs[k.val]! then ((292945885,670000585892791),670) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock228) = completePrimeBlockValues228[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock228_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock228 = completePrimeBlockValues228[k.val]! := by
  rw [primeSummary_clip completePrimeBlock228_range,completePrimeBlock228_full_summary]
  exact completePrimeBlock228_clipped_summaries k

def completePrimeBlockValues229 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((302554722,695000605110491),695), ((302554722,695000605110491),695)]

theorem completePrimeBlock229_range : ∀ p ∈ coprimePrimeBlock229, 2292000 < p ∧ p ≤ 2302000 := by decide +kernel

theorem completePrimeBlock229_full_summary :
    primeSummary 1000000000000 2302000 coprimePrimeBlock229 = ((302554722,695000605110491),695) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock229_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 2292000 then 0 else
      if 2302000 ≤ completePrimeRungs[k.val]! then ((302554722,695000605110491),695) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock229) = completePrimeBlockValues229[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock229_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock229 = completePrimeBlockValues229[k.val]! := by
  rw [primeSummary_clip completePrimeBlock229_range,completePrimeBlock229_full_summary]
  exact completePrimeBlock229_clipped_summaries k

def completePrimeGroupBlockValues22 : Array (Array ((ℕ × ℕ) × ℕ)) := #[completePrimeBlockValues220, completePrimeBlockValues221, completePrimeBlockValues222, completePrimeBlockValues223, completePrimeBlockValues224, completePrimeBlockValues225, completePrimeBlockValues226, completePrimeBlockValues227, completePrimeBlockValues228, completePrimeBlockValues229]
def completePrimeGroupValues22 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((3046604416,6860006093219103),6860), ((3046604416,6860006093219103),6860)]

theorem completePrimeGroup22_summary_arithmetic : ∀ k : Fin 15,
    ((List.range 10).map (fun i => completePrimeGroupBlockValues22[i]![k.val]!)).sum =
      completePrimeGroupValues22[k.val]! := by decide +kernel

theorem completePrimeGroup22_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeGroupList22 = completePrimeGroupValues22[k.val]! := by
  have h : ∀ i : Fin 10,
      primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeGroupBlocks22[i.val]! =
        completePrimeGroupBlockValues22[i.val]![k.val]! := by
    exact (Fin.cases (completePrimeBlock220_summaries k) (Fin.cases (completePrimeBlock221_summaries k) (Fin.cases (completePrimeBlock222_summaries k) (Fin.cases (completePrimeBlock223_summaries k) (Fin.cases (completePrimeBlock224_summaries k) (Fin.cases (completePrimeBlock225_summaries k) (Fin.cases (completePrimeBlock226_summaries k) (Fin.cases (completePrimeBlock227_summaries k) (Fin.cases (completePrimeBlock228_summaries k) (Fin.cases (completePrimeBlock229_summaries k) (fun i => Fin.elim0 i)))))))))))
  unfold coprimePrimeGroupList22
  rw [primeSummary_flatMap]
  trans ((List.range 10).map (fun i => completePrimeGroupBlockValues22[i]![k.val]!)).sum
  · congr 1
    apply List.map_congr_left
    intro i hi
    exact h ⟨i,List.mem_range.mp hi⟩
  · exact completePrimeGroup22_summary_arithmetic k

end BrunTitchmarsh
