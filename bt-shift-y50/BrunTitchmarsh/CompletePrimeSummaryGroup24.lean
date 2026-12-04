import BrunTitchmarsh.CompletePrimeSummaryData
import BrunTitchmarsh.CoprimePrimeGroup24

set_option Elab.async false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
namespace BrunTitchmarsh

attribute [local irreducible] primeSummary

def completePrimeBlockValues240 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((276707193,666000553415380),666), ((276707193,666000553415380),666)]

theorem completePrimeBlock240_range : ∀ p ∈ coprimePrimeBlock240, 2402000 < p ∧ p ≤ 2412000 := by decide +kernel

theorem completePrimeBlock240_full_summary :
    primeSummary 1000000000000 2412000 coprimePrimeBlock240 = ((276707193,666000553415380),666) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock240_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 2402000 then 0 else
      if 2412000 ≤ completePrimeRungs[k.val]! then ((276707193,666000553415380),666) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock240) = completePrimeBlockValues240[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock240_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock240 = completePrimeBlockValues240[k.val]! := by
  rw [primeSummary_clip completePrimeBlock240_range,completePrimeBlock240_full_summary]
  exact completePrimeBlock240_clipped_summaries k

def completePrimeBlockValues241 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((290446809,702000580894687),702), ((290446809,702000580894687),702)]

theorem completePrimeBlock241_range : ∀ p ∈ coprimePrimeBlock241, 2412000 < p ∧ p ≤ 2422000 := by decide +kernel

theorem completePrimeBlock241_full_summary :
    primeSummary 1000000000000 2422000 coprimePrimeBlock241 = ((290446809,702000580894687),702) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock241_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 2412000 then 0 else
      if 2422000 ≤ completePrimeRungs[k.val]! then ((290446809,702000580894687),702) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock241) = completePrimeBlockValues241[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock241_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock241 = completePrimeBlockValues241[k.val]! := by
  rw [primeSummary_clip completePrimeBlock241_range,completePrimeBlock241_full_summary]
  exact completePrimeBlock241_clipped_summaries k

def completePrimeBlockValues242 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((275648749,669000551298503),669), ((275648749,669000551298503),669)]

theorem completePrimeBlock242_range : ∀ p ∈ coprimePrimeBlock242, 2422000 < p ∧ p ≤ 2432000 := by decide +kernel

theorem completePrimeBlock242_full_summary :
    primeSummary 1000000000000 2432000 coprimePrimeBlock242 = ((275648749,669000551298503),669) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock242_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 2422000 then 0 else
      if 2432000 ≤ completePrimeRungs[k.val]! then ((275648749,669000551298503),669) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock242) = completePrimeBlockValues242[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock242_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock242 = completePrimeBlockValues242[k.val]! := by
  rw [primeSummary_clip completePrimeBlock242_range,completePrimeBlock242_full_summary]
  exact completePrimeBlock242_clipped_summaries k

def completePrimeBlockValues243 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((274922625,670000549846255),670), ((274922625,670000549846255),670)]

theorem completePrimeBlock243_range : ∀ p ∈ coprimePrimeBlock243, 2432000 < p ∧ p ≤ 2442000 := by decide +kernel

theorem completePrimeBlock243_full_summary :
    primeSummary 1000000000000 2442000 coprimePrimeBlock243 = ((274922625,670000549846255),670) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock243_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 2432000 then 0 else
      if 2442000 ≤ completePrimeRungs[k.val]! then ((274922625,670000549846255),670) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock243) = completePrimeBlockValues243[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock243_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock243 = completePrimeBlockValues243[k.val]! := by
  rw [primeSummary_clip completePrimeBlock243_range,completePrimeBlock243_full_summary]
  exact completePrimeBlock243_clipped_summaries k

def completePrimeBlockValues244 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((279931294,685000559863688),685), ((279931294,685000559863688),685)]

theorem completePrimeBlock244_range : ∀ p ∈ coprimePrimeBlock244, 2442000 < p ∧ p ≤ 2452000 := by decide +kernel

theorem completePrimeBlock244_full_summary :
    primeSummary 1000000000000 2452000 coprimePrimeBlock244 = ((279931294,685000559863688),685) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock244_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 2442000 then 0 else
      if 2452000 ≤ completePrimeRungs[k.val]! then ((279931294,685000559863688),685) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock244) = completePrimeBlockValues244[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock244_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock244 = completePrimeBlockValues244[k.val]! := by
  rw [primeSummary_clip completePrimeBlock244_range,completePrimeBlock244_full_summary]
  exact completePrimeBlock244_clipped_summaries k

def completePrimeBlockValues245 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((283270311,696000566541645),696), ((283270311,696000566541645),696)]

theorem completePrimeBlock245_range : ∀ p ∈ coprimePrimeBlock245, 2452000 < p ∧ p ≤ 2462000 := by decide +kernel

theorem completePrimeBlock245_full_summary :
    primeSummary 1000000000000 2462000 coprimePrimeBlock245 = ((283270311,696000566541645),696) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock245_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 2452000 then 0 else
      if 2462000 ≤ completePrimeRungs[k.val]! then ((283270311,696000566541645),696) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock245) = completePrimeBlockValues245[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock245_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock245 = completePrimeBlockValues245[k.val]! := by
  rw [primeSummary_clip completePrimeBlock245_range,completePrimeBlock245_full_summary]
  exact completePrimeBlock245_clipped_summaries k

def completePrimeBlockValues246 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((269961147,666000539923292),666), ((269961147,666000539923292),666)]

theorem completePrimeBlock246_range : ∀ p ∈ coprimePrimeBlock246, 2462000 < p ∧ p ≤ 2472000 := by decide +kernel

theorem completePrimeBlock246_full_summary :
    primeSummary 1000000000000 2472000 coprimePrimeBlock246 = ((269961147,666000539923292),666) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock246_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 2462000 then 0 else
      if 2472000 ≤ completePrimeRungs[k.val]! then ((269961147,666000539923292),666) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock246) = completePrimeBlockValues246[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock246_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock246 = completePrimeBlockValues246[k.val]! := by
  rw [primeSummary_clip completePrimeBlock246_range,completePrimeBlock246_full_summary]
  exact completePrimeBlock246_clipped_summaries k

def completePrimeBlockValues247 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((270081911,669000540164827),669), ((270081911,669000540164827),669)]

theorem completePrimeBlock247_range : ∀ p ∈ coprimePrimeBlock247, 2472000 < p ∧ p ≤ 2482000 := by decide +kernel

theorem completePrimeBlock247_full_summary :
    primeSummary 1000000000000 2482000 coprimePrimeBlock247 = ((270081911,669000540164827),669) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock247_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 2472000 then 0 else
      if 2482000 ≤ completePrimeRungs[k.val]! then ((270081911,669000540164827),669) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock247) = completePrimeBlockValues247[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock247_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock247 = completePrimeBlockValues247[k.val]! := by
  rw [primeSummary_clip completePrimeBlock247_range,completePrimeBlock247_full_summary]
  exact completePrimeBlock247_clipped_summaries k

def completePrimeBlockValues248 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((273825307,681000547651642),681), ((273825307,681000547651642),681)]

theorem completePrimeBlock248_range : ∀ p ∈ coprimePrimeBlock248, 2482000 < p ∧ p ≤ 2492000 := by decide +kernel

theorem completePrimeBlock248_full_summary :
    primeSummary 1000000000000 2492000 coprimePrimeBlock248 = ((273825307,681000547651642),681) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock248_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 2482000 then 0 else
      if 2492000 ≤ completePrimeRungs[k.val]! then ((273825307,681000547651642),681) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock248) = completePrimeBlockValues248[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock248_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock248 = completePrimeBlockValues248[k.val]! := by
  rw [primeSummary_clip completePrimeBlock248_range,completePrimeBlock248_full_summary]
  exact completePrimeBlock248_clipped_summaries k

def completePrimeBlockValues249 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((217943122,544000435887058),544), ((269521972,673000539044944),673)]

theorem completePrimeBlock249_range : ∀ p ∈ coprimePrimeBlock249, 2492000 < p ∧ p ≤ 2502000 := by decide +kernel

theorem completePrimeBlock249_full_summary :
    primeSummary 1000000000000 2502000 coprimePrimeBlock249 = ((269521972,673000539044944),673) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock249_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 2492000 then 0 else
      if 2502000 ≤ completePrimeRungs[k.val]! then ((269521972,673000539044944),673) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock249) = completePrimeBlockValues249[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock249_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock249 = completePrimeBlockValues249[k.val]! := by
  rw [primeSummary_clip completePrimeBlock249_range,completePrimeBlock249_full_summary]
  exact completePrimeBlock249_clipped_summaries k

def completePrimeGroupBlockValues24 : Array (Array ((ℕ × ℕ) × ℕ)) := #[completePrimeBlockValues240, completePrimeBlockValues241, completePrimeBlockValues242, completePrimeBlockValues243, completePrimeBlockValues244, completePrimeBlockValues245, completePrimeBlockValues246, completePrimeBlockValues247, completePrimeBlockValues248, completePrimeBlockValues249]
def completePrimeGroupValues24 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((2712738468,6648005425486977),6648), ((2764317318,6777005528644863),6777)]

theorem completePrimeGroup24_summary_arithmetic : ∀ k : Fin 15,
    ((List.range 10).map (fun i => completePrimeGroupBlockValues24[i]![k.val]!)).sum =
      completePrimeGroupValues24[k.val]! := by decide +kernel

theorem completePrimeGroup24_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeGroupList24 = completePrimeGroupValues24[k.val]! := by
  have h : ∀ i : Fin 10,
      primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeGroupBlocks24[i.val]! =
        completePrimeGroupBlockValues24[i.val]![k.val]! := by
    exact (Fin.cases (completePrimeBlock240_summaries k) (Fin.cases (completePrimeBlock241_summaries k) (Fin.cases (completePrimeBlock242_summaries k) (Fin.cases (completePrimeBlock243_summaries k) (Fin.cases (completePrimeBlock244_summaries k) (Fin.cases (completePrimeBlock245_summaries k) (Fin.cases (completePrimeBlock246_summaries k) (Fin.cases (completePrimeBlock247_summaries k) (Fin.cases (completePrimeBlock248_summaries k) (Fin.cases (completePrimeBlock249_summaries k) (fun i => Fin.elim0 i)))))))))))
  unfold coprimePrimeGroupList24
  rw [primeSummary_flatMap]
  trans ((List.range 10).map (fun i => completePrimeGroupBlockValues24[i]![k.val]!)).sum
  · congr 1
    apply List.map_congr_left
    intro i hi
    exact h ⟨i,List.mem_range.mp hi⟩
  · exact completePrimeGroup24_summary_arithmetic k

end BrunTitchmarsh
