import BrunTitchmarsh.CompletePrimeSummaryData
import BrunTitchmarsh.CoprimePrimeGroup9

set_option Elab.async false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
namespace BrunTitchmarsh

attribute [local irreducible] primeSummary

def completePrimeBlockValues90 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((824631041,748001649263218),748), ((824631041,748001649263218),748), ((824631041,748001649263218),748), ((824631041,748001649263218),748), ((824631041,748001649263218),748), ((824631041,748001649263218),748)]

theorem completePrimeBlock90_range : ∀ p ∈ coprimePrimeBlock90, 902000 < p ∧ p ≤ 912000 := by decide +kernel

theorem completePrimeBlock90_full_summary :
    primeSummary 1000000000000 912000 coprimePrimeBlock90 = ((824631041,748001649263218),748) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock90_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 902000 then 0 else
      if 912000 ≤ completePrimeRungs[k.val]! then ((824631041,748001649263218),748) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock90) = completePrimeBlockValues90[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock90_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock90 = completePrimeBlockValues90[k.val]! := by
  rw [primeSummary_clip completePrimeBlock90_range,completePrimeBlock90_full_summary]
  exact completePrimeBlock90_clipped_summaries k

def completePrimeBlockValues91 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((773095711,709001546192462),709), ((773095711,709001546192462),709), ((773095711,709001546192462),709), ((773095711,709001546192462),709), ((773095711,709001546192462),709), ((773095711,709001546192462),709)]

theorem completePrimeBlock91_range : ∀ p ∈ coprimePrimeBlock91, 912000 < p ∧ p ≤ 922000 := by decide +kernel

theorem completePrimeBlock91_full_summary :
    primeSummary 1000000000000 922000 coprimePrimeBlock91 = ((773095711,709001546192462),709) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock91_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 912000 then 0 else
      if 922000 ≤ completePrimeRungs[k.val]! then ((773095711,709001546192462),709) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock91) = completePrimeBlockValues91[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock91_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock91 = completePrimeBlockValues91[k.val]! := by
  rw [primeSummary_clip completePrimeBlock91_range,completePrimeBlock91_full_summary]
  exact completePrimeBlock91_clipped_summaries k

def completePrimeBlockValues92 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((791896015,734001583793100),734), ((791896015,734001583793100),734), ((791896015,734001583793100),734), ((791896015,734001583793100),734), ((791896015,734001583793100),734), ((791896015,734001583793100),734)]

theorem completePrimeBlock92_range : ∀ p ∈ coprimePrimeBlock92, 922000 < p ∧ p ≤ 932000 := by decide +kernel

theorem completePrimeBlock92_full_summary :
    primeSummary 1000000000000 932000 coprimePrimeBlock92 = ((791896015,734001583793100),734) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock92_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 922000 then 0 else
      if 932000 ≤ completePrimeRungs[k.val]! then ((791896015,734001583793100),734) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock92) = completePrimeBlockValues92[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock92_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock92 = completePrimeBlockValues92[k.val]! := by
  rw [primeSummary_clip completePrimeBlock92_range,completePrimeBlock92_full_summary]
  exact completePrimeBlock92_clipped_summaries k

def completePrimeBlockValues93 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((776942370,728001553885834),728), ((776942370,728001553885834),728), ((776942370,728001553885834),728), ((776942370,728001553885834),728), ((776942370,728001553885834),728), ((776942370,728001553885834),728)]

theorem completePrimeBlock93_range : ∀ p ∈ coprimePrimeBlock93, 932000 < p ∧ p ≤ 942000 := by decide +kernel

theorem completePrimeBlock93_full_summary :
    primeSummary 1000000000000 942000 coprimePrimeBlock93 = ((776942370,728001553885834),728) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock93_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 932000 then 0 else
      if 942000 ≤ completePrimeRungs[k.val]! then ((776942370,728001553885834),728) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock93) = completePrimeBlockValues93[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock93_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock93 = completePrimeBlockValues93[k.val]! := by
  rw [primeSummary_clip completePrimeBlock93_range,completePrimeBlock93_full_summary]
  exact completePrimeBlock93_clipped_summaries k

def completePrimeBlockValues94 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((752913404,713001505827890),713), ((752913404,713001505827890),713), ((752913404,713001505827890),713), ((752913404,713001505827890),713), ((752913404,713001505827890),713), ((752913404,713001505827890),713)]

theorem completePrimeBlock94_range : ∀ p ∈ coprimePrimeBlock94, 942000 < p ∧ p ≤ 952000 := by decide +kernel

theorem completePrimeBlock94_full_summary :
    primeSummary 1000000000000 952000 coprimePrimeBlock94 = ((752913404,713001505827890),713) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock94_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 942000 then 0 else
      if 952000 ≤ completePrimeRungs[k.val]! then ((752913404,713001505827890),713) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock94) = completePrimeBlockValues94[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock94_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock94 = completePrimeBlockValues94[k.val]! := by
  rw [primeSummary_clip completePrimeBlock94_range,completePrimeBlock94_full_summary]
  exact completePrimeBlock94_clipped_summaries k

def completePrimeBlockValues95 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((753340840,721001506682784),721), ((753340840,721001506682784),721), ((753340840,721001506682784),721), ((753340840,721001506682784),721), ((753340840,721001506682784),721), ((753340840,721001506682784),721)]

theorem completePrimeBlock95_range : ∀ p ∈ coprimePrimeBlock95, 952000 < p ∧ p ≤ 962000 := by decide +kernel

theorem completePrimeBlock95_full_summary :
    primeSummary 1000000000000 962000 coprimePrimeBlock95 = ((753340840,721001506682784),721) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock95_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 952000 then 0 else
      if 962000 ≤ completePrimeRungs[k.val]! then ((753340840,721001506682784),721) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock95) = completePrimeBlockValues95[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock95_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock95 = completePrimeBlockValues95[k.val]! := by
  rw [primeSummary_clip completePrimeBlock95_range,completePrimeBlock95_full_summary]
  exact completePrimeBlock95_clipped_summaries k

def completePrimeBlockValues96 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((754872747,730001509746577),730), ((754872747,730001509746577),730), ((754872747,730001509746577),730), ((754872747,730001509746577),730), ((754872747,730001509746577),730), ((754872747,730001509746577),730)]

theorem completePrimeBlock96_range : ∀ p ∈ coprimePrimeBlock96, 962000 < p ∧ p ≤ 972000 := by decide +kernel

theorem completePrimeBlock96_full_summary :
    primeSummary 1000000000000 972000 coprimePrimeBlock96 = ((754872747,730001509746577),730) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock96_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 962000 then 0 else
      if 972000 ≤ completePrimeRungs[k.val]! then ((754872747,730001509746577),730) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock96) = completePrimeBlockValues96[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock96_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock96 = completePrimeBlockValues96[k.val]! := by
  rw [primeSummary_clip completePrimeBlock96_range,completePrimeBlock96_full_summary]
  exact completePrimeBlock96_clipped_summaries k

def completePrimeBlockValues97 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((721639665,705001443280384),705), ((721639665,705001443280384),705), ((721639665,705001443280384),705), ((721639665,705001443280384),705), ((721639665,705001443280384),705), ((721639665,705001443280384),705)]

theorem completePrimeBlock97_range : ∀ p ∈ coprimePrimeBlock97, 972000 < p ∧ p ≤ 982000 := by decide +kernel

theorem completePrimeBlock97_full_summary :
    primeSummary 1000000000000 982000 coprimePrimeBlock97 = ((721639665,705001443280384),705) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock97_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 972000 then 0 else
      if 982000 ≤ completePrimeRungs[k.val]! then ((721639665,705001443280384),705) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock97) = completePrimeBlockValues97[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock97_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock97 = completePrimeBlockValues97[k.val]! := by
  rw [primeSummary_clip completePrimeBlock97_range,completePrimeBlock97_full_summary]
  exact completePrimeBlock97_clipped_summaries k

def completePrimeBlockValues98 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((727422733,718001454846534),718), ((727422733,718001454846534),718), ((727422733,718001454846534),718), ((727422733,718001454846534),718), ((727422733,718001454846534),718), ((727422733,718001454846534),718)]

theorem completePrimeBlock98_range : ∀ p ∈ coprimePrimeBlock98, 982000 < p ∧ p ≤ 992000 := by decide +kernel

theorem completePrimeBlock98_full_summary :
    primeSummary 1000000000000 992000 coprimePrimeBlock98 = ((727422733,718001454846534),718) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock98_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 982000 then 0 else
      if 992000 ≤ completePrimeRungs[k.val]! then ((727422733,718001454846534),718) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock98) = completePrimeBlockValues98[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock98_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock98 = completePrimeBlockValues98[k.val]! := by
  rw [primeSummary_clip completePrimeBlock98_range,completePrimeBlock98_full_summary]
  exact completePrimeBlock98_clipped_summaries k

def completePrimeBlockValues99 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((573275280,571001146551408),571), ((725125016,723001450251088),723), ((725125016,723001450251088),723), ((725125016,723001450251088),723), ((725125016,723001450251088),723), ((725125016,723001450251088),723)]

theorem completePrimeBlock99_range : ∀ p ∈ coprimePrimeBlock99, 992000 < p ∧ p ≤ 1002000 := by decide +kernel

theorem completePrimeBlock99_full_summary :
    primeSummary 1000000000000 1002000 coprimePrimeBlock99 = ((725125016,723001450251088),723) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock99_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 992000 then 0 else
      if 1002000 ≤ completePrimeRungs[k.val]! then ((725125016,723001450251088),723) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock99) = completePrimeBlockValues99[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock99_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock99 = completePrimeBlockValues99[k.val]! := by
  rw [primeSummary_clip completePrimeBlock99_range,completePrimeBlock99_full_summary]
  exact completePrimeBlock99_clipped_summaries k

def completePrimeGroupBlockValues9 : Array (Array ((ℕ × ℕ) × ℕ)) := #[completePrimeBlockValues90, completePrimeBlockValues91, completePrimeBlockValues92, completePrimeBlockValues93, completePrimeBlockValues94, completePrimeBlockValues95, completePrimeBlockValues96, completePrimeBlockValues97, completePrimeBlockValues98, completePrimeBlockValues99]
def completePrimeGroupValues9 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((7450029806,7077014900070191),7077), ((7601879542,7229015203769871),7229), ((7601879542,7229015203769871),7229), ((7601879542,7229015203769871),7229), ((7601879542,7229015203769871),7229), ((7601879542,7229015203769871),7229)]

theorem completePrimeGroup9_summary_arithmetic : ∀ k : Fin 15,
    ((List.range 10).map (fun i => completePrimeGroupBlockValues9[i]![k.val]!)).sum =
      completePrimeGroupValues9[k.val]! := by decide +kernel

theorem completePrimeGroup9_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeGroupList9 = completePrimeGroupValues9[k.val]! := by
  have h : ∀ i : Fin 10,
      primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeGroupBlocks9[i.val]! =
        completePrimeGroupBlockValues9[i.val]![k.val]! := by
    exact (Fin.cases (completePrimeBlock90_summaries k) (Fin.cases (completePrimeBlock91_summaries k) (Fin.cases (completePrimeBlock92_summaries k) (Fin.cases (completePrimeBlock93_summaries k) (Fin.cases (completePrimeBlock94_summaries k) (Fin.cases (completePrimeBlock95_summaries k) (Fin.cases (completePrimeBlock96_summaries k) (Fin.cases (completePrimeBlock97_summaries k) (Fin.cases (completePrimeBlock98_summaries k) (Fin.cases (completePrimeBlock99_summaries k) (fun i => Fin.elim0 i)))))))))))
  unfold coprimePrimeGroupList9
  rw [primeSummary_flatMap]
  trans ((List.range 10).map (fun i => completePrimeGroupBlockValues9[i]![k.val]!)).sum
  · congr 1
    apply List.map_congr_left
    intro i hi
    exact h ⟨i,List.mem_range.mp hi⟩
  · exact completePrimeGroup9_summary_arithmetic k

end BrunTitchmarsh
