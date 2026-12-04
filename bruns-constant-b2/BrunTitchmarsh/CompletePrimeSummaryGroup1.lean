import BrunTitchmarsh.CompletePrimeSummaryData
import BrunTitchmarsh.CoprimePrimeGroup1

set_option Elab.async false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
namespace BrunTitchmarsh

attribute [local irreducible] primeSummary

def completePrimeBlockValues10 : Array ((ℕ × ℕ) × ℕ) := #[((7986935856,854015973872973),854), ((7986935856,854015973872973),854), ((7986935856,854015973872973),854), ((7986935856,854015973872973),854), ((7986935856,854015973872973),854), ((7986935856,854015973872973),854), ((7986935856,854015973872973),854), ((7986935856,854015973872973),854), ((7986935856,854015973872973),854), ((7986935856,854015973872973),854), ((7986935856,854015973872973),854), ((7986935856,854015973872973),854), ((7986935856,854015973872973),854), ((7986935856,854015973872973),854), ((7986935856,854015973872973),854)]

theorem completePrimeBlock10_range : ∀ p ∈ coprimePrimeBlock10, 102000 < p ∧ p ≤ 112000 := by decide +kernel

theorem completePrimeBlock10_full_summary :
    primeSummary 1000000000000 112000 coprimePrimeBlock10 = ((7986935856,854015973872973),854) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock10_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 102000 then 0 else
      if 112000 ≤ completePrimeRungs[k.val]! then ((7986935856,854015973872973),854) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock10) = completePrimeBlockValues10[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock10_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock10 = completePrimeBlockValues10[k.val]! := by
  rw [primeSummary_clip completePrimeBlock10_range,completePrimeBlock10_full_summary]
  exact completePrimeBlock10_clipped_summaries k

def completePrimeBlockValues11 : Array ((ℕ × ℕ) × ℕ) := #[((7310593350,855014621188012),855), ((7310593350,855014621188012),855), ((7310593350,855014621188012),855), ((7310593350,855014621188012),855), ((7310593350,855014621188012),855), ((7310593350,855014621188012),855), ((7310593350,855014621188012),855), ((7310593350,855014621188012),855), ((7310593350,855014621188012),855), ((7310593350,855014621188012),855), ((7310593350,855014621188012),855), ((7310593350,855014621188012),855), ((7310593350,855014621188012),855), ((7310593350,855014621188012),855), ((7310593350,855014621188012),855)]

theorem completePrimeBlock11_range : ∀ p ∈ coprimePrimeBlock11, 112000 < p ∧ p ≤ 122000 := by decide +kernel

theorem completePrimeBlock11_full_summary :
    primeSummary 1000000000000 122000 coprimePrimeBlock11 = ((7310593350,855014621188012),855) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock11_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 112000 then 0 else
      if 122000 ≤ completePrimeRungs[k.val]! then ((7310593350,855014621188012),855) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock11) = completePrimeBlockValues11[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock11_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock11 = completePrimeBlockValues11[k.val]! := by
  rw [primeSummary_clip completePrimeBlock11_range,completePrimeBlock11_full_summary]
  exact completePrimeBlock11_clipped_summaries k

def completePrimeBlockValues12 : Array ((ℕ × ℕ) × ℕ) := #[((2097641847,259004195284080),259), ((6713899594,852013427800463),852), ((6713899594,852013427800463),852), ((6713899594,852013427800463),852), ((6713899594,852013427800463),852), ((6713899594,852013427800463),852), ((6713899594,852013427800463),852), ((6713899594,852013427800463),852), ((6713899594,852013427800463),852), ((6713899594,852013427800463),852), ((6713899594,852013427800463),852), ((6713899594,852013427800463),852), ((6713899594,852013427800463),852), ((6713899594,852013427800463),852), ((6713899594,852013427800463),852)]

theorem completePrimeBlock12_range : ∀ p ∈ coprimePrimeBlock12, 122000 < p ∧ p ≤ 132000 := by decide +kernel

theorem completePrimeBlock12_full_summary :
    primeSummary 1000000000000 132000 coprimePrimeBlock12 = ((6713899594,852013427800463),852) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock12_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 122000 then 0 else
      if 132000 ≤ completePrimeRungs[k.val]! then ((6713899594,852013427800463),852) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock12) = completePrimeBlockValues12[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock12_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock12 = completePrimeBlockValues12[k.val]! := by
  rw [primeSummary_clip completePrimeBlock12_range,completePrimeBlock12_full_summary]
  exact completePrimeBlock12_clipped_summaries k

def completePrimeBlockValues13 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((6257321976,857012514645235),857), ((6257321976,857012514645235),857), ((6257321976,857012514645235),857), ((6257321976,857012514645235),857), ((6257321976,857012514645235),857), ((6257321976,857012514645235),857), ((6257321976,857012514645235),857), ((6257321976,857012514645235),857), ((6257321976,857012514645235),857), ((6257321976,857012514645235),857), ((6257321976,857012514645235),857), ((6257321976,857012514645235),857), ((6257321976,857012514645235),857), ((6257321976,857012514645235),857)]

theorem completePrimeBlock13_range : ∀ p ∈ coprimePrimeBlock13, 132000 < p ∧ p ≤ 142000 := by decide +kernel

theorem completePrimeBlock13_full_summary :
    primeSummary 1000000000000 142000 coprimePrimeBlock13 = ((6257321976,857012514645235),857) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock13_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 132000 then 0 else
      if 142000 ≤ completePrimeRungs[k.val]! then ((6257321976,857012514645235),857) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock13) = completePrimeBlockValues13[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock13_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock13 = completePrimeBlockValues13[k.val]! := by
  rw [primeSummary_clip completePrimeBlock13_range,completePrimeBlock13_full_summary]
  exact completePrimeBlock13_clipped_summaries k

def completePrimeBlockValues14 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((5705446963,839011410895200),839), ((5705446963,839011410895200),839), ((5705446963,839011410895200),839), ((5705446963,839011410895200),839), ((5705446963,839011410895200),839), ((5705446963,839011410895200),839), ((5705446963,839011410895200),839), ((5705446963,839011410895200),839), ((5705446963,839011410895200),839), ((5705446963,839011410895200),839), ((5705446963,839011410895200),839), ((5705446963,839011410895200),839), ((5705446963,839011410895200),839), ((5705446963,839011410895200),839)]

theorem completePrimeBlock14_range : ∀ p ∈ coprimePrimeBlock14, 142000 < p ∧ p ≤ 152000 := by decide +kernel

theorem completePrimeBlock14_full_summary :
    primeSummary 1000000000000 152000 coprimePrimeBlock14 = ((5705446963,839011410895200),839) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock14_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 142000 then 0 else
      if 152000 ≤ completePrimeRungs[k.val]! then ((5705446963,839011410895200),839) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock14) = completePrimeBlockValues14[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock14_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock14 = completePrimeBlockValues14[k.val]! := by
  rw [primeSummary_clip completePrimeBlock14_range,completePrimeBlock14_full_summary]
  exact completePrimeBlock14_clipped_summaries k

def completePrimeBlockValues15 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((4232257039,660008464515073),660), ((5281945537,829010563892322),829), ((5281945537,829010563892322),829), ((5281945537,829010563892322),829), ((5281945537,829010563892322),829), ((5281945537,829010563892322),829), ((5281945537,829010563892322),829), ((5281945537,829010563892322),829), ((5281945537,829010563892322),829), ((5281945537,829010563892322),829), ((5281945537,829010563892322),829), ((5281945537,829010563892322),829), ((5281945537,829010563892322),829), ((5281945537,829010563892322),829)]

theorem completePrimeBlock15_range : ∀ p ∈ coprimePrimeBlock15, 152000 < p ∧ p ≤ 162000 := by decide +kernel

theorem completePrimeBlock15_full_summary :
    primeSummary 1000000000000 162000 coprimePrimeBlock15 = ((5281945537,829010563892322),829) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock15_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 152000 then 0 else
      if 162000 ≤ completePrimeRungs[k.val]! then ((5281945537,829010563892322),829) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock15) = completePrimeBlockValues15[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock15_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock15 = completePrimeBlockValues15[k.val]! := by
  rw [primeSummary_clip completePrimeBlock15_range,completePrimeBlock15_full_summary]
  exact completePrimeBlock15_clipped_summaries k

def completePrimeBlockValues16 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((4868738725,813009737478682),813), ((4868738725,813009737478682),813), ((4868738725,813009737478682),813), ((4868738725,813009737478682),813), ((4868738725,813009737478682),813), ((4868738725,813009737478682),813), ((4868738725,813009737478682),813), ((4868738725,813009737478682),813), ((4868738725,813009737478682),813), ((4868738725,813009737478682),813), ((4868738725,813009737478682),813), ((4868738725,813009737478682),813), ((4868738725,813009737478682),813)]

theorem completePrimeBlock16_range : ∀ p ∈ coprimePrimeBlock16, 162000 < p ∧ p ≤ 172000 := by decide +kernel

theorem completePrimeBlock16_full_summary :
    primeSummary 1000000000000 172000 coprimePrimeBlock16 = ((4868738725,813009737478682),813) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock16_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 162000 then 0 else
      if 172000 ≤ completePrimeRungs[k.val]! then ((4868738725,813009737478682),813) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock16) = completePrimeBlockValues16[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock16_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock16 = completePrimeBlockValues16[k.val]! := by
  rw [primeSummary_clip completePrimeBlock16_range,completePrimeBlock16_full_summary]
  exact completePrimeBlock16_clipped_summaries k

def completePrimeBlockValues17 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((4674579828,827009349160874),827), ((4674579828,827009349160874),827), ((4674579828,827009349160874),827), ((4674579828,827009349160874),827), ((4674579828,827009349160874),827), ((4674579828,827009349160874),827), ((4674579828,827009349160874),827), ((4674579828,827009349160874),827), ((4674579828,827009349160874),827), ((4674579828,827009349160874),827), ((4674579828,827009349160874),827), ((4674579828,827009349160874),827), ((4674579828,827009349160874),827)]

theorem completePrimeBlock17_range : ∀ p ∈ coprimePrimeBlock17, 172000 < p ∧ p ≤ 182000 := by decide +kernel

theorem completePrimeBlock17_full_summary :
    primeSummary 1000000000000 182000 coprimePrimeBlock17 = ((4674579828,827009349160874),827) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock17_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 172000 then 0 else
      if 182000 ≤ completePrimeRungs[k.val]! then ((4674579828,827009349160874),827) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock17) = completePrimeBlockValues17[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock17_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock17 = completePrimeBlockValues17[k.val]! := by
  rw [primeSummary_clip completePrimeBlock17_range,completePrimeBlock17_full_summary]
  exact completePrimeBlock17_clipped_summaries k

def completePrimeBlockValues18 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((4462613562,834008925228373),834), ((4462613562,834008925228373),834), ((4462613562,834008925228373),834), ((4462613562,834008925228373),834), ((4462613562,834008925228373),834), ((4462613562,834008925228373),834), ((4462613562,834008925228373),834), ((4462613562,834008925228373),834), ((4462613562,834008925228373),834), ((4462613562,834008925228373),834), ((4462613562,834008925228373),834), ((4462613562,834008925228373),834), ((4462613562,834008925228373),834)]

theorem completePrimeBlock18_range : ∀ p ∈ coprimePrimeBlock18, 182000 < p ∧ p ≤ 192000 := by decide +kernel

theorem completePrimeBlock18_full_summary :
    primeSummary 1000000000000 192000 coprimePrimeBlock18 = ((4462613562,834008925228373),834) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock18_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 182000 then 0 else
      if 192000 ≤ completePrimeRungs[k.val]! then ((4462613562,834008925228373),834) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock18) = completePrimeBlockValues18[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock18_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock18 = completePrimeBlockValues18[k.val]! := by
  rw [primeSummary_clip completePrimeBlock18_range,completePrimeBlock18_full_summary]
  exact completePrimeBlock18_clipped_summaries k

def completePrimeBlockValues19 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((3358051819,658006716104622),658), ((4173793411,822008347588051),822), ((4173793411,822008347588051),822), ((4173793411,822008347588051),822), ((4173793411,822008347588051),822), ((4173793411,822008347588051),822), ((4173793411,822008347588051),822), ((4173793411,822008347588051),822), ((4173793411,822008347588051),822), ((4173793411,822008347588051),822), ((4173793411,822008347588051),822), ((4173793411,822008347588051),822), ((4173793411,822008347588051),822)]

theorem completePrimeBlock19_range : ∀ p ∈ coprimePrimeBlock19, 192000 < p ∧ p ≤ 202000 := by decide +kernel

theorem completePrimeBlock19_full_summary :
    primeSummary 1000000000000 202000 coprimePrimeBlock19 = ((4173793411,822008347588051),822) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock19_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 192000 then 0 else
      if 202000 ≤ completePrimeRungs[k.val]! then ((4173793411,822008347588051),822) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock19) = completePrimeBlockValues19[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock19_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock19 = completePrimeBlockValues19[k.val]! := by
  rw [primeSummary_clip completePrimeBlock19_range,completePrimeBlock19_full_summary]
  exact completePrimeBlock19_clipped_summaries k

def completePrimeGroupBlockValues1 : Array (Array ((ℕ × ℕ) × ℕ)) := #[completePrimeBlockValues10, completePrimeBlockValues11, completePrimeBlockValues12, completePrimeBlockValues13, completePrimeBlockValues14, completePrimeBlockValues15, completePrimeBlockValues16, completePrimeBlockValues17, completePrimeBlockValues18, completePrimeBlockValues19]
def completePrimeGroupValues1 : Array ((ℕ × ℕ) × ℕ) := #[((17395171053,1968034790345065),1968), ((38206454778,4917076412916956),4917), ((56620127210,8218113240266756),8218), ((57435868802,8382114871750185),8382), ((57435868802,8382114871750185),8382), ((57435868802,8382114871750185),8382), ((57435868802,8382114871750185),8382), ((57435868802,8382114871750185),8382), ((57435868802,8382114871750185),8382), ((57435868802,8382114871750185),8382), ((57435868802,8382114871750185),8382), ((57435868802,8382114871750185),8382), ((57435868802,8382114871750185),8382), ((57435868802,8382114871750185),8382), ((57435868802,8382114871750185),8382)]

theorem completePrimeGroup1_summary_arithmetic : ∀ k : Fin 15,
    ((List.range 10).map (fun i => completePrimeGroupBlockValues1[i]![k.val]!)).sum =
      completePrimeGroupValues1[k.val]! := by decide +kernel

theorem completePrimeGroup1_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeGroupList1 = completePrimeGroupValues1[k.val]! := by
  have h : ∀ i : Fin 10,
      primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeGroupBlocks1[i.val]! =
        completePrimeGroupBlockValues1[i.val]![k.val]! := by
    exact (Fin.cases (completePrimeBlock10_summaries k) (Fin.cases (completePrimeBlock11_summaries k) (Fin.cases (completePrimeBlock12_summaries k) (Fin.cases (completePrimeBlock13_summaries k) (Fin.cases (completePrimeBlock14_summaries k) (Fin.cases (completePrimeBlock15_summaries k) (Fin.cases (completePrimeBlock16_summaries k) (Fin.cases (completePrimeBlock17_summaries k) (Fin.cases (completePrimeBlock18_summaries k) (Fin.cases (completePrimeBlock19_summaries k) (fun i => Fin.elim0 i)))))))))))
  unfold coprimePrimeGroupList1
  rw [primeSummary_flatMap]
  trans ((List.range 10).map (fun i => completePrimeGroupBlockValues1[i]![k.val]!)).sum
  · congr 1
    apply List.map_congr_left
    intro i hi
    exact h ⟨i,List.mem_range.mp hi⟩
  · exact completePrimeGroup1_summary_arithmetic k

end BrunTitchmarsh
