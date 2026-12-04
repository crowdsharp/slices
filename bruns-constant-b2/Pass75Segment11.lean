import Pass75SegmentCount

namespace TwinBrunSieve.Certificate75
open BrunTitchmarsh
set_option maxRecDepth 524288
set_option maxHeartbeats 0

private noncomputable def row11_00 : H6TailRow :=
  ⟨79350,89268,(9547933/1000000:ℚ),869,13,19,(3494081362/10^12:ℚ)⟩

private theorem row11_00_ok : row11_00.check=true := by
  apply finite_row_of_count (by decide +kernel)
  change (companionPrimeBlock 79350 89268).length ≤ 869
  apply count_from_segment_list (coprimePrimeBlock7 ++ coprimePrimeBlock8) (by decide)
  · intro p hl hu hp
    simp only [List.mem_append]
    by_cases h7 : p < 82001
    · have hm := prime_mem_segment coprimePrimeBlock7_certificate hp (by omega) (by norm_num at * <;> omega) (by omega) (by omega)
      tauto
    have hm := prime_mem_segment coprimePrimeBlock8_certificate hp (by omega) (by norm_num at * <;> omega) (by omega) (by omega)
    tauto
  · decide +kernel

private noncomputable def row11_01 : H6TailRow :=
  ⟨89268,100426,(610969/62500:ℚ),982,13,21,(3425579211/10^12:ℚ)⟩

private theorem row11_01_ok : row11_01.check=true := by
  apply finite_row_of_count (by decide +kernel)
  change (companionPrimeBlock 89268 100426).length ≤ 982
  apply count_from_segment_list (coprimePrimeBlock8 ++ coprimePrimeBlock9) (by decide)
  · intro p hl hu hp
    simp only [List.mem_append]
    by_cases h8 : p < 92001
    · have hm := prime_mem_segment coprimePrimeBlock8_certificate hp (by omega) (by norm_num at * <;> omega) (by omega) (by omega)
      tauto
    have hm := prime_mem_segment coprimePrimeBlock9_certificate hp (by omega) (by norm_num at * <;> omega) (by omega) (by omega)
    tauto
  · decide +kernel

private noncomputable def row11_02 : H6TailRow :=
  ⟨100426,112979,(2001701/200000:ℚ),1073,13,24,(3247466883/10^12:ℚ)⟩

private theorem row11_02_ok : row11_02.check=true := by
  apply finite_row_of_count (by decide +kernel)
  change (companionPrimeBlock 100426 112979).length ≤ 1073
  apply count_from_segment_list (coprimePrimeBlock9 ++ coprimePrimeBlock10 ++ coprimePrimeBlock11) (by decide)
  · intro p hl hu hp
    simp only [List.mem_append]
    by_cases h9 : p < 102001
    · have hm := prime_mem_segment coprimePrimeBlock9_certificate hp (by omega) (by norm_num at * <;> omega) (by omega) (by omega)
      tauto
    by_cases h10 : p < 112001
    · have hm := prime_mem_segment coprimePrimeBlock10_certificate hp (by omega) (by norm_num at * <;> omega) (by omega) (by omega)
      tauto
    have hm := prime_mem_segment coprimePrimeBlock11_certificate hp (by omega) (by norm_num at * <;> omega) (by omega) (by omega)
    tauto
  · decide +kernel

private noncomputable def row11_03 : H6TailRow :=
  ⟨112979,127101,(5123533/500000:ℚ),1207,13,27,(3169473902/10^12:ℚ)⟩

private theorem row11_03_ok : row11_03.check=true := by
  apply finite_row_of_count (by decide +kernel)
  change (companionPrimeBlock 112979 127101).length ≤ 1207
  apply count_from_segment_list (coprimePrimeBlock11 ++ coprimePrimeBlock12) (by decide)
  · intro p hl hu hp
    simp only [List.mem_append]
    by_cases h11 : p < 122001
    · have hm := prime_mem_segment coprimePrimeBlock11_certificate hp (by omega) (by norm_num at * <;> omega) (by omega) (by omega)
      tauto
    have hm := prime_mem_segment coprimePrimeBlock12_certificate hp (by omega) (by norm_num at * <;> omega) (by omega) (by omega)
    tauto
  · decide +kernel

private noncomputable def row11_04 : H6TailRow :=
  ⟨127101,142988,(10491311/1000000:ℚ),1358,13,31,(3094058549/10^12:ℚ)⟩

private theorem row11_04_ok : row11_04.check=true := by
  apply finite_row_of_count (by decide +kernel)
  change (companionPrimeBlock 127101 142988).length ≤ 1358
  apply count_from_segment_list (coprimePrimeBlock12 ++ coprimePrimeBlock13 ++ coprimePrimeBlock14) (by decide)
  · intro p hl hu hp
    simp only [List.mem_append]
    by_cases h12 : p < 132001
    · have hm := prime_mem_segment coprimePrimeBlock12_certificate hp (by omega) (by norm_num at * <;> omega) (by omega) (by omega)
      tauto
    by_cases h13 : p < 142001
    · have hm := prime_mem_segment coprimePrimeBlock13_certificate hp (by omega) (by norm_num at * <;> omega) (by omega) (by omega)
      tauto
    have hm := prime_mem_segment coprimePrimeBlock14_certificate hp (by omega) (by norm_num at * <;> omega) (by omega) (by omega)
    tauto
  · decide +kernel

private noncomputable def row11_05 : H6TailRow :=
  ⟨142988,160861,(85931/8000:ℚ),1493,14,17,(2951554557/10^12:ℚ)⟩

private theorem row11_05_ok : row11_05.check=true := by
  apply finite_row_of_count (by decide +kernel)
  change (companionPrimeBlock 142988 160861).length ≤ 1493
  apply count_from_segment_list (coprimePrimeBlock14 ++ coprimePrimeBlock15) (by decide)
  · intro p hl hu hp
    simp only [List.mem_append]
    by_cases h14 : p < 152001
    · have hm := prime_mem_segment coprimePrimeBlock14_certificate hp (by omega) (by norm_num at * <;> omega) (by omega) (by omega)
      tauto
    have hm := prime_mem_segment coprimePrimeBlock15_certificate hp (by omega) (by norm_num at * <;> omega) (by omega) (by omega)
    tauto
  · decide +kernel

private noncomputable def row11_06 : H6TailRow :=
  ⟨160861,180968,(10997403/1000000:ℚ),1655,14,19,(2838981228/10^12:ℚ)⟩

private theorem row11_06_ok : row11_06.check=true := by
  apply finite_row_of_count (by decide +kernel)
  change (companionPrimeBlock 160861 180968).length ≤ 1655
  apply count_from_segment_list (coprimePrimeBlock15 ++ coprimePrimeBlock16 ++ coprimePrimeBlock17) (by decide)
  · intro p hl hu hp
    simp only [List.mem_append]
    by_cases h15 : p < 162001
    · have hm := prime_mem_segment coprimePrimeBlock15_certificate hp (by omega) (by norm_num at * <;> omega) (by omega) (by omega)
      tauto
    by_cases h16 : p < 172001
    · have hm := prime_mem_segment coprimePrimeBlock16_certificate hp (by omega) (by norm_num at * <;> omega) (by omega) (by omega)
      tauto
    have hm := prime_mem_segment coprimePrimeBlock17_certificate hp (by omega) (by norm_num at * <;> omega) (by omega) (by omega)
    tauto
  · decide +kernel

private noncomputable def row11_07 : H6TailRow :=
  ⟨180968,203589,(2814883/250000:ℚ),1858,14,22,(2765640138/10^12:ℚ)⟩

private theorem row11_07_ok : row11_07.check=true := by
  apply finite_row_of_count (by decide +kernel)
  change (companionPrimeBlock 180968 203589).length ≤ 1858
  apply count_from_segment_list (coprimePrimeBlock17 ++ coprimePrimeBlock18 ++ coprimePrimeBlock19 ++ coprimePrimeBlock20) (by decide)
  · intro p hl hu hp
    simp only [List.mem_append]
    by_cases h17 : p < 182001
    · have hm := prime_mem_segment coprimePrimeBlock17_certificate hp (by omega) (by norm_num at * <;> omega) (by omega) (by omega)
      tauto
    by_cases h18 : p < 192001
    · have hm := prime_mem_segment coprimePrimeBlock18_certificate hp (by omega) (by norm_num at * <;> omega) (by omega) (by omega)
      tauto
    by_cases h19 : p < 202001
    · have hm := prime_mem_segment coprimePrimeBlock19_certificate hp (by omega) (by norm_num at * <;> omega) (by omega) (by omega)
      tauto
    have hm := prime_mem_segment coprimePrimeBlock20_certificate hp (by omega) (by norm_num at * <;> omega) (by omega) (by omega)
    tauto
  · decide +kernel

private noncomputable def row11_08 : H6TailRow :=
  ⟨203589,229037,(11527917/1000000:ℚ),2081,14,24,(2687921992/10^12:ℚ)⟩

private theorem row11_08_ok : row11_08.check=true := by
  apply finite_row_of_count (by decide +kernel)
  change (companionPrimeBlock 203589 229037).length ≤ 2081
  apply count_from_segment_list (coprimePrimeBlock20 ++ coprimePrimeBlock21 ++ coprimePrimeBlock22) (by decide)
  · intro p hl hu hp
    simp only [List.mem_append]
    by_cases h20 : p < 212001
    · have hm := prime_mem_segment coprimePrimeBlock20_certificate hp (by omega) (by norm_num at * <;> omega) (by omega) (by omega)
      tauto
    by_cases h21 : p < 222001
    · have hm := prime_mem_segment coprimePrimeBlock21_certificate hp (by omega) (by norm_num at * <;> omega) (by omega) (by omega)
      tauto
    have hm := prime_mem_segment coprimePrimeBlock22_certificate hp (by omega) (by norm_num at * <;> omega) (by omega) (by omega)
    tauto
  · decide +kernel

private noncomputable def row11_09 : H6TailRow :=
  ⟨229037,257666,(11802693/1000000:ℚ),2296,14,27,(2573492798/10^12:ℚ)⟩

private theorem row11_09_ok : row11_09.check=true := by
  apply finite_row_of_count (by decide +kernel)
  change (companionPrimeBlock 229037 257666).length ≤ 2296
  apply count_from_segment_list (coprimePrimeBlock22 ++ coprimePrimeBlock23 ++ coprimePrimeBlock24 ++ coprimePrimeBlock25) (by decide)
  · intro p hl hu hp
    simp only [List.mem_append]
    by_cases h22 : p < 232001
    · have hm := prime_mem_segment coprimePrimeBlock22_certificate hp (by omega) (by norm_num at * <;> omega) (by omega) (by omega)
      tauto
    by_cases h23 : p < 242001
    · have hm := prime_mem_segment coprimePrimeBlock23_certificate hp (by omega) (by norm_num at * <;> omega) (by omega) (by omega)
      tauto
    by_cases h24 : p < 252001
    · have hm := prime_mem_segment coprimePrimeBlock24_certificate hp (by omega) (by norm_num at * <;> omega) (by omega) (by omega)
      tauto
    have hm := prime_mem_segment coprimePrimeBlock25_certificate hp (by omega) (by norm_num at * <;> omega) (by omega) (by omega)
    tauto
  · decide +kernel

private noncomputable def row11_10 : H6TailRow :=
  ⟨257666,289874,(12084019/1000000:ℚ),2567,14,31,(2496854882/10^12:ℚ)⟩

private theorem row11_10_ok : row11_10.check=true := by
  apply finite_row_of_count (by decide +kernel)
  change (companionPrimeBlock 257666 289874).length ≤ 2567
  apply count_from_segment_list (coprimePrimeBlock25 ++ coprimePrimeBlock26 ++ coprimePrimeBlock27 ++ coprimePrimeBlock28) (by decide)
  · intro p hl hu hp
    simp only [List.mem_append]
    by_cases h25 : p < 262001
    · have hm := prime_mem_segment coprimePrimeBlock25_certificate hp (by omega) (by norm_num at * <;> omega) (by omega) (by omega)
      tauto
    by_cases h26 : p < 272001
    · have hm := prime_mem_segment coprimePrimeBlock26_certificate hp (by omega) (by norm_num at * <;> omega) (by omega) (by omega)
      tauto
    by_cases h27 : p < 282001
    · have hm := prime_mem_segment coprimePrimeBlock27_certificate hp (by omega) (by norm_num at * <;> omega) (by omega) (by omega)
      tauto
    have hm := prime_mem_segment coprimePrimeBlock28_certificate hp (by omega) (by norm_num at * <;> omega) (by omega) (by omega)
    tauto
  · decide +kernel

private noncomputable def row11_11 : H6TailRow :=
  ⟨289874,326108,(2474411/200000:ℚ),0,15,17,(4749768074/10^12:ℚ)⟩

private theorem row11_11_ok : row11_11.check=true := by decide +kernel

private noncomputable def rows11 : List H6TailRow := [row11_00, row11_01, row11_02, row11_03, row11_04, row11_05, row11_06, row11_07, row11_08, row11_09, row11_10, row11_11]
private theorem checked11 : h6TailRowsCheck 79350 326108 rows11=true := by
  unfold rows11
  apply h6TailRowsCheck_cons (by decide +kernel) row11_00_ok
  apply h6TailRowsCheck_cons (by decide +kernel) row11_01_ok
  apply h6TailRowsCheck_cons (by decide +kernel) row11_02_ok
  apply h6TailRowsCheck_cons (by decide +kernel) row11_03_ok
  apply h6TailRowsCheck_cons (by decide +kernel) row11_04_ok
  apply h6TailRowsCheck_cons (by decide +kernel) row11_05_ok
  apply h6TailRowsCheck_cons (by decide +kernel) row11_06_ok
  apply h6TailRowsCheck_cons (by decide +kernel) row11_07_ok
  apply h6TailRowsCheck_cons (by decide +kernel) row11_08_ok
  apply h6TailRowsCheck_cons (by decide +kernel) row11_09_ok
  apply h6TailRowsCheck_cons (by decide +kernel) row11_10_ok
  apply h6TailRowsCheck_cons (by decide +kernel) row11_11_ok
  decide +kernel

private theorem total11 : (rows11.map H6TailRow.upper).sum = (37494873576/10^12 : ℚ) := by decide +kernel
theorem tail_block_11 : h6PrimeTail 79350 ≤ (37494873576/10^12 : ℝ)+h6PrimeTail 326108 := by
  have h := h6TailRowsCheck_sound checked11
  rw [total11] at h
  norm_num at h ⊢
  exact h
end TwinBrunSieve.Certificate75
