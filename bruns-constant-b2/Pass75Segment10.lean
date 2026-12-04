import Pass75SegmentCount

namespace TwinBrunSieve.Certificate75
open BrunTitchmarsh
set_option maxRecDepth 524288
set_option maxHeartbeats 0

private noncomputable def row10_00 : H6TailRow :=
  ⟨19310,21723,(3598541/500000:ℚ),247,11,18,(5479403733/10^12:ℚ)⟩

private theorem row10_00_ok : row10_00.check=true := by
  apply finite_row_of_count (by decide +kernel)
  change (companionPrimeBlock 19310 21723).length ≤ 247
  apply count_from_segment_list (coprimePrimeBlock1) (by decide)
  · intro p hl hu hp
    exact prime_mem_segment coprimePrimeBlock1_certificate hp (by omega) (by norm_num at * <;> omega) (by omega) (by omega)
  · decide +kernel

private noncomputable def row10_01 : H6TailRow :=
  ⟨21723,24438,(3684291/500000:ℚ),276,11,21,(5309107904/10^12:ℚ)⟩

private theorem row10_01_ok : row10_01.check=true := by
  apply finite_row_of_count (by decide +kernel)
  change (companionPrimeBlock 21723 24438).length ≤ 276
  apply count_from_segment_list (coprimePrimeBlock1 ++ coprimePrimeBlock2) (by decide)
  · intro p hl hu hp
    simp only [List.mem_append]
    by_cases h1 : p < 22001
    · have hm := prime_mem_segment coprimePrimeBlock1_certificate hp (by omega) (by norm_num at * <;> omega) (by omega) (by omega)
      tauto
    have hm := prime_mem_segment coprimePrimeBlock2_certificate hp (by omega) (by norm_num at * <;> omega) (by omega) (by omega)
    tauto
  · decide +kernel

private noncomputable def row10_02 : H6TailRow :=
  ⟨24438,27492,(3772099/500000:ℚ),292,11,23,(4870660702/10^12:ℚ)⟩

private theorem row10_02_ok : row10_02.check=true := by
  apply finite_row_of_count (by decide +kernel)
  change (companionPrimeBlock 24438 27492).length ≤ 292
  apply count_from_segment_list (coprimePrimeBlock2) (by decide)
  · intro p hl hu hp
    exact prime_mem_segment coprimePrimeBlock2_certificate hp (by omega) (by norm_num at * <;> omega) (by omega) (by omega)
  · decide +kernel

private noncomputable def row10_03 : H6TailRow :=
  ⟨27492,30928,(3861991/500000:ℚ),329,11,26,(4759099496/10^12:ℚ)⟩

private theorem row10_03_ok : row10_03.check=true := by
  apply finite_row_of_count (by decide +kernel)
  change (companionPrimeBlock 27492 30928).length ≤ 329
  apply count_from_segment_list (coprimePrimeBlock2) (by decide)
  · intro p hl hu hp
    exact prime_mem_segment coprimePrimeBlock2_certificate hp (by omega) (by norm_num at * <;> omega) (by omega) (by omega)
  · decide +kernel

private noncomputable def row10_04 : H6TailRow :=
  ⟨30928,34794,(7908067/1000000:ℚ),382,11,30,(4792197586/10^12:ℚ)⟩

private theorem row10_04_ok : row10_04.check=true := by
  apply finite_row_of_count (by decide +kernel)
  change (companionPrimeBlock 30928 34794).length ≤ 382
  apply count_from_segment_list (coprimePrimeBlock2 ++ coprimePrimeBlock3) (by decide)
  · intro p hl hu hp
    simp only [List.mem_append]
    by_cases h2 : p < 32001
    · have hm := prime_mem_segment coprimePrimeBlock2_certificate hp (by omega) (by norm_num at * <;> omega) (by omega) (by omega)
      tauto
    have hm := prime_mem_segment coprimePrimeBlock3_certificate hp (by omega) (by norm_num at * <;> omega) (by omega) (by omega)
    tauto
  · decide +kernel

private noncomputable def row10_05 : H6TailRow :=
  ⟨34794,39143,(4048283/500000:ℚ),406,12,16,(4417272190/10^12:ℚ)⟩

private theorem row10_05_ok : row10_05.check=true := by
  apply finite_row_of_count (by decide +kernel)
  change (companionPrimeBlock 34794 39143).length ≤ 406
  apply count_from_segment_list (coprimePrimeBlock3) (by decide)
  · intro p hl hu hp
    exact prime_mem_segment coprimePrimeBlock3_certificate hp (by omega) (by norm_num at * <;> omega) (by omega) (by omega)
  · decide +kernel

private noncomputable def row10_06 : H6TailRow :=
  ⟨39143,44035,(8289547/1000000:ℚ),462,12,19,(4359656356/10^12:ℚ)⟩

private theorem row10_06_ok : row10_06.check=true := by
  apply finite_row_of_count (by decide +kernel)
  change (companionPrimeBlock 39143 44035).length ≤ 462
  apply count_from_segment_list (coprimePrimeBlock3 ++ coprimePrimeBlock4) (by decide)
  · intro p hl hu hp
    simp only [List.mem_append]
    by_cases h3 : p < 42001
    · have hm := prime_mem_segment coprimePrimeBlock3_certificate hp (by omega) (by norm_num at * <;> omega) (by omega) (by omega)
      tauto
    have hm := prime_mem_segment coprimePrimeBlock4_certificate hp (by omega) (by norm_num at * <;> omega) (by omega) (by omega)
    tauto
  · decide +kernel

private noncomputable def row10_07 : H6TailRow :=
  ⟨44035,49539,(1697421/200000:ℚ),507,12,21,(4149810050/10^12:ℚ)⟩

private theorem row10_07_ok : row10_07.check=true := by
  apply finite_row_of_count (by decide +kernel)
  change (companionPrimeBlock 44035 49539).length ≤ 507
  apply count_from_segment_list (coprimePrimeBlock4) (by decide)
  · intro p hl hu hp
    exact prime_mem_segment coprimePrimeBlock4_certificate hp (by omega) (by norm_num at * <;> omega) (by omega) (by omega)
  · decide +kernel

private noncomputable def row10_08 : H6TailRow :=
  ⟨49539,55731,(8689393/1000000:ℚ),566,12,24,(4018462354/10^12:ℚ)⟩

private theorem row10_08_ok : row10_08.check=true := by
  apply finite_row_of_count (by decide +kernel)
  change (companionPrimeBlock 49539 55731).length ≤ 566
  apply count_from_segment_list (coprimePrimeBlock4 ++ coprimePrimeBlock5) (by decide)
  · intro p hl hu hp
    simp only [List.mem_append]
    by_cases h4 : p < 52001
    · have hm := prime_mem_segment coprimePrimeBlock4_certificate hp (by omega) (by norm_num at * <;> omega) (by omega) (by omega)
      tauto
    have hm := prime_mem_segment coprimePrimeBlock5_certificate hp (by omega) (by norm_num at * <;> omega) (by omega) (by omega)
    tauto
  · decide +kernel

private noncomputable def row10_09 : H6TailRow :=
  ⟨55731,62697,(8896503/1000000:ℚ),637,12,27,(3923058806/10^12:ℚ)⟩

private theorem row10_09_ok : row10_09.check=true := by
  apply finite_row_of_count (by decide +kernel)
  change (companionPrimeBlock 55731 62697).length ≤ 637
  apply count_from_segment_list (coprimePrimeBlock5 ++ coprimePrimeBlock6) (by decide)
  · intro p hl hu hp
    simp only [List.mem_append]
    by_cases h5 : p < 62001
    · have hm := prime_mem_segment coprimePrimeBlock5_certificate hp (by omega) (by norm_num at * <;> omega) (by omega) (by omega)
      tauto
    have hm := prime_mem_segment coprimePrimeBlock6_certificate hp (by omega) (by norm_num at * <;> omega) (by omega) (by omega)
    tauto
  · decide +kernel

private noncomputable def row10_10 : H6TailRow :=
  ⟨62697,70534,(1138569/125000:ℚ),695,12,30,(3713037351/10^12:ℚ)⟩

private theorem row10_10_ok : row10_10.check=true := by
  apply finite_row_of_count (by decide +kernel)
  change (companionPrimeBlock 62697 70534).length ≤ 695
  apply count_from_segment_list (coprimePrimeBlock6) (by decide)
  · intro p hl hu hp
    exact prime_mem_segment coprimePrimeBlock6_certificate hp (by omega) (by norm_num at * <;> omega) (by omega) (by omega)
  · decide +kernel

private noncomputable def row10_11 : H6TailRow :=
  ⟨70534,79350,(4662831/500000:ℚ),788,13,17,(3652119971/10^12:ℚ)⟩

private theorem row10_11_ok : row10_11.check=true := by
  apply finite_row_of_count (by decide +kernel)
  change (companionPrimeBlock 70534 79350).length ≤ 788
  apply count_from_segment_list (coprimePrimeBlock6 ++ coprimePrimeBlock7) (by decide)
  · intro p hl hu hp
    simp only [List.mem_append]
    by_cases h6 : p < 72001
    · have hm := prime_mem_segment coprimePrimeBlock6_certificate hp (by omega) (by norm_num at * <;> omega) (by omega) (by omega)
      tauto
    have hm := prime_mem_segment coprimePrimeBlock7_certificate hp (by omega) (by norm_num at * <;> omega) (by omega) (by omega)
    tauto
  · decide +kernel

private noncomputable def rows10 : List H6TailRow := [row10_00, row10_01, row10_02, row10_03, row10_04, row10_05, row10_06, row10_07, row10_08, row10_09, row10_10, row10_11]
private theorem checked10 : h6TailRowsCheck 19310 79350 rows10=true := by
  unfold rows10
  apply h6TailRowsCheck_cons (by decide +kernel) row10_00_ok
  apply h6TailRowsCheck_cons (by decide +kernel) row10_01_ok
  apply h6TailRowsCheck_cons (by decide +kernel) row10_02_ok
  apply h6TailRowsCheck_cons (by decide +kernel) row10_03_ok
  apply h6TailRowsCheck_cons (by decide +kernel) row10_04_ok
  apply h6TailRowsCheck_cons (by decide +kernel) row10_05_ok
  apply h6TailRowsCheck_cons (by decide +kernel) row10_06_ok
  apply h6TailRowsCheck_cons (by decide +kernel) row10_07_ok
  apply h6TailRowsCheck_cons (by decide +kernel) row10_08_ok
  apply h6TailRowsCheck_cons (by decide +kernel) row10_09_ok
  apply h6TailRowsCheck_cons (by decide +kernel) row10_10_ok
  apply h6TailRowsCheck_cons (by decide +kernel) row10_11_ok
  decide +kernel

private theorem total10 : (rows10.map H6TailRow.upper).sum = (53443886499/10^12 : ℚ) := by decide +kernel
theorem tail_block_10 : h6PrimeTail 19310 ≤ (53443886499/10^12 : ℝ)+h6PrimeTail 79350 := by
  have h := h6TailRowsCheck_sound checked10
  rw [total10] at h
  norm_num at h ⊢
  exact h
end TwinBrunSieve.Certificate75
