import BrunTitchmarsh.CompletePrimeSummaryData
import BrunTitchmarsh.CoprimePrimeGroup15

set_option Elab.async false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
namespace BrunTitchmarsh

attribute [local irreducible] primeSummary

def completePrimeBlockValues150 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((482419161,727000964839409),727), ((482419161,727000964839409),727), ((482419161,727000964839409),727), ((482419161,727000964839409),727)]

theorem completePrimeBlock150_range : ∀ p ∈ coprimePrimeBlock150, 1502000 < p ∧ p ≤ 1512000 := by decide +kernel

theorem completePrimeBlock150_full_summary :
    primeSummary 1000000000000 1512000 coprimePrimeBlock150 = ((482419161,727000964839409),727) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock150_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 1502000 then 0 else
      if 1512000 ≤ completePrimeRungs[k.val]! then ((482419161,727000964839409),727) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock150) = completePrimeBlockValues150[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock150_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock150 = completePrimeBlockValues150[k.val]! := by
  rw [primeSummary_clip completePrimeBlock150_range,completePrimeBlock150_full_summary]
  exact completePrimeBlock150_clipped_summaries k

def completePrimeBlockValues151 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((453538875,688000907078787),688), ((453538875,688000907078787),688), ((453538875,688000907078787),688), ((453538875,688000907078787),688)]

theorem completePrimeBlock151_range : ∀ p ∈ coprimePrimeBlock151, 1512000 < p ∧ p ≤ 1522000 := by decide +kernel

theorem completePrimeBlock151_full_summary :
    primeSummary 1000000000000 1522000 coprimePrimeBlock151 = ((453538875,688000907078787),688) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock151_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 1512000 then 0 else
      if 1522000 ≤ completePrimeRungs[k.val]! then ((453538875,688000907078787),688) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock151) = completePrimeBlockValues151[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock151_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock151 = completePrimeBlockValues151[k.val]! := by
  rw [primeSummary_clip completePrimeBlock151_range,completePrimeBlock151_full_summary]
  exact completePrimeBlock151_clipped_summaries k

def completePrimeBlockValues152 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((446654439,682000893309893),682), ((446654439,682000893309893),682), ((446654439,682000893309893),682), ((446654439,682000893309893),682)]

theorem completePrimeBlock152_range : ∀ p ∈ coprimePrimeBlock152, 1522000 < p ∧ p ≤ 1532000 := by decide +kernel

theorem completePrimeBlock152_full_summary :
    primeSummary 1000000000000 1532000 coprimePrimeBlock152 = ((446654439,682000893309893),682) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock152_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 1522000 then 0 else
      if 1532000 ≤ completePrimeRungs[k.val]! then ((446654439,682000893309893),682) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock152) = completePrimeBlockValues152[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock152_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock152 = completePrimeBlockValues152[k.val]! := by
  rw [primeSummary_clip completePrimeBlock152_range,completePrimeBlock152_full_summary]
  exact completePrimeBlock152_clipped_summaries k

def completePrimeBlockValues153 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((458026572,704000916054189),704), ((458026572,704000916054189),704), ((458026572,704000916054189),704), ((458026572,704000916054189),704)]

theorem completePrimeBlock153_range : ∀ p ∈ coprimePrimeBlock153, 1532000 < p ∧ p ≤ 1542000 := by decide +kernel

theorem completePrimeBlock153_full_summary :
    primeSummary 1000000000000 1542000 coprimePrimeBlock153 = ((458026572,704000916054189),704) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock153_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 1532000 then 0 else
      if 1542000 ≤ completePrimeRungs[k.val]! then ((458026572,704000916054189),704) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock153) = completePrimeBlockValues153[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock153_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock153 = completePrimeBlockValues153[k.val]! := by
  rw [primeSummary_clip completePrimeBlock153_range,completePrimeBlock153_full_summary]
  exact completePrimeBlock153_clipped_summaries k

def completePrimeBlockValues154 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((448590033,694000897181104),694), ((448590033,694000897181104),694), ((448590033,694000897181104),694), ((448590033,694000897181104),694)]

theorem completePrimeBlock154_range : ∀ p ∈ coprimePrimeBlock154, 1542000 < p ∧ p ≤ 1552000 := by decide +kernel

theorem completePrimeBlock154_full_summary :
    primeSummary 1000000000000 1552000 coprimePrimeBlock154 = ((448590033,694000897181104),694) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock154_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 1542000 then 0 else
      if 1552000 ≤ completePrimeRungs[k.val]! then ((448590033,694000897181104),694) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock154) = completePrimeBlockValues154[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock154_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock154 = completePrimeBlockValues154[k.val]! := by
  rw [primeSummary_clip completePrimeBlock154_range,completePrimeBlock154_full_summary]
  exact completePrimeBlock154_clipped_summaries k

def completePrimeBlockValues155 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((451525524,703000903052090),703), ((451525524,703000903052090),703), ((451525524,703000903052090),703), ((451525524,703000903052090),703)]

theorem completePrimeBlock155_range : ∀ p ∈ coprimePrimeBlock155, 1552000 < p ∧ p ≤ 1562000 := by decide +kernel

theorem completePrimeBlock155_full_summary :
    primeSummary 1000000000000 1562000 coprimePrimeBlock155 = ((451525524,703000903052090),703) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock155_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 1552000 then 0 else
      if 1562000 ≤ completePrimeRungs[k.val]! then ((451525524,703000903052090),703) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock155) = completePrimeBlockValues155[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock155_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock155 = completePrimeBlockValues155[k.val]! := by
  rw [primeSummary_clip completePrimeBlock155_range,completePrimeBlock155_full_summary]
  exact completePrimeBlock155_clipped_summaries k

def completePrimeBlockValues156 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((445433645,698000890868334),698), ((445433645,698000890868334),698), ((445433645,698000890868334),698), ((445433645,698000890868334),698)]

theorem completePrimeBlock156_range : ∀ p ∈ coprimePrimeBlock156, 1562000 < p ∧ p ≤ 1572000 := by decide +kernel

theorem completePrimeBlock156_full_summary :
    primeSummary 1000000000000 1572000 coprimePrimeBlock156 = ((445433645,698000890868334),698) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock156_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 1562000 then 0 else
      if 1572000 ≤ completePrimeRungs[k.val]! then ((445433645,698000890868334),698) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock156) = completePrimeBlockValues156[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock156_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock156 = completePrimeBlockValues156[k.val]! := by
  rw [primeSummary_clip completePrimeBlock156_range,completePrimeBlock156_full_summary]
  exact completePrimeBlock156_clipped_summaries k

def completePrimeBlockValues157 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((438823905,692000877648846),692), ((438823905,692000877648846),692), ((438823905,692000877648846),692), ((438823905,692000877648846),692)]

theorem completePrimeBlock157_range : ∀ p ∈ coprimePrimeBlock157, 1572000 < p ∧ p ≤ 1582000 := by decide +kernel

theorem completePrimeBlock157_full_summary :
    primeSummary 1000000000000 1582000 coprimePrimeBlock157 = ((438823905,692000877648846),692) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock157_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 1572000 then 0 else
      if 1582000 ≤ completePrimeRungs[k.val]! then ((438823905,692000877648846),692) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock157) = completePrimeBlockValues157[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock157_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock157 = completePrimeBlockValues157[k.val]! := by
  rw [primeSummary_clip completePrimeBlock157_range,completePrimeBlock157_full_summary]
  exact completePrimeBlock157_clipped_summaries k

def completePrimeBlockValues158 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((429750399,682000859501805),682), ((429750399,682000859501805),682), ((429750399,682000859501805),682), ((429750399,682000859501805),682)]

theorem completePrimeBlock158_range : ∀ p ∈ coprimePrimeBlock158, 1582000 < p ∧ p ≤ 1592000 := by decide +kernel

theorem completePrimeBlock158_full_summary :
    primeSummary 1000000000000 1592000 coprimePrimeBlock158 = ((429750399,682000859501805),682) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock158_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 1582000 then 0 else
      if 1592000 ≤ completePrimeRungs[k.val]! then ((429750399,682000859501805),682) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock158) = completePrimeBlockValues158[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock158_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock158 = completePrimeBlockValues158[k.val]! := by
  rw [primeSummary_clip completePrimeBlock158_range,completePrimeBlock158_full_summary]
  exact completePrimeBlock158_clipped_summaries k

def completePrimeBlockValues159 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((344623545,550000689247928),550), ((437689495,699000875380048),699), ((437689495,699000875380048),699), ((437689495,699000875380048),699)]

theorem completePrimeBlock159_range : ∀ p ∈ coprimePrimeBlock159, 1592000 < p ∧ p ≤ 1602000 := by decide +kernel

theorem completePrimeBlock159_full_summary :
    primeSummary 1000000000000 1602000 coprimePrimeBlock159 = ((437689495,699000875380048),699) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock159_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 1592000 then 0 else
      if 1602000 ≤ completePrimeRungs[k.val]! then ((437689495,699000875380048),699) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock159) = completePrimeBlockValues159[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock159_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock159 = completePrimeBlockValues159[k.val]! := by
  rw [primeSummary_clip completePrimeBlock159_range,completePrimeBlock159_full_summary]
  exact completePrimeBlock159_clipped_summaries k

def completePrimeGroupBlockValues15 : Array (Array ((ℕ × ℕ) × ℕ)) := #[completePrimeBlockValues150, completePrimeBlockValues151, completePrimeBlockValues152, completePrimeBlockValues153, completePrimeBlockValues154, completePrimeBlockValues155, completePrimeBlockValues156, completePrimeBlockValues157, completePrimeBlockValues158, completePrimeBlockValues159]
def completePrimeGroupValues15 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((4399386098,6820008798782385),6820), ((4492452048,6969008984914505),6969), ((4492452048,6969008984914505),6969), ((4492452048,6969008984914505),6969)]

theorem completePrimeGroup15_summary_arithmetic : ∀ k : Fin 15,
    ((List.range 10).map (fun i => completePrimeGroupBlockValues15[i]![k.val]!)).sum =
      completePrimeGroupValues15[k.val]! := by decide +kernel

theorem completePrimeGroup15_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeGroupList15 = completePrimeGroupValues15[k.val]! := by
  have h : ∀ i : Fin 10,
      primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeGroupBlocks15[i.val]! =
        completePrimeGroupBlockValues15[i.val]![k.val]! := by
    exact (Fin.cases (completePrimeBlock150_summaries k) (Fin.cases (completePrimeBlock151_summaries k) (Fin.cases (completePrimeBlock152_summaries k) (Fin.cases (completePrimeBlock153_summaries k) (Fin.cases (completePrimeBlock154_summaries k) (Fin.cases (completePrimeBlock155_summaries k) (Fin.cases (completePrimeBlock156_summaries k) (Fin.cases (completePrimeBlock157_summaries k) (Fin.cases (completePrimeBlock158_summaries k) (Fin.cases (completePrimeBlock159_summaries k) (fun i => Fin.elim0 i)))))))))))
  unfold coprimePrimeGroupList15
  rw [primeSummary_flatMap]
  trans ((List.range 10).map (fun i => completePrimeGroupBlockValues15[i]![k.val]!)).sum
  · congr 1
    apply List.map_congr_left
    intro i hi
    exact h ⟨i,List.mem_range.mp hi⟩
  · exact completePrimeGroup15_summary_arithmetic k

end BrunTitchmarsh
