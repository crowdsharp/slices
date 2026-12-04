import BrunTitchmarsh.CompletePrimeSummaryData
import BrunTitchmarsh.CoprimePrimeGroup19

set_option Elab.async false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
namespace BrunTitchmarsh

attribute [local irreducible] primeSummary

def completePrimeBlockValues190 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((365486370,697000730973793),697), ((365486370,697000730973793),697), ((365486370,697000730973793),697)]

theorem completePrimeBlock190_range : ∀ p ∈ coprimePrimeBlock190, 1902000 < p ∧ p ≤ 1912000 := by decide +kernel

theorem completePrimeBlock190_full_summary :
    primeSummary 1000000000000 1912000 coprimePrimeBlock190 = ((365486370,697000730973793),697) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock190_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 1902000 then 0 else
      if 1912000 ≤ completePrimeRungs[k.val]! then ((365486370,697000730973793),697) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock190) = completePrimeBlockValues190[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock190_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock190 = completePrimeBlockValues190[k.val]! := by
  rw [primeSummary_clip completePrimeBlock190_range,completePrimeBlock190_full_summary]
  exact completePrimeBlock190_clipped_summaries k

def completePrimeBlockValues191 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((365163664,700000730328374),700), ((365163664,700000730328374),700), ((365163664,700000730328374),700)]

theorem completePrimeBlock191_range : ∀ p ∈ coprimePrimeBlock191, 1912000 < p ∧ p ≤ 1922000 := by decide +kernel

theorem completePrimeBlock191_full_summary :
    primeSummary 1000000000000 1922000 coprimePrimeBlock191 = ((365163664,700000730328374),700) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock191_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 1912000 then 0 else
      if 1922000 ≤ completePrimeRungs[k.val]! then ((365163664,700000730328374),700) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock191) = completePrimeBlockValues191[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock191_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock191 = completePrimeBlockValues191[k.val]! := by
  rw [primeSummary_clip completePrimeBlock191_range,completePrimeBlock191_full_summary]
  exact completePrimeBlock191_clipped_summaries k

def completePrimeBlockValues192 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((365322919,704000730646884),704), ((365322919,704000730646884),704), ((365322919,704000730646884),704)]

theorem completePrimeBlock192_range : ∀ p ∈ coprimePrimeBlock192, 1922000 < p ∧ p ≤ 1932000 := by decide +kernel

theorem completePrimeBlock192_full_summary :
    primeSummary 1000000000000 1932000 coprimePrimeBlock192 = ((365322919,704000730646884),704) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock192_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 1922000 then 0 else
      if 1932000 ≤ completePrimeRungs[k.val]! then ((365322919,704000730646884),704) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock192) = completePrimeBlockValues192[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock192_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock192 = completePrimeBlockValues192[k.val]! := by
  rw [primeSummary_clip completePrimeBlock192_range,completePrimeBlock192_full_summary]
  exact completePrimeBlock192_clipped_summaries k

def completePrimeBlockValues193 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((352595763,683000705192572),683), ((352595763,683000705192572),683), ((352595763,683000705192572),683)]

theorem completePrimeBlock193_range : ∀ p ∈ coprimePrimeBlock193, 1932000 < p ∧ p ≤ 1942000 := by decide +kernel

theorem completePrimeBlock193_full_summary :
    primeSummary 1000000000000 1942000 coprimePrimeBlock193 = ((352595763,683000705192572),683) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock193_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 1932000 then 0 else
      if 1942000 ≤ completePrimeRungs[k.val]! then ((352595763,683000705192572),683) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock193) = completePrimeBlockValues193[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock193_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock193 = completePrimeBlockValues193[k.val]! := by
  rw [primeSummary_clip completePrimeBlock193_range,completePrimeBlock193_full_summary]
  exact completePrimeBlock193_clipped_summaries k

def completePrimeBlockValues194 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((355439938,692000710880911),692), ((355439938,692000710880911),692), ((355439938,692000710880911),692)]

theorem completePrimeBlock194_range : ∀ p ∈ coprimePrimeBlock194, 1942000 < p ∧ p ≤ 1952000 := by decide +kernel

theorem completePrimeBlock194_full_summary :
    primeSummary 1000000000000 1952000 coprimePrimeBlock194 = ((355439938,692000710880911),692) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock194_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 1942000 then 0 else
      if 1952000 ≤ completePrimeRungs[k.val]! then ((355439938,692000710880911),692) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock194) = completePrimeBlockValues194[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock194_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock194 = completePrimeBlockValues194[k.val]! := by
  rw [primeSummary_clip completePrimeBlock194_range,completePrimeBlock194_full_summary]
  exact completePrimeBlock194_clipped_summaries k

def completePrimeBlockValues195 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((354623039,694000709247133),694), ((354623039,694000709247133),694), ((354623039,694000709247133),694)]

theorem completePrimeBlock195_range : ∀ p ∈ coprimePrimeBlock195, 1952000 < p ∧ p ≤ 1962000 := by decide +kernel

theorem completePrimeBlock195_full_summary :
    primeSummary 1000000000000 1962000 coprimePrimeBlock195 = ((354623039,694000709247133),694) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock195_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 1952000 then 0 else
      if 1962000 ≤ completePrimeRungs[k.val]! then ((354623039,694000709247133),694) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock195) = completePrimeBlockValues195[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock195_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock195 = completePrimeBlockValues195[k.val]! := by
  rw [primeSummary_clip completePrimeBlock195_range,completePrimeBlock195_full_summary]
  exact completePrimeBlock195_clipped_summaries k

def completePrimeBlockValues196 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((331484585,652000662970133),652), ((331484585,652000662970133),652), ((331484585,652000662970133),652)]

theorem completePrimeBlock196_range : ∀ p ∈ coprimePrimeBlock196, 1962000 < p ∧ p ≤ 1972000 := by decide +kernel

theorem completePrimeBlock196_full_summary :
    primeSummary 1000000000000 1972000 coprimePrimeBlock196 = ((331484585,652000662970133),652) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock196_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 1962000 then 0 else
      if 1972000 ≤ completePrimeRungs[k.val]! then ((331484585,652000662970133),652) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock196) = completePrimeBlockValues196[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock196_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock196 = completePrimeBlockValues196[k.val]! := by
  rw [primeSummary_clip completePrimeBlock196_range,completePrimeBlock196_full_summary]
  exact completePrimeBlock196_clipped_summaries k

def completePrimeBlockValues197 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((349006314,690000698013658),690), ((349006314,690000698013658),690), ((349006314,690000698013658),690)]

theorem completePrimeBlock197_range : ∀ p ∈ coprimePrimeBlock197, 1972000 < p ∧ p ≤ 1982000 := by decide +kernel

theorem completePrimeBlock197_full_summary :
    primeSummary 1000000000000 1982000 coprimePrimeBlock197 = ((349006314,690000698013658),690) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock197_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 1972000 then 0 else
      if 1982000 ≤ completePrimeRungs[k.val]! then ((349006314,690000698013658),690) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock197) = completePrimeBlockValues197[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock197_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock197 = completePrimeBlockValues197[k.val]! := by
  rw [primeSummary_clip completePrimeBlock197_range,completePrimeBlock197_full_summary]
  exact completePrimeBlock197_clipped_summaries k

def completePrimeBlockValues198 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((349273366,694000698547782),694), ((349273366,694000698547782),694), ((349273366,694000698547782),694)]

theorem completePrimeBlock198_range : ∀ p ∈ coprimePrimeBlock198, 1982000 < p ∧ p ≤ 1992000 := by decide +kernel

theorem completePrimeBlock198_full_summary :
    primeSummary 1000000000000 1992000 coprimePrimeBlock198 = ((349273366,694000698547782),694) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock198_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 1982000 then 0 else
      if 1992000 ≤ completePrimeRungs[k.val]! then ((349273366,694000698547782),694) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock198) = completePrimeBlockValues198[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock198_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock198 = completePrimeBlockValues198[k.val]! := by
  rw [primeSummary_clip completePrimeBlock198_range,completePrimeBlock198_full_summary]
  exact completePrimeBlock198_clipped_summaries k

def completePrimeBlockValues199 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((283564459,566000567129756),566), ((351031480,701000702063993),701), ((351031480,701000702063993),701)]

theorem completePrimeBlock199_range : ∀ p ∈ coprimePrimeBlock199, 1992000 < p ∧ p ≤ 2002000 := by decide +kernel

theorem completePrimeBlock199_full_summary :
    primeSummary 1000000000000 2002000 coprimePrimeBlock199 = ((351031480,701000702063993),701) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock199_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 1992000 then 0 else
      if 2002000 ≤ completePrimeRungs[k.val]! then ((351031480,701000702063993),701) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock199) = completePrimeBlockValues199[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock199_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock199 = completePrimeBlockValues199[k.val]! := by
  rw [primeSummary_clip completePrimeBlock199_range,completePrimeBlock199_full_summary]
  exact completePrimeBlock199_clipped_summaries k

def completePrimeGroupBlockValues19 : Array (Array ((ℕ × ℕ) × ℕ)) := #[completePrimeBlockValues190, completePrimeBlockValues191, completePrimeBlockValues192, completePrimeBlockValues193, completePrimeBlockValues194, completePrimeBlockValues195, completePrimeBlockValues196, completePrimeBlockValues197, completePrimeBlockValues198, completePrimeBlockValues199]
def completePrimeGroupValues19 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((3471960417,6772006943930996),6772), ((3539427438,6907007078865233),6907), ((3539427438,6907007078865233),6907)]

theorem completePrimeGroup19_summary_arithmetic : ∀ k : Fin 15,
    ((List.range 10).map (fun i => completePrimeGroupBlockValues19[i]![k.val]!)).sum =
      completePrimeGroupValues19[k.val]! := by decide +kernel

theorem completePrimeGroup19_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeGroupList19 = completePrimeGroupValues19[k.val]! := by
  have h : ∀ i : Fin 10,
      primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeGroupBlocks19[i.val]! =
        completePrimeGroupBlockValues19[i.val]![k.val]! := by
    exact (Fin.cases (completePrimeBlock190_summaries k) (Fin.cases (completePrimeBlock191_summaries k) (Fin.cases (completePrimeBlock192_summaries k) (Fin.cases (completePrimeBlock193_summaries k) (Fin.cases (completePrimeBlock194_summaries k) (Fin.cases (completePrimeBlock195_summaries k) (Fin.cases (completePrimeBlock196_summaries k) (Fin.cases (completePrimeBlock197_summaries k) (Fin.cases (completePrimeBlock198_summaries k) (Fin.cases (completePrimeBlock199_summaries k) (fun i => Fin.elim0 i)))))))))))
  unfold coprimePrimeGroupList19
  rw [primeSummary_flatMap]
  trans ((List.range 10).map (fun i => completePrimeGroupBlockValues19[i]![k.val]!)).sum
  · congr 1
    apply List.map_congr_left
    intro i hi
    exact h ⟨i,List.mem_range.mp hi⟩
  · exact completePrimeGroup19_summary_arithmetic k

end BrunTitchmarsh
