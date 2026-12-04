import BrunTitchmarsh.CompletePrimeSummaryData
import BrunTitchmarsh.CoprimePrimeGroup25

set_option Elab.async false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
namespace BrunTitchmarsh

attribute [local irreducible] primeSummary

def completePrimeBlockValues250 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((274038693,687000548078417),687)]

theorem completePrimeBlock250_range : ∀ p ∈ coprimePrimeBlock250, 2502000 < p ∧ p ≤ 2512000 := by decide +kernel

theorem completePrimeBlock250_full_summary :
    primeSummary 1000000000000 2512000 coprimePrimeBlock250 = ((274038693,687000548078417),687) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock250_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 2502000 then 0 else
      if 2512000 ≤ completePrimeRungs[k.val]! then ((274038693,687000548078417),687) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock250) = completePrimeBlockValues250[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock250_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock250 = completePrimeBlockValues250[k.val]! := by
  rw [primeSummary_clip completePrimeBlock250_range,completePrimeBlock250_full_summary]
  exact completePrimeBlock250_clipped_summaries k

def completePrimeBlockValues251 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((263416817,663000526834622),663)]

theorem completePrimeBlock251_range : ∀ p ∈ coprimePrimeBlock251, 2512000 < p ∧ p ≤ 2522000 := by decide +kernel

theorem completePrimeBlock251_full_summary :
    primeSummary 1000000000000 2522000 coprimePrimeBlock251 = ((263416817,663000526834622),663) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock251_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 2512000 then 0 else
      if 2522000 ≤ completePrimeRungs[k.val]! then ((263416817,663000526834622),663) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock251) = completePrimeBlockValues251[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock251_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock251 = completePrimeBlockValues251[k.val]! := by
  rw [primeSummary_clip completePrimeBlock251_range,completePrimeBlock251_full_summary]
  exact completePrimeBlock251_clipped_summaries k

def completePrimeBlockValues252 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((282554808,714000565110696),714)]

theorem completePrimeBlock252_range : ∀ p ∈ coprimePrimeBlock252, 2522000 < p ∧ p ≤ 2532000 := by decide +kernel

theorem completePrimeBlock252_full_summary :
    primeSummary 1000000000000 2532000 coprimePrimeBlock252 = ((282554808,714000565110696),714) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock252_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 2522000 then 0 else
      if 2532000 ≤ completePrimeRungs[k.val]! then ((282554808,714000565110696),714) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock252) = completePrimeBlockValues252[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock252_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock252 = completePrimeBlockValues252[k.val]! := by
  rw [primeSummary_clip completePrimeBlock252_range,completePrimeBlock252_full_summary]
  exact completePrimeBlock252_clipped_summaries k

def completePrimeBlockValues253 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((259753397,659000519507799),659)]

theorem completePrimeBlock253_range : ∀ p ∈ coprimePrimeBlock253, 2532000 < p ∧ p ≤ 2542000 := by decide +kernel

theorem completePrimeBlock253_full_summary :
    primeSummary 1000000000000 2542000 coprimePrimeBlock253 = ((259753397,659000519507799),659) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock253_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 2532000 then 0 else
      if 2542000 ≤ completePrimeRungs[k.val]! then ((259753397,659000519507799),659) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock253) = completePrimeBlockValues253[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock253_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock253 = completePrimeBlockValues253[k.val]! := by
  rw [primeSummary_clip completePrimeBlock253_range,completePrimeBlock253_full_summary]
  exact completePrimeBlock253_clipped_summaries k

def completePrimeBlockValues254 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((261091790,665000522184548),665)]

theorem completePrimeBlock254_range : ∀ p ∈ coprimePrimeBlock254, 2542000 < p ∧ p ≤ 2552000 := by decide +kernel

theorem completePrimeBlock254_full_summary :
    primeSummary 1000000000000 2552000 coprimePrimeBlock254 = ((261091790,665000522184548),665) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock254_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 2542000 then 0 else
      if 2552000 ≤ completePrimeRungs[k.val]! then ((261091790,665000522184548),665) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock254) = completePrimeBlockValues254[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock254_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock254 = completePrimeBlockValues254[k.val]! := by
  rw [primeSummary_clip completePrimeBlock254_range,completePrimeBlock254_full_summary]
  exact completePrimeBlock254_clipped_summaries k

def completePrimeBlockValues255 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((270237670,691000540476362),691)]

theorem completePrimeBlock255_range : ∀ p ∈ coprimePrimeBlock255, 2552000 < p ∧ p ≤ 2562000 := by decide +kernel

theorem completePrimeBlock255_full_summary :
    primeSummary 1000000000000 2562000 coprimePrimeBlock255 = ((270237670,691000540476362),691) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock255_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 2552000 then 0 else
      if 2562000 ≤ completePrimeRungs[k.val]! then ((270237670,691000540476362),691) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock255) = completePrimeBlockValues255[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock255_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock255 = completePrimeBlockValues255[k.val]! := by
  rw [primeSummary_clip completePrimeBlock255_range,completePrimeBlock255_full_summary]
  exact completePrimeBlock255_clipped_summaries k

def completePrimeBlockValues256 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((259835468,667000519671954),667)]

theorem completePrimeBlock256_range : ∀ p ∈ coprimePrimeBlock256, 2562000 < p ∧ p ≤ 2572000 := by decide +kernel

theorem completePrimeBlock256_full_summary :
    primeSummary 1000000000000 2572000 coprimePrimeBlock256 = ((259835468,667000519671954),667) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock256_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 2562000 then 0 else
      if 2572000 ≤ completePrimeRungs[k.val]! then ((259835468,667000519671954),667) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock256) = completePrimeBlockValues256[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock256_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock256 = completePrimeBlockValues256[k.val]! := by
  rw [primeSummary_clip completePrimeBlock256_range,completePrimeBlock256_full_summary]
  exact completePrimeBlock256_clipped_summaries k

def completePrimeBlockValues257 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((277064297,714000554129673),714)]

theorem completePrimeBlock257_range : ∀ p ∈ coprimePrimeBlock257, 2572000 < p ∧ p ≤ 2582000 := by decide +kernel

theorem completePrimeBlock257_full_summary :
    primeSummary 1000000000000 2582000 coprimePrimeBlock257 = ((277064297,714000554129673),714) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock257_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 2572000 then 0 else
      if 2582000 ≤ completePrimeRungs[k.val]! then ((277064297,714000554129673),714) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock257) = completePrimeBlockValues257[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock257_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock257 = completePrimeBlockValues257[k.val]! := by
  rw [primeSummary_clip completePrimeBlock257_range,completePrimeBlock257_full_summary]
  exact completePrimeBlock257_clipped_summaries k

def completePrimeBlockValues258 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((260534900,674000521070822),674)]

theorem completePrimeBlock258_range : ∀ p ∈ coprimePrimeBlock258, 2582000 < p ∧ p ≤ 2592000 := by decide +kernel

theorem completePrimeBlock258_full_summary :
    primeSummary 1000000000000 2592000 coprimePrimeBlock258 = ((260534900,674000521070822),674) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock258_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 2582000 then 0 else
      if 2592000 ≤ completePrimeRungs[k.val]! then ((260534900,674000521070822),674) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock258) = completePrimeBlockValues258[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock258_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock258 = completePrimeBlockValues258[k.val]! := by
  rw [primeSummary_clip completePrimeBlock258_range,completePrimeBlock258_full_summary]
  exact completePrimeBlock258_clipped_summaries k

def completePrimeBlockValues259 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((258762619,672000517526236),672)]

theorem completePrimeBlock259_range : ∀ p ∈ coprimePrimeBlock259, 2592000 < p ∧ p ≤ 2602000 := by decide +kernel

theorem completePrimeBlock259_full_summary :
    primeSummary 1000000000000 2602000 coprimePrimeBlock259 = ((258762619,672000517526236),672) := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock259_clipped_summaries : ∀ k : Fin 15,
    (if completePrimeRungs[k.val]! ≤ 2592000 then 0 else
      if 2602000 ≤ completePrimeRungs[k.val]! then ((258762619,672000517526236),672) else
        primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock259) = completePrimeBlockValues259[k.val]! := by
  unfold primeSummary
  decide +kernel

theorem completePrimeBlock259_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeBlock259 = completePrimeBlockValues259[k.val]! := by
  rw [primeSummary_clip completePrimeBlock259_range,completePrimeBlock259_full_summary]
  exact completePrimeBlock259_clipped_summaries k

def completePrimeGroupBlockValues25 : Array (Array ((ℕ × ℕ) × ℕ)) := #[completePrimeBlockValues250, completePrimeBlockValues251, completePrimeBlockValues252, completePrimeBlockValues253, completePrimeBlockValues254, completePrimeBlockValues255, completePrimeBlockValues256, completePrimeBlockValues257, completePrimeBlockValues258, completePrimeBlockValues259]
def completePrimeGroupValues25 : Array ((ℕ × ℕ) × ℕ) := #[((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((0,0),0), ((2667290459,6806005334591129),6806)]

theorem completePrimeGroup25_summary_arithmetic : ∀ k : Fin 15,
    ((List.range 10).map (fun i => completePrimeGroupBlockValues25[i]![k.val]!)).sum =
      completePrimeGroupValues25[k.val]! := by decide +kernel

theorem completePrimeGroup25_summaries (k : Fin 15) :
    primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeGroupList25 = completePrimeGroupValues25[k.val]! := by
  have h : ∀ i : Fin 10,
      primeSummary 1000000000000 completePrimeRungs[k.val]! coprimePrimeGroupBlocks25[i.val]! =
        completePrimeGroupBlockValues25[i.val]![k.val]! := by
    exact (Fin.cases (completePrimeBlock250_summaries k) (Fin.cases (completePrimeBlock251_summaries k) (Fin.cases (completePrimeBlock252_summaries k) (Fin.cases (completePrimeBlock253_summaries k) (Fin.cases (completePrimeBlock254_summaries k) (Fin.cases (completePrimeBlock255_summaries k) (Fin.cases (completePrimeBlock256_summaries k) (Fin.cases (completePrimeBlock257_summaries k) (Fin.cases (completePrimeBlock258_summaries k) (Fin.cases (completePrimeBlock259_summaries k) (fun i => Fin.elim0 i)))))))))))
  unfold coprimePrimeGroupList25
  rw [primeSummary_flatMap]
  trans ((List.range 10).map (fun i => completePrimeGroupBlockValues25[i]![k.val]!)).sum
  · congr 1
    apply List.map_congr_left
    intro i hi
    exact h ⟨i,List.mem_range.mp hi⟩
  · exact completePrimeGroup25_summary_arithmetic k

end BrunTitchmarsh
