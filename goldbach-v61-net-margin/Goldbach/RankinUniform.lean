import Goldbach.RankinPrimeMass

/-! Connection of the proved finite series bounds to precompute_rr_above.
The prime-distribution tail inequality is an explicit, still-unproved input. -/
open scoped BigOperators
noncomputable section
namespace Goldbach
namespace RankinSeries

def smallPrimes : Finset ℕ := ArithmeticSupports.roughPrimes 2000
def smallWeight (p : ℕ) : ℝ := 2/(p : ℝ)
def smallRatio (p : ℕ) : ℝ := Real.log (p : ℝ)/Real.log 2000
def smallCorrection (X : ℝ) : ℝ :=
  correctionPolynomial smallPrimes smallWeight smallRatio X+24*expTerm X 24

theorem smallWeight_nonneg (p : ℕ) : 0 ≤ smallWeight p :=
  div_nonneg (by norm_num) (Nat.cast_nonneg p)

theorem smallRatio_bounds {p : ℕ} (hp : p ∈ smallPrimes) :
    0 ≤ smallRatio p ∧ smallRatio p ≤ 1 := by
  have hm := ArithmeticSupports.mem_roughPrimes.mp hp
  have hpR : (1 : ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
  have hp0 : (0 : ℝ) < p := by linarith
  have hp2000 : (p : ℝ) ≤ 2000 := by exact_mod_cast hm.1.le
  have hl : 0 < Real.log 2000 := Real.log_pos (by norm_num)
  refine ⟨div_nonneg (Real.log_nonneg hpR) hl.le, ?_⟩
  exact (div_le_one hl).mpr (Real.log_le_log hp0 hp2000)

theorem small_prime_correction {x X : ℝ} (hx : 0 ≤ x) (hxX : x ≤ X) (hX : X ≤ 4) :
    weightedExp smallPrimes smallWeight smallRatio x-2*ein x ≤ smallCorrection X :=
  correction_tail24 (fun p _ => smallWeight_nonneg p) (fun _ hp => smallRatio_bounds hp)
    small_prime_mass hx hxX hX

theorem small_prime_log_majorant (σ : ℝ) :
    LogDP.rankinLog smallPrimes σ ≤
      weightedExp smallPrimes smallWeight smallRatio (σ*Real.log 2000) := by
  have hP : ∀ p ∈ smallPrimes, 3 ≤ p := by
    intro p hp
    have hm := ArithmeticSupports.mem_roughPrimes.mp hp
    omega
  refine (LogDP.rankinLog_le_linear hP σ).trans_eq ?_
  apply Finset.sum_congr rfl
  intro p hp
  have hm := ArithmeticSupports.mem_roughPrimes.mp hp
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hm.2.2.pos
  have hl : Real.log (2000 : ℝ) ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  have he : smallRatio p*(σ*Real.log 2000) = Real.log (p : ℝ)*σ := by
    unfold smallRatio
    field_simp
    ring
  rw [Real.rpow_def_of_pos hp0, he]
  unfold smallWeight
  ring

/-- The finite part of the code's uniform upper constant. The input htail
isolates the remaining prime-sum/Stieltjes theorem in terms of the exact Ein series. -/
theorem uniform_rankin_log_bound {P : Finset ℕ} (hS : smallPrimes ⊆ P)
    {σ α X E : ℝ} (hx : 0 ≤ σ*Real.log 2000)
    (hxX : σ*Real.log 2000 ≤ X) (hX : X ≤ 4)
    (htail : LogDP.rankinLog (P \ smallPrimes) σ ≤
      2*(ein α-ein (σ*Real.log 2000))+E) :
    LogDP.rankinLog P σ ≤ 2*ein α+smallCorrection X+E := by
  rw [LogDP.rankinLog_split hS]
  have hs := small_prime_log_majorant σ
  have hc := small_prime_correction hx hxX hX
  linarith

/-- Taking the smallest allowed logarithmic denominator makes the finite
correction uniform over every z>=zeff>=2000. -/
theorem scaled_series_range {α zeff z : ℝ} (hα : 0 ≤ α) (hα4 : α ≤ 4)
    (heff : 2000 ≤ zeff) (hz : zeff ≤ z) :
    0 ≤ (α/Real.log z)*Real.log 2000 ∧
    (α/Real.log z)*Real.log 2000 ≤ (α/Real.log zeff)*Real.log 2000 ∧
    (α/Real.log zeff)*Real.log 2000 ≤ 4 := by
  have h2000 : 0 < Real.log (2000 : ℝ) := Real.log_pos (by norm_num)
  have heff0 : 0 < zeff := by linarith
  have hefflog := Real.log_le_log (by norm_num : (0 : ℝ) < 2000) heff
  have hzlog := Real.log_le_log heff0 hz
  have hlogeff : 0 < Real.log zeff := lt_of_lt_of_le h2000 hefflog
  have hlogz : 0 < Real.log z := lt_of_lt_of_le hlogeff hzlog
  refine ⟨mul_nonneg (div_nonneg hα hlogz.le) h2000.le, ?_, ?_⟩
  · exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hα hlogeff hzlog) h2000.le
  · calc
      (α/Real.log zeff)*Real.log 2000 ≤ (α/Real.log 2000)*Real.log 2000 :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hα h2000 hefflog) h2000.le
      _ = α := div_mul_cancel₀ α (ne_of_gt h2000)
      _ ≤ 4 := hα4

/-- Conditional kernel candidate with the 23-term/24th-remainder construction
proved; only its explicit prime-tail and cutoff inputs are assumed here. -/
theorem uniform_rankin_candidate {P : Finset ℕ} (hP : ∀ p ∈ P, 3 ≤ p)
    (hS : smallPrimes ⊆ P) {α zeff z u W E : ℝ} (hα : 0 ≤ α) (hα4 : α ≤ 4)
    (heff : 2000 ≤ zeff) (hz : zeff ≤ z) (hW : z^u ≤ W)
    (htail : LogDP.rankinLog (P \ smallPrimes) (α/Real.log z) ≤
      2*(ein α-ein ((α/Real.log z)*Real.log 2000))+E) :
    1-Real.exp (2*ein α+smallCorrection ((α/Real.log zeff)*Real.log 2000)+E-α*u) ≤
      LogDP.normalizedJ P W := by
  have hr := scaled_series_range hα hα4 heff hz
  have hc := uniform_rankin_log_bound hS hr.1 hr.2.1 hr.2.2 htail
  exact LogDP.rankin_kernel_candidate hP (by linarith) hα hW hc

/-- Every alpha sampled by EIN_TAB lies in the proved [0,4] domain. -/
theorem code_alpha_range {a : ℕ} (ha : a ∈ ({7,11,16,22,29} : Finset ℕ)) :
    0 ≤ (a : ℝ)/10 ∧ (a : ℝ)/10 ≤ 4 := by
  norm_num only [Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl <;> norm_num

end RankinSeries
end Goldbach
