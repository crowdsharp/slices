import Goldbach.RankinIntegralBridge

/-! The finite Rankin correction at an arbitrary cutoff. The mass bound is
an explicit input; revision 4 instantiates it with the checked 20,000 certificate.
The prime-tail comparison remains an analytic hypothesis. -/
open scoped BigOperators
noncomputable section
namespace Goldbach
namespace RankinSeries
namespace Cutoff

def primes (p0 : ℕ) : Finset ℕ := ArithmeticSupports.roughPrimes p0
def ratio (p0 p : ℕ) : ℝ := Real.log (p : ℝ)/Real.log (p0 : ℝ)
def correction (p0 : ℕ) (X : ℝ) : ℝ :=
  correctionPolynomial (primes p0) smallWeight (ratio p0) X+24*expTerm X 24

/-- An error for the undoubled prime moment must be doubled when it is
transferred to the logarithmic product. -/
theorem log_tail_of_prime_moment {P S : Finset ℕ} (hP : ∀ p ∈ P, 3 ≤ p)
    {σ I e : ℝ}
    (hmoment : (∑ p ∈ P \ S, ((p : ℝ)^σ-1)/(p : ℝ)) ≤ I+e) :
    LogDP.rankinLog (P \ S) σ ≤ 2*I+2*e := by
  have hlinear := LogDP.rankinLog_le_linear (P := P \ S)
    (fun p hp => hP p (Finset.mem_sdiff.mp hp).1) σ
  calc
    LogDP.rankinLog (P \ S) σ ≤ ∑ p ∈ P \ S, 2*((p : ℝ)^σ-1)/(p : ℝ) := hlinear
    _ = 2*(∑ p ∈ P \ S, ((p : ℝ)^σ-1)/(p : ℝ)) := by
      simp only [mul_div_assoc, Finset.mul_sum]
    _ ≤ 2*(I+e) := mul_le_mul_of_nonneg_left hmoment (by norm_num)
    _ = 2*I+2*e := by ring

theorem ratio_bounds {p0 p : ℕ} (hp0 : 1 < p0) (hp : p ∈ primes p0) :
    0 ≤ ratio p0 p ∧ ratio p0 p ≤ 1 := by
  have hm := ArithmeticSupports.mem_roughPrimes.mp hp
  have hpR : (1 : ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
  have hp0R : (1 : ℝ) < p0 := by exact_mod_cast hp0
  have hp0' : (0 : ℝ) < p := by linarith
  have hpp0 : (p : ℝ) ≤ p0 := by exact_mod_cast hm.1.le
  have hl : 0 < Real.log (p0 : ℝ) := Real.log_pos hp0R
  refine ⟨div_nonneg (Real.log_nonneg hpR) hl.le, ?_⟩
  exact (div_le_one hl).mpr (Real.log_le_log hp0' hpp0)

theorem prime_correction {p0 : ℕ} (hp0 : 1 < p0)
    (hmass : (∑ p ∈ primes p0, smallWeight p) ≤ 12)
    {x X : ℝ} (hx : 0 ≤ x) (hxX : x ≤ X) (hX : X ≤ 4) :
    weightedExp (primes p0) smallWeight (ratio p0) x-2*ein x ≤ correction p0 X :=
  correction_tail24 (fun p _ => smallWeight_nonneg p) (fun _ hp => ratio_bounds hp0 hp)
    hmass hx hxX hX

theorem prime_log_majorant {p0 : ℕ} (hp0 : 1 < p0) (σ : ℝ) :
    LogDP.rankinLog (primes p0) σ ≤
      weightedExp (primes p0) smallWeight (ratio p0) (σ*Real.log (p0 : ℝ)) := by
  have hP : ∀ p ∈ primes p0, 3 ≤ p := by
    intro p hp
    have hm := ArithmeticSupports.mem_roughPrimes.mp hp
    omega
  refine (LogDP.rankinLog_le_linear hP σ).trans_eq ?_
  apply Finset.sum_congr rfl
  intro p hp
  have hm := ArithmeticSupports.mem_roughPrimes.mp hp
  have hpR : (0 : ℝ) < p := by exact_mod_cast hm.2.2.pos
  have hp0R : (1 : ℝ) < p0 := by exact_mod_cast hp0
  have hl : Real.log (p0 : ℝ) ≠ 0 := ne_of_gt (Real.log_pos hp0R)
  have he : ratio p0 p*(σ*Real.log (p0 : ℝ)) = Real.log (p : ℝ)*σ := by
    unfold ratio
    field_simp
    ring
  rw [Real.rpow_def_of_pos hpR, he]
  unfold smallWeight
  ring

theorem uniform_log_bound {p0 : ℕ} (hp0 : 1 < p0)
    (hmass : (∑ p ∈ primes p0, smallWeight p) ≤ 12)
    {P : Finset ℕ} (hS : primes p0 ⊆ P) {σ α X E : ℝ}
    (hx : 0 ≤ σ*Real.log (p0 : ℝ)) (hxX : σ*Real.log (p0 : ℝ) ≤ X) (hX : X ≤ 4)
    (htail : LogDP.rankinLog (P \ primes p0) σ ≤
      2*(ein α-ein (σ*Real.log (p0 : ℝ)))+E) :
    LogDP.rankinLog P σ ≤ 2*ein α+correction p0 X+E := by
  rw [LogDP.rankinLog_split hS]
  have hs := prime_log_majorant hp0 σ
  have hc := prime_correction hp0 hmass hx hxX hX
  linarith

theorem scaled_range {p0 : ℕ} (hp0 : 1 < p0) {α zeff z : ℝ}
    (hα : 0 ≤ α) (hα4 : α ≤ 4) (heff : (p0 : ℝ) ≤ zeff) (hz : zeff ≤ z) :
    0 ≤ (α/Real.log z)*Real.log (p0 : ℝ) ∧
    (α/Real.log z)*Real.log (p0 : ℝ) ≤ (α/Real.log zeff)*Real.log (p0 : ℝ) ∧
    (α/Real.log zeff)*Real.log (p0 : ℝ) ≤ 4 := by
  have hp0R : (1 : ℝ) < p0 := by exact_mod_cast hp0
  have hlog0 := Real.log_pos hp0R
  have hp0pos : (0 : ℝ) < p0 := by linarith
  have heff0 : 0 < zeff := hp0pos.trans_le heff
  have hefflog := Real.log_le_log hp0pos heff
  have hzlog := Real.log_le_log heff0 hz
  have hlogeff : 0 < Real.log zeff := lt_of_lt_of_le hlog0 hefflog
  have hlogz : 0 < Real.log z := lt_of_lt_of_le hlogeff hzlog
  refine ⟨mul_nonneg (div_nonneg hα hlogz.le) hlog0.le, ?_, ?_⟩
  · exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hα hlogeff hzlog) hlog0.le
  · calc
      (α/Real.log zeff)*Real.log (p0 : ℝ) ≤ (α/Real.log (p0 : ℝ))*Real.log (p0 : ℝ) :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hα hlog0 hefflog) hlog0.le
      _ = α := div_mul_cancel₀ α (ne_of_gt hlog0)
      _ ≤ 4 := hα4

theorem uniform_candidate {p0 : ℕ} (hp0 : 1 < p0)
    (hmass : (∑ p ∈ primes p0, smallWeight p) ≤ 12)
    {P : Finset ℕ} (hP : ∀ p ∈ P, 3 ≤ p) (hS : primes p0 ⊆ P)
    {α zeff z u W E : ℝ} (hα : 0 ≤ α) (hα4 : α ≤ 4)
    (heff : (p0 : ℝ) ≤ zeff) (hz : zeff ≤ z) (hW : z^u ≤ W)
    (htail : LogDP.rankinLog (P \ primes p0) (α/Real.log z) ≤
      2*(ein α-ein ((α/Real.log z)*Real.log (p0 : ℝ)))+E) :
    1-Real.exp (2*ein α+correction p0 ((α/Real.log zeff)*Real.log (p0 : ℝ))+E-α*u) ≤
      LogDP.normalizedJ P W := by
  have hp0R : (1 : ℝ) < p0 := by exact_mod_cast hp0
  have hr := scaled_range hp0 hα hα4 heff hz
  have hc := uniform_log_bound hp0 hmass hS hr.1 hr.2.1 hr.2.2 htail
  exact LogDP.rankin_kernel_candidate hP (by linarith) hα hW hc

theorem candidate_of_integral_tail {p0 : ℕ} (hp0 : 1 < p0)
    (hmass : (∑ p ∈ primes p0, smallWeight p) ≤ 12)
    {P : Finset ℕ} (hP : ∀ p ∈ P, 3 ≤ p) (hS : primes p0 ⊆ P)
    {α zeff z u W E : ℝ} (hα : 0 ≤ α) (hα4 : α ≤ 4)
    (heff : (p0 : ℝ) ≤ zeff) (hz : zeff ≤ z) (hW : z^u ≤ W)
    (htail : LogDP.rankinLog (P \ primes p0) (α/Real.log z) ≤
      2*(∫ t in (p0 : ℝ)..z, (t^(α/Real.log z)-1)/(t*Real.log t))+E) :
    1-Real.exp (2*ein α+correction p0 ((α/Real.log zeff)*Real.log (p0 : ℝ))+E-α*u) ≤
      LogDP.normalizedJ P W := by
  have hp0R : (1 : ℝ) < p0 := by exact_mod_cast hp0
  rw [scaled_prime_tail_integral hp0R (heff.trans hz) hα] at htail
  exact uniform_candidate hp0 hmass hP hS hα hα4 heff hz hW htail

end Cutoff
end RankinSeries
end Goldbach
