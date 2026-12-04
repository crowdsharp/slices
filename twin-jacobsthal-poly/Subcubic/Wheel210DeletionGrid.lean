import Subcubic.PrimeStepGrid
import Subcubic.Wheel210QuotientRichert

/-! Replace the finite analytic deletion sum by a certificate-ready grid.
Positive cell denominator floors and decreasing cell weights are explicit
finite obligations, rather than assumed numerical window conclusions. -/
namespace Subcubic.Wheel210
open Oppermann Finset
open scoped BigOperators

noncomputable def deletionCellWeight (k a δ : ℝ) (d : ℕ → ℝ) (i : ℕ) : ℝ :=
  (1-k*gridPoint a δ i)/d i

noncomputable def deletionGridBound (X L k a δ : ℝ) (n : ℕ) (d : ℕ → ℝ) : ℝ :=
  (L/Real.log X)*((∑ i ∈ range n, deletionCellWeight k a δ d i*(δ/gridPoint a δ i))+
    5/(a*Real.log X)^3*deletionCellWeight k a δ d 0)

theorem logWeight_le_exponent_left {X k a b : ℝ} {p : ℕ}
    (hX : 1 < X) (hk : 0 < k) (hp : p ∈ primeWindow (X^a) (X^b)) :
    logWeight (X^(1/k)) p ≤ 1-k*a := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (mem_primeWindow.mp hp).1.pos
  change reciprocalWeight (X^(1/k)) p ≤ 1-k*a
  rw [← reciprocalWeight_rpow hX hk.ne']
  exact (strictAntiOn_reciprocalWeight (Real.one_lt_rpow hX (one_div_pos.mpr hk))).antitoneOn
    (Real.rpow_pos_of_pos (by linarith : 0 < X) a) hp0 (mem_primeWindow.mp hp).2.1

theorem normalized_deletion_weight_cell {X L k a b c z d : ℝ} {p : ℕ}
    (hX : 1 < X) (hk : 0 < k) (hb : b ≤ 1/k) (hd : 0 < d)
    (hp : p ∈ primeWindow (X^a) (X^b))
    (hD : d*Real.log X ≤ analyticQuotientDenominator c L z p) :
    Real.log X*logWeight (X^(1/k)) p/analyticQuotientDenominator c L z p ≤ (1-k*a)/d := by
  have hlog := Real.log_pos hX
  have hpp := mem_primeWindow.mp hp
  have hw : 0 ≤ logWeight (X^(1/k)) p := logWeight_nonneg
    (Real.one_lt_rpow hX (one_div_pos.mpr hk))
    (mem_primeWindow.mpr ⟨hpp.1,hpp.2.1,hpp.2.2.trans_le
      (Real.rpow_le_rpow_of_exponent_le hX.le hb)⟩)
  calc
    _ ≤ Real.log X*logWeight (X^(1/k)) p/(d*Real.log X) :=
      div_le_div_of_nonneg_left (mul_nonneg hlog.le hw) (mul_pos hd hlog) hD
    _ = logWeight (X^(1/k)) p/d := by field_simp; ring
    _ ≤ _ := div_le_div_of_nonneg_right (logWeight_le_exponent_left hX hk hp) hd.le

theorem deletionCellWeight_nonneg {k a δ : ℝ} {n i : ℕ} {d : ℕ → ℝ}
    (hk : 0 < k) (hδ : 0 ≤ δ) (hend : gridPoint a δ n ≤ 1/k)
    (hi : i < n) (hd : 0 < d i) : 0 ≤ deletionCellWeight k a δ d i := by
  have hb := (gridPoint_mono hδ hi.le).trans hend
  have hm := (le_div_iff₀ hk).mp hb
  apply div_nonneg _ hd.le
  nlinarith only [hm]

theorem analytic_deletion_step_grid (hprime : ReciprocalPrimeInput)
    {X L k a δ c : ℝ} {n : ℕ} {d : ℕ → ℝ}
    (hX : 1 < X) (hL : 0 ≤ L) (hk : 0 < k) (ha : 0 < a)
    (hδ : 0 < δ) (hn : 0 < n) (hend : gridPoint a δ n = 1/k)
    (hz : 1000 < X^a) (hd : ∀ i < n, 0 < d i)
    (hstep : ∀ i < n-1, deletionCellWeight k a δ d (i+1) ≤ deletionCellWeight k a δ d i)
    (hD : ∀ i < n, ∀ p ∈ primeWindow
      (X^(gridPoint a δ i)) (X^(gridPoint a δ (i+1))),
      d i*Real.log X ≤ analyticQuotientDenominator c L (X^a) p) :
    analyticPrimeDeletionBound c L (X^a) (X^(1/k)) ≤ deletionGridBound X L k a δ n d := by
  have hlog := Real.log_pos hX
  have hg := prime_sum_step_grid_bound hprime hX ha hδ hn hz
    (fun i hi => deletionCellWeight_nonneg hk hδ.le hend.le hi (hd i hi)) hstep
    (φ := fun p => Real.log X*logWeight (X^(1/k)) p/analyticQuotientDenominator c L (X^a) p)
    (fun i hi p hp => normalized_deletion_weight_cell hX hk
      ((gridPoint_mono hδ.le (show i+1 ≤ n by omega)).trans hend.le) (hd i hi) hp (hD i hi p hp))
  rw [hend] at hg
  have hm := mul_le_mul_of_nonneg_left hg (div_nonneg hL hlog.le)
  convert hm using 1
  · unfold analyticPrimeDeletionBound
    rw [mul_sum, mul_sum]
    apply sum_congr rfl
    intro p hp
    symm
    calc
      _ = (L/Real.log X)*Real.log X*
          (logWeight (X^(1/k)) p/((p : ℝ)*analyticQuotientDenominator c L (X^a) p)) := by ring
      _ = _ := by rw [div_mul_cancel₀ _ hlog.ne']

theorem weighted_deletion_grid_234 (hgreaves : GreavesLogInput)
    (hprime : ReciprocalPrimeInput) {X U k a δ : ℝ} {n : ℕ} {d : ℕ → ℝ}
    (hX : 1 < X) (hXU : X < U) (hk : 0 < k) (ha : 0 < a)
    (hδ : 0 < δ) (hn : 0 < n) (hend : gridPoint a δ n = 1/k)
    (hz : 100000 ≤ X^a) (hd : ∀ i < n, 0 < d i)
    (hlower : 15^2*X^(1/k) ≤ (25/162)*(U-X))
    (hupper : (25/162)*(U-X) < (X^a)^5)
    (hstep : ∀ i < n-1, deletionCellWeight k a δ d (i+1) ≤ deletionCellWeight k a δ d i)
    (hD : ∀ i < n, ∀ p ∈ primeWindow
      (X^(gridPoint a δ i)) (X^(gridPoint a δ (i+1))),
      d i*Real.log X ≤ analyticQuotientDenominator (117/50) (U-X) (X^a) p) :
    (∑ p ∈ primeWindow (X^a) (X^(1/k)), logWeight (X^(1/k)) p*
      (siftedSet (divisibleSet (oddRealInterval X U) p) (X^a)).card) ≤
      deletionGridBound X (U-X) k a δ n d :=
  (weighted_prime_deletion_234 hgreaves hprime (by linarith) hXU hz
    (Real.one_lt_rpow hX (one_div_pos.mpr hk)) hlower hupper).trans
    (analytic_deletion_step_grid hprime hX (sub_nonneg.mpr hXU.le) hk ha hδ hn hend
      (by linarith) hd hstep hD)

theorem weighted_deletion_grid_249 (hgreaves : GreavesLogInput)
    (hprime : ReciprocalPrimeInput) {X U k a δ : ℝ} {n : ℕ} {d : ℕ → ℝ}
    (hX : 1 < X) (hXU : X < U) (hk : 0 < k) (ha : 0 < a)
    (hδ : 0 < δ) (hn : 0 < n) (hend : gridPoint a δ n = 1/k)
    (hz : 100000 ≤ X^a) (hd : ∀ i < n, 0 < d i)
    (hlower : 121^2*X^(1/k) ≤ (25/162)*(U-X))
    (hupper : (25/162)*(U-X) < (X^a)^5)
    (hstep : ∀ i < n-1, deletionCellWeight k a δ d (i+1) ≤ deletionCellWeight k a δ d i)
    (hD : ∀ i < n, ∀ p ∈ primeWindow
      (X^(gridPoint a δ i)) (X^(gridPoint a δ (i+1))),
      d i*Real.log X ≤ analyticQuotientDenominator (249/100) (U-X) (X^a) p) :
    (∑ p ∈ primeWindow (X^a) (X^(1/k)), logWeight (X^(1/k)) p*
      (siftedSet (divisibleSet (oddRealInterval X U) p) (X^a)).card) ≤
      deletionGridBound X (U-X) k a δ n d :=
  (weighted_prime_deletion_249 hgreaves hprime (by linarith) hXU hz
    (Real.one_lt_rpow hX (one_div_pos.mpr hk)) hlower hupper).trans
    (analytic_deletion_step_grid hprime hX (sub_nonneg.mpr hXU.le) hk ha hδ hn hend
      (by linarith) hd hstep hD)

end Subcubic.Wheel210
