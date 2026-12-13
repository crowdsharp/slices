import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Convex.Mul
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Sharp quadratic lower bound on binary entropy: `C * p * (1 - p) ≤ -(p * log p + (1-p) * log (1-p)) / log 2` (`C = 4`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ p : ℝ, 0 < p → p < 1 →
    C * p * (1 - p) ≤ -(p * Real.log p + (1 - p) * Real.log (1 - p)) / Real.log 2

end SharpBounds

namespace SharpBounds

private theorem logSeriesOver (x : ℝ) (hx : 0 < x) (hx' : x < 1) :
    HasSum (fun n : ℕ => x^n/(n+1:ℝ)) (-Real.log (1-x)/x) := by
  have h := (Real.hasSum_pow_div_log_of_abs_lt_one (by rwa [abs_of_pos hx])).div_const x
  convert h using 1
  funext n
  rw [pow_succ]
  field_simp [hx.ne',show (n:ℝ)+1 ≠ 0 by positivity]

private theorem midPowers (p : ℝ) (hp : 0 < p) (hp' : p < 1) (n : ℕ) :
    2*(1/2:ℝ)^n ≤ p^n + (1-p)^n := by
  have a : p ∈ Set.Ici (0:ℝ) := hp.le
  have b : 1-p ∈ Set.Ici (0:ℝ) := (sub_pos.mpr hp').le
  have hc : ConvexOn ℝ (Set.Ici (0:ℝ)) (fun x : ℝ => x^n) := convexOn_pow n
  have h : ((1/2:ℝ) • p + (1/2:ℝ) • (1-p))^n ≤
      (1/2:ℝ) • p^n + (1/2:ℝ) • (1-p)^n :=
    hc.2 a b (by norm_num) (by norm_num) (by norm_num)
  simp only [smul_eq_mul] at h
  rw [show (1/2:ℝ)*p+(1/2)*(1-p)=1/2 by ring] at h
  linarith only [h]

theorem target_bound : target_pred (4 : ℝ) := by
  intro p hp hp'
  have hq : 0 < 1-p := sub_pos.mpr hp'
  have hq' : 1-p < 1 := by linarith only [hp]
  have hhalf := (logSeriesOver (1/2:ℝ) (by norm_num) (by norm_num)).mul_left (2:ℝ)
  have hpq := (logSeriesOver p hp hp').add (logSeriesOver (1-p) hq hq')
  have hterm (n : ℕ) :
      (2:ℝ)*((1/2:ℝ)^n/(n+1:ℝ)) ≤ p^n/(n+1:ℝ) + (1-p)^n/(n+1:ℝ) := by
    rw [← mul_div_assoc,← add_div]
    exact div_le_div_of_nonneg_right (midPowers p hp hp' n) (by positivity)
  have hle := hhalf.summable.tsum_le_tsum hterm hpq.summable
  rw [hhalf.tsum_eq,hpq.tsum_eq] at hle
  rw [show (1:ℝ)-1/2=(2:ℝ)⁻¹ by norm_num,Real.log_inv,
    show (1:ℝ)-(1-p)=p by ring] at hle
  have product : (4 * Real.log 2) * (p*(1-p)) ≤
      (-Real.log (1-p)/p + -Real.log p/(1-p))*(p*(1-p)) := by
    apply mul_le_mul_of_nonneg_right _ (mul_nonneg hp.le hq.le)
    linarith only [hle]
  have he : (-Real.log (1-p)/p + -Real.log p/(1-p))*(p*(1-p)) =
      -(p*Real.log p+(1-p)*Real.log (1-p)) := by
    field_simp [hp.ne',hq.ne']
    <;> ring
  rw [he] at product
  exact (le_div_iff₀ (Real.log_pos (by norm_num))).2 (by linarith only [product])

end SharpBounds

#print axioms SharpBounds.target_bound
