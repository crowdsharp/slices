import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/- @donor: rational-scaled-log-enclosure | Two-sided rational bounds for logarithms via the atanh series and powers of two. -/
section CrowdSharpDonor
namespace CrowdSharpRationalLog

/-- The first `terms` terms of the atanh expansion of the logarithm. -/
def lower (q : ℚ) (terms : ℕ) : ℚ :=
  2 * ∑ i ∈ Finset.range terms, ((q - 1) / (q + 1)) ^ (2 * i + 1) / (2 * i + 1 : ℕ)

/-- The lower sum plus a geometric majorant of the remaining terms. -/
def upper (q : ℚ) (terms : ℕ) : ℚ :=
  lower q terms + 2 * ((q - 1) / (q + 1)) ^ (2 * terms + 1) /
    (1 - ((q - 1) / (q + 1)) ^ 2)

private theorem transform {q : ℚ} (hq : 1 ≤ q) :
    let z : ℝ := ((q : ℝ) - 1) / ((q : ℝ) + 1)
    0 ≤ z ∧ z < 1 ∧ (1 + z) / (1 - z) = (q : ℝ) := by
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hden : (0 : ℝ) < (q : ℝ) + 1 := by linarith
  refine ⟨div_nonneg (by linarith) hden.le, (div_lt_one hden).2 (by linarith), ?_⟩
  field_simp
  ring

theorem lower_le_log {q : ℚ} (hq : 1 ≤ q) (terms : ℕ) :
    (lower q terms : ℝ) ≤ Real.log (q : ℝ) := by
  obtain ⟨hz₀, hz₁, ratio⟩ := transform hq
  have h := Real.sum_range_le_log_div hz₀ hz₁ terms
  rw [ratio] at h
  unfold lower
  push_cast
  linarith only [h]

theorem log_le_upper {q : ℚ} (hq : 1 ≤ q) (terms : ℕ) :
    Real.log (q : ℝ) ≤ (upper q terms : ℝ) := by
  obtain ⟨hz₀, hz₁, ratio⟩ := transform hq
  have h := Real.log_div_le_sum_range_add hz₀ hz₁ terms
  rw [ratio] at h
  unfold upper lower
  push_cast
  rw [mul_div_assoc]
  linarith only [h]

theorem scaled_bounds (k terms : ℕ) {q lo hi : ℚ} (hq : 1 ≤ q)
    (hlo : lo ≤ k * lower 2 terms + lower q terms)
    (hhi : k * upper 2 terms + upper q terms ≤ hi) :
    (lo : ℝ) ≤ Real.log ((2 : ℝ) ^ k * q) ∧ Real.log ((2 : ℝ) ^ k * q) ≤ hi := by
  have hq₀ : (0 : ℝ) < q := by exact_mod_cast (lt_of_lt_of_le (by norm_num : (0 : ℚ) < 1) hq)
  rw [Real.log_mul (by positivity) hq₀.ne', Real.log_pow]
  have hlo' := (Rat.cast_le (K := ℝ)).2 hlo
  have hhi' := (Rat.cast_le (K := ℝ)).2 hhi
  push_cast at hlo' hhi'
  have h₂ : (1 : ℚ) ≤ 2 := by norm_num
  exact ⟨hlo'.trans (add_le_add
      (mul_le_mul_of_nonneg_left (lower_le_log h₂ terms) (Nat.cast_nonneg k))
      (lower_le_log hq terms)),
    (add_le_add (mul_le_mul_of_nonneg_left (log_le_upper h₂ terms) (Nat.cast_nonneg k))
      (log_le_upper hq terms)).trans hhi'⟩

example : (0.69314718055994 : ℝ) ≤ Real.log 2 := by
  have h : (69314718055994 / 10^14 : ℚ) ≤ lower 2 18 := by decide +kernel
  have h' := ((Rat.cast_le (K := ℝ)).2 h).trans
    (lower_le_log (by norm_num : (1 : ℚ) ≤ 2) 18)
  norm_num at h' ⊢
  exact h'

end CrowdSharpRationalLog
end CrowdSharpDonor
/- @end_donor -/


private theorem log_two_lower : (0.693147180559945309417232 : ℝ) ≤ Real.log 2 := by
  have h : (43321698784996581838577 / 62500000000000000000000 : ℚ) ≤ CrowdSharpRationalLog.lower 2 31 := by decide +kernel
  have h' := ((Rat.cast_le (K := ℝ)).2 h).trans
    (CrowdSharpRationalLog.lower_le_log (by norm_num : (1 : ℚ) ≤ 2) 31)
  norm_num at h' ⊢
  exact h'

private theorem log_two_upper : Real.log 2 ≤ (0.693147180559945309417233 : ℝ) := by
  have h : CrowdSharpRationalLog.upper 2 31 ≤ (693147180559945309417233 / 1000000000000000000000000 : ℚ) := by decide +kernel
  have h' := (CrowdSharpRationalLog.log_le_upper (by norm_num : (1 : ℚ) ≤ 2) 31).trans
    ((Rat.cast_le (K := ℝ)).2 h)
  norm_num at h' ⊢
  exact h'

set_option maxHeartbeats 400000

noncomputable section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under bi/b58-binary-entropy-lower-4p/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Binary Entropy Quadratic Lower Bound:
    for `p ∈ (0, 1)`, `C · 4 p (1 - p) ≤ -p log p - (1 - p) log(1 - p)` (exact `C = log 2`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ p : ℝ, 0 < p → p < 1 →
    C * (4 * p * (1 - p)) ≤ -(p * Real.log p + (1 - p) * Real.log (1 - p))

private theorem entropyFormula (x : ℝ) :
    Real.binEntropy x = -(x * Real.log x + (1 - x) * Real.log (1 - x)) := by
  simp only [Real.binEntropy, Real.log_inv]
  ring

private theorem entropyHalf :
    Real.binEntropy ((1 : ℝ) / 2) = Real.log 2 := by
  simpa only [one_div] using Real.binEntropy_two_inv

private theorem hasDerivAt_complement (x : ℝ) :
    HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by
  simpa only [id_eq] using (hasDerivAt_id x).const_sub (1 : ℝ)

private def variance (x : ℝ) : ℝ := x * (1 - x)

private theorem hasDerivAt_variance (x : ℝ) :
    HasDerivAt variance (1 - 2*x) x := by
  convert (hasDerivAt_id x).mul (hasDerivAt_complement x) using 1
  · rfl
  · simp only [id_eq]
    ring

private def logBalance (x : ℝ) : ℝ :=
  x^2 * Real.log x - (1 - x)^2 * Real.log (1 - x)

private def logBalanceSlope (x : ℝ) : ℝ :=
  (2 * (x * Real.log x) + x) + (2 * ((1 - x) * Real.log (1 - x)) + (1 - x))

private theorem hasDerivAt_sq_mul_log {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun t : ℝ => t^2 * Real.log t) (2*(x * Real.log x) + x) x := by
  convert (hasDerivAt_id x).mul (Real.hasDerivAt_mul_log hx) using 1
  · funext t
    simp only [Pi.mul_apply, id_eq]
    ring
  · simp only [id_eq]
    ring

private theorem hasDerivAt_logBalance {x : ℝ} (hx : x ≠ 0) (hy : 1 - x ≠ 0) :
    HasDerivAt logBalance (logBalanceSlope x) x := by
  convert (hasDerivAt_sq_mul_log hx).sub
    ((hasDerivAt_sq_mul_log hy).comp x (hasDerivAt_complement x)) using 1
  · rfl
  · simp only [logBalanceSlope]
    ring

private theorem hasDerivAt_logBalanceSlope {x : ℝ} (hx : x ≠ 0) (hy : 1 - x ≠ 0) :
    HasDerivAt logBalanceSlope (2*Real.log x - 2*Real.log (1-x)) x := by
  have hd (a : ℝ) (ha : a ≠ 0) :
      HasDerivAt (fun t => 2*(t*Real.log t)+t) (2*(Real.log a+1)+1) a :=
    ((Real.hasDerivAt_mul_log ha).const_mul 2).add (hasDerivAt_id a)
  convert (hd x hx).add ((hd _ hy).comp x (hasDerivAt_complement x)) using 1
  · rfl
  · ring

private theorem logBalanceSign {x : ℝ} (hx : 0 ≤ x) (hy : x ≤ 1/2) :
    0 ≤ logBalance x := by
  have hcont : Continuous (fun t : ℝ => t^2 * Real.log t) := by
    convert continuous_id.mul Real.continuous_mul_log using 1
    funext t
    simp only [Pi.mul_apply, id_eq]
    ring
  have h : ConcaveOn ℝ (Set.Icc 0 (1/2)) logBalance := by
    apply concaveOn_of_hasDerivWithinAt2_nonpos (f' := logBalanceSlope)
      (f'' := fun t => 2*Real.log t - 2*Real.log (1-t)) (convex_Icc _ _)
    · exact (hcont.sub (hcont.comp (continuous_const.sub continuous_id))).continuousOn
    · intro t ht
      rw [interior_Icc] at ht
      exact (hasDerivAt_logBalance ht.1.ne' (by linarith [ht.2])).hasDerivWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      exact (hasDerivAt_logBalanceSlope ht.1.ne' (by linarith [ht.2])).hasDerivWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have hlog := Real.log_le_log ht.1 (show t ≤ 1-t by linarith [ht.2])
      linarith
  have hc := h.2 (show (0 : ℝ) ∈ Set.Icc 0 (1/2) by norm_num)
    (show (1/2 : ℝ) ∈ Set.Icc 0 (1/2) by norm_num)
    (show 0 ≤ (1 : ℝ) - 2*x by linarith) (show 0 ≤ 2*x by positivity)
    (show (1 - 2*x) + 2*x = 1 by ring)
  have he : ((1 - 2*x) • (0 : ℝ)) + ((2*x) • (1/2 : ℝ)) = x := by
    simp only [smul_eq_mul]
    ring
  rw [he] at hc
  have h0 : logBalance 0 = 0 := by simp [logBalance]
  have h1 : logBalance (1/2) = 0 := by
    rw [logBalance, show (1:ℝ) - 1/2 = 1/2 by norm_num, sub_self]
  simpa only [h0, h1, smul_zero, add_zero] using hc

private theorem entropyLowerHalf {p : ℝ} (hp : 0 < p) (hh : p ≤ 1/2) :
    Real.log 2 * (4*p*(1-p)) ≤ Real.binEntropy p := by
  have hpos (x : ℝ) (hx : x ∈ Set.Icc p (1/2)) : 0 < variance x :=
    mul_pos (hp.trans_le hx.1) (by linarith [hx.2])
  have hanti : AntitoneOn (fun t => Real.binEntropy t / variance t) (Set.Icc p (1/2)) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun t => -logBalance t / (variance t)^2)
      (convex_Icc _ _)
    · exact Real.binEntropy_continuous.continuousOn.div (by unfold variance; fun_prop)
        (fun x hx => (hpos x hx).ne')
    · intro x hx
      rw [interior_Icc] at hx
      have hx0 : 0 < x := hp.trans hx.1
      have hx1 : x < 1 := by linarith [hx.2]
      apply HasDerivAt.hasDerivWithinAt
      convert (Real.hasDerivAt_binEntropy hx0.ne' hx1.ne).div (hasDerivAt_variance x)
        (hpos x ⟨hx.1.le, hx.2.le⟩).ne' using 1
      rw [entropyFormula]
      dsimp only [variance, logBalance]
      ring
    · intro x hx
      rw [interior_Icc] at hx
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr
        (logBalanceSign (hp.trans hx.1).le hx.2.le)) (sq_nonneg _)
  have hc := hanti ⟨le_rfl, hh⟩ ⟨hh, le_rfl⟩ hh
  change Real.binEntropy (1/2) / variance (1/2) ≤ Real.binEntropy p / variance p at hc
  rw [entropyHalf] at hc
  have h := (le_div_iff₀ (hpos p ⟨le_rfl, hh⟩)).mp hc
  norm_num [variance] at h
  linarith

theorem target_bound : target_pred (0.693147180559945309417232) := by
  intro p hp h1
  rw [← entropyFormula]
  have h : Real.log 2 * (4*p*(1-p)) ≤ Real.binEntropy p := by
    by_cases hh : p ≤ 1/2
    · exact entropyLowerHalf hp hh
    · have H := entropyLowerHalf (p := 1-p) (by linarith) (by linarith)
      rw [Real.binEntropy_one_sub, show 4*(1-p)*(1-(1-p)) = 4*p*(1-p) by ring] at H
      exact H
  exact (mul_le_mul_of_nonneg_right log_two_lower (by positivity)).trans h

example : target_pred ((43321698784996581838577 : ℝ) / 62500000000000000000000) := by
  convert target_bound using 1 <;> norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
