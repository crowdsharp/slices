import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/- @donor: finite-weighted-variance-box | Weighted variance nonnegativity and interval ceiling -/
private theorem weightedVariance_nonneg (n : ℕ) (w z : Fin n → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hmass : ∑ i, w i = 1) :
    0 ≤ (∑ i, w i * (z i)^2) - (∑ i, w i * z i)^2 := by
  let m : ℝ := ∑ i, w i * z i
  have hpos : 0 ≤ ∑ i, w i * (z i - m)^2 :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (sq_nonneg _))
  have heq : (∑ i, w i * (z i - m)^2) =
      (∑ i, w i * (z i)^2) - (2*m)*m + m^2 := by
    calc
      _ = ∑ i, (w i * (z i)^2 - (2*m)*(w i*z i) + m^2*w i) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hmass, mul_one]
        rfl
  rw [heq] at hpos
  change 0 ≤ (∑ i, w i * (z i)^2) - m^2
  nlinarith only [hpos]

private theorem weightedVariance_le (n : ℕ) (w z : Fin n → ℝ) (D : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ D) :
    (∑ i, w i * (z i)^2) - (∑ i, w i * z i)^2 ≤ D^2 / 4 := by
  have hsecond : (∑ i, w i * (z i)^2) ≤ D * (∑ i, w i * z i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    simpa only [pow_two, ← mul_assoc, mul_comm D (w i)] using
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hz i).2 (hw i)) (hz i).1)
  nlinarith only [hsecond, sq_nonneg ((∑ i, w i * z i) - D / 2)]

example (n : ℕ) (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i) :
    (∑ i, w i * (0 : ℝ)^2) - (∑ i, w i * 0)^2 ≤ (1 : ℝ)^2 / 4 :=
  weightedVariance_le n w (fun _ => 0) 1 hw (fun _ => ⟨le_rfl, zero_le_one⟩)
/- @end_donor -/

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under w1/w10-gruss-covariance-box-1-by-1/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Locked CrowdSharp Wave 10 Constant Specification (`w10-gruss-covariance-box-1-by-1` — Probability & Numerical Integration · Grüss Bounds):
    Grüss Exact Discrete Covariance Ceiling on Box [0, 1] × [0, 1].
    Gerhard Grüss's (1935) exact covariance upper bound AB/4 = 1/4 for arbitrary probability measures on [0, 1] × [0, 1], 4× sharper than the uncentered product bound 1. -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ (n : ℕ) (w u v : Fin n → ℝ),
    (∀ i : Fin n, 0 ≤ w i ∧ 0 ≤ u i ∧ u i ≤ (1 : ℝ) ∧ 0 ≤ v i ∧ v i ≤ (1 : ℝ)) →
    (∑ i : Fin n, w i) = 1 →
    |(∑ i : Fin n, w i * u i * v i) - (∑ i : Fin n, w i * u i) * (∑ i : Fin n, w i * v i)| ≤ C

theorem target_bound : target_pred (1/4) := by
  refine ⟨by norm_num, ?_⟩
  intro n w u v h hmass
  have hw : ∀ i, 0 ≤ w i := fun i => (h i).1
  have hu := weightedVariance_le n w u 1 hw (fun i => ⟨(h i).2.1, (h i).2.2.1⟩)
  have hv := weightedVariance_le n w v 1 hw (fun i => ⟨(h i).2.2.2.1, (h i).2.2.2.2⟩)
  let mu : ℝ := ∑ i : Fin n, w i * u i
  let mv : ℝ := ∑ i : Fin n, w i * v i
  let uu : ℝ := ∑ i : Fin n, w i * (u i)^2
  let vv : ℝ := ∑ i : Fin n, w i * (v i)^2
  let uv : ℝ := ∑ i : Fin n, w i * u i * v i
  have hcov (s : ℝ) :
      0 ≤ (1 : ℝ)^2*(uu-mu^2) + (s*1)^2*(vv-mv^2) +
        (2*1*s*1)*(uv-mu*mv) := by
    let z (i : Fin n) : ℝ := 1 * u i + s * 1 * v i
    have hzMean : (∑ i, w i * z i) = 1 * mu + (s*1) * mv := by
      calc
        _ = ∑ i, (1*(w i*u i) + (s*1)*(w i*v i)) := by
          apply Finset.sum_congr rfl
          intro i _
          dsimp only [z]
          ring
        _ = _ := by simp only [Finset.sum_add_distrib, ← Finset.mul_sum]; rfl
    have hzSecond : (∑ i, w i * (z i)^2) =
        (1 : ℝ)^2*uu + (s*1)^2*vv + (2*1*s*1)*uv := by
      calc
        _ = ∑ i, ((1 : ℝ)^2*(w i*(u i)^2) + (s*1)^2*(w i*(v i)^2) +
                (2*1*s*1)*(w i*u i*v i)) := by
          apply Finset.sum_congr rfl
          intro i _
          dsimp only [z]
          ring
        _ = _ := by simp only [Finset.sum_add_distrib, ← Finset.mul_sum]; rfl
    have hz := weightedVariance_nonneg n w z hw hmass
    rw [hzMean, hzSecond] at hz
    convert hz using 1; ring
  have hp := hcov 1
  have hm := hcov (-1)
  change uu - mu^2 ≤ (1 : ℝ)^2 / 4 at hu
  change vv - mv^2 ≤ (1 : ℝ)^2 / 4 at hv
  change |uv - mu * mv| ≤ (1/4 : ℝ)
  exact abs_le.2 ⟨by nlinarith only [hp, hu, hv], by nlinarith only [hm, hu, hv]⟩

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
