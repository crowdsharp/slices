import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under w9/w9-kantorovich-cond-20-13/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Locked CrowdSharp Wave 9 Constant Specification (`w9-kantorovich-cond-20-13` — Matrix Analysis · Kantorovich Conditioning):
    Kantorovich Reverse Cauchy–Schwarz Constant on Spectral Interval [13, 20] (κ = 20/13).
    Dimension-free Kantorovich (1948) reverse Cauchy–Schwarz constant for positive spectra in [13, 20] (condition ratio κ = 20/13): sharp value (p+q)²/(4pq) = 1089/1040 vs. elementary ratio bound 20/13. -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ (n : ℕ) (w x : Fin n → ℝ),
    (∀ i : Fin n, 0 ≤ w i ∧ (13 : ℝ) ≤ x i ∧ x i ≤ (20 : ℝ)) →
    (∑ i : Fin n, w i * x i) * (∑ i : Fin n, w i / x i) ≤ C * (∑ i : Fin n, w i) ^ 2

theorem target_bound : target_pred (1089/1040) := by
  refine ⟨by norm_num, ?_⟩
  intro n w x h
  let A : ℝ := ∑ i : Fin n, w i * x i
  let B : ℝ := ∑ i : Fin n, w i / x i
  let W : ℝ := ∑ i : Fin n, w i
  have hpos (i : Fin n) : 0 < x i := lt_of_lt_of_le (by norm_num) (h i).2.1
  have hpt (i : Fin n) : w i*x i + (260 : ℝ)*(w i/x i) ≤ (33 : ℝ)*w i := by
    obtain ⟨hwi, hlo, hhi⟩ := h i
    have hsec : x i + (260 : ℝ)/x i ≤ (33 : ℝ) := by
      apply (mul_le_mul_iff_of_pos_right (hpos i)).mp
      rw [add_mul, div_mul_cancel₀ _ (hpos i).ne']
      nlinarith only [mul_nonneg (sub_nonneg.mpr hlo) (sub_nonneg.mpr hhi)]
    calc
      _ = w i*(x i + (260 : ℝ)/x i) := by ring
      _ ≤ w i*(33 : ℝ) := mul_le_mul_of_nonneg_left hsec hwi
      _ = _ := mul_comm _ _
  have hsum : A + (260 : ℝ)*B ≤ (33 : ℝ)*W := by
    simpa only [A, B, W, Finset.sum_add_distrib, ← Finset.mul_sum] using
      (Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n))) (fun i _ => hpt i))
  have hA : 0 ≤ A := Finset.sum_nonneg (fun i _ => mul_nonneg (h i).1 (hpos i).le)
  have hB : 0 ≤ B := Finset.sum_nonneg (fun i _ => div_nonneg (h i).1 (hpos i).le)
  have hnon : 0 ≤ A + (260 : ℝ)*B := add_nonneg hA (mul_nonneg (by norm_num) hB)
  have hsquare := pow_le_pow_left₀ hnon hsum 2
  change A*B ≤ (1089/1040 : ℝ)*W^2
  nlinarith only [hsquare, sq_nonneg (A - (260 : ℝ)*B)]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
