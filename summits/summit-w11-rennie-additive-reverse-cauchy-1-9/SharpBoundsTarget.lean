import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (JSON `summit_id`: `summit-w11-rennie-additive-reverse-cauchy-1-9`, single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under summits/summit-w11-rennie-additive-reverse-cauchy-1-9/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Classical ∀n Capstone Summit (`summit-w11-rennie-additive-reverse-cauchy-1-9`, `S-2038`):
    Rennie All-n Additive Reverse Cauchy–Schwarz Inequality on Spectrum [1, 9].
    Proves B. C. Rennie's (1963) additive reverse Cauchy–Schwarz bound 𝔼[X] + 9·𝔼[1/X] ≤ 10 across all discrete probability spaces supported in [1, 9].
    Submit via `POST /api/summits/submit` or PR to `https://github.com/crowdsharp/slices` under `summits/summit-w11-rennie-additive-reverse-cauchy-1-9/`. -/
def target_conjecture : Prop :=
  ∀ (n : ℕ) (w x : Fin n → ℝ),
    (∀ i : Fin n, 0 ≤ w i ∧ (1 : ℝ) ≤ x i ∧ x i ≤ (9 : ℝ)) →
    (∑ i : Fin n, w i) = 1 →
    (∑ i : Fin n, w i * x i) + (9 : ℝ) * (∑ i : Fin n, w i / x i) ≤ (10 : ℝ)

theorem target_theorem : target_conjecture := by
  intro n w x h hmass
  have hpoint (i : Fin n) : w i * x i + (9 : ℝ) * (w i / x i) ≤ 10 * w i := by
    obtain ⟨hwi, hlo, hhi⟩ := h i
    have hx : 0 < x i := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) hlo
    have hgap := mul_nonneg (sub_nonneg.mpr hlo) (sub_nonneg.mpr hhi)
    have hfrac : (9 : ℝ) / x i ≤ 10 - x i := by
      apply (div_le_iff₀ hx).2
      nlinarith only [hgap]
    calc
      _ = w i * (x i + 9 / x i) := by simp only [div_eq_mul_inv]; ring
      _ ≤ w i * 10 := mul_le_mul_of_nonneg_left (by linarith only [hfrac]) hwi
      _ = 10 * w i := mul_comm _ _
  calc
    _ = ∑ i, (w i * x i + (9 : ℝ) * (w i / x i)) := by
      rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ ∑ i, (10 : ℝ) * w i := Finset.sum_le_sum fun i _ => hpoint i
    _ = 10 := by rw [← Finset.mul_sum, hmass, mul_one]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_theorem
