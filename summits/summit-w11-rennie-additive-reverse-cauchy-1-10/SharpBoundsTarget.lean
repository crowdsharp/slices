/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (JSON `summit_id`: `summit-w11-rennie-additive-reverse-cauchy-1-10`, single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under summits/summit-w11-rennie-additive-reverse-cauchy-1-10/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- @donor: additive-reverse-cauchy-on-interval | Weighted mean plus scaled reciprocal mean on a positive interval.
-/
private theorem reverse_cauchy {n : ℕ} (w x : Fin n → ℝ) (lo hi : ℝ)
    (hlo : 0 < lo)
    (hx : ∀ i, 0 ≤ w i ∧ lo ≤ x i ∧ x i ≤ hi)
    (hw : (∑ i, w i) = 1) :
    (∑ i, w i * x i) + lo*hi * (∑ i, w i / x i) ≤ lo+hi := by
  have point (i : Fin n) : w i*x i + lo*hi * (w i/x i) ≤ (lo+hi)*w i := by
    obtain ⟨hwi, hli, hhi⟩ := hx i
    have hxi := hlo.trans_le hli
    have h : (lo*hi)/x i ≤ lo+hi-x i := (div_le_iff₀ hxi).2 (by
      have hp := mul_nonneg (sub_nonneg.mpr hli) (sub_nonneg.mpr hhi)
      nlinarith only [hp])
    calc
      _ = w i * (x i+(lo*hi)/x i) := by ring
      _ ≤ w i * (lo+hi) := mul_le_mul_of_nonneg_left (by linarith only [h]) hwi
      _ = _ := mul_comm _ _
  calc
    _ = ∑ i, (w i*x i + lo*hi*(w i/x i)) := by
      rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ ∑ i, (lo+hi)*w i := Finset.sum_le_sum fun i _ => point i
    _ = _ := by rw [← Finset.mul_sum, hw, mul_one]

example {n : ℕ} (w x : Fin n → ℝ) (hx : ∀ i, 0 ≤ w i ∧ 2 ≤ x i ∧ x i ≤ 5)
    (hw : (∑ i, w i) = 1) :
    (∑ i, w i*x i) + 10 * (∑ i, w i/x i) ≤ 7 := by
  have h := reverse_cauchy w x 2 5 (by norm_num) hx hw
  norm_num at h
  exact h
/- @end_donor -/


open scoped Classical

namespace SharpBounds

/-- Classical ∀n Capstone Summit (`summit-w11-rennie-additive-reverse-cauchy-1-10`, `S-2039`):
    Rennie All-n Additive Reverse Cauchy–Schwarz Inequality on Spectrum [1, 10].
    Proves B. C. Rennie's (1963) additive reverse Cauchy–Schwarz bound 𝔼[X] + 10·𝔼[1/X] ≤ 11 across all discrete probability spaces supported in [1, 10].
    Submit via `POST /api/summits/submit` or PR to `https://github.com/crowdsharp/slices` under `summits/summit-w11-rennie-additive-reverse-cauchy-1-10/`. -/
def target_conjecture : Prop :=
  ∀ (n : ℕ) (w x : Fin n → ℝ),
    (∀ i : Fin n, 0 ≤ w i ∧ (1 : ℝ) ≤ x i ∧ x i ≤ (10 : ℝ)) →
    (∑ i : Fin n, w i) = 1 →
    (∑ i : Fin n, w i * x i) + (10 : ℝ) * (∑ i : Fin n, w i / x i) ≤ (11 : ℝ)

theorem target_theorem : target_conjecture := by
  intro n w x hx hw
  have h := reverse_cauchy w x (1) 10 (by norm_num) hx hw
  norm_num at h ⊢
  exact h

end SharpBounds

#print axioms SharpBounds.target_theorem
