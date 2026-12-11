/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (JSON `summit_id`: `summit-paley-zygmund-second-moment-anticonc`, single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under summits/summit-paley-zygmund-second-moment-anticonc/ (exclude .lake/) -/

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

open scoped Classical

namespace SharpBounds

/-- Grand Problem Specification — Paley–Zygmund Second-Moment Anti-Concentration Inequality (`summit-paley-zygmund-second-moment-anticonc`):
    For every nonnegative random variable Z ≥ 0 with positive second moment E[Z²] > 0 and every threshold θ ∈ [0, 1], Pr[Z > θ E[Z]] ≥ (1 − θ)² (E[Z])² / E[Z²] — the universal anti-concentration engine of random graph thresholds, Littlewood–Offord, and Rademacher Khintchine bounds!
    Export required in `SharpBoundsTarget.lean`:
      `theorem target_theorem : target_conjecture := ...`
    using standard Lean 4 axioms only (`--trust=0`, `0 sorry`, `leanprover/lean4:v4.36.0`). 
    Submit via `POST /api/summits/submit` or PR to `https://github.com/crowdsharp/slices` under `summits/summit-paley-zygmund-second-moment-anticonc/`. -/
def target_conjecture : Prop :=
  ∀ (n : ℕ) (p Z : Fin n → ℝ) (θ : ℝ),
    (∀ i : Fin n, 0 ≤ p i ∧ 0 ≤ Z i) →
    (∑ i : Fin n, p i = 1) →
    0 ≤ θ → θ ≤ 1 →
    0 < (∑ i : Fin n, p i * ((Z i) ^ 2)) →
    let μ := ∑ i : Fin n, p i * Z i
    (((1 - θ) ^ 2) * (μ ^ 2)) / (∑ i : Fin n, p i * ((Z i) ^ 2)) ≤
      (∑ i ∈ Finset.univ.filter (fun i : Fin n => θ * μ < Z i), p i)

theorem target_theorem : target_conjecture := by
  intro n p Z θ hp hsum hθ hθ₁ hmoment
  classical
  let μ := ∑ i, p i * Z i
  let S := Finset.univ.filter (fun i : Fin n => θ*μ < Z i)
  let T := (Finset.univ : Finset (Fin n)) \ S
  let W := ∑ i ∈ S, p i
  let Y := ∑ i ∈ S, p i*Z i
  let A := ∑ i : Fin n, p i*(Z i)^2
  have hμ : 0 ≤ μ := Finset.sum_nonneg fun i _ => mul_nonneg (hp i).1 (hp i).2
  have hW : 0 ≤ W := Finset.sum_nonneg fun i _ => (hp i).1
  have hsplit : (∑ i ∈ T, p i*Z i) + Y = μ :=
    Finset.sum_sdiff (Finset.subset_univ S)
  have hlow : (1-θ)*μ ≤ Y := by
    have hterm (i : Fin n) (hi : i ∈ T) : p i*Z i ≤ (θ*μ)*p i := by
      have hz : Z i ≤ θ*μ := by
        have hn := (Finset.mem_sdiff.mp hi).2
        simpa [S,not_lt] using hn
      calc
        _ ≤ p i*(θ*μ) := mul_le_mul_of_nonneg_left hz (hp i).1
        _ = _ := mul_comm _ _
    have hT : (∑ i ∈ T, p i) ≤ 1 := by
      rw [← hsum]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => (hp i).1)
    have hh := Finset.sum_le_sum hterm
    rw [← Finset.mul_sum] at hh
    have hθμ : 0 ≤ θ*μ := mul_nonneg hθ hμ
    have hupper := mul_le_mul_of_nonneg_left hT hθμ
    rw [mul_one] at hupper
    nlinarith only [hsplit,hh,hupper]
  have hc := Finset.sum_mul_sq_le_sq_mul_sq S
    (fun i => Real.sqrt (p i)) (fun i => Real.sqrt (p i)*Z i)
  have hprod (i : Fin n) : Real.sqrt (p i)*(Real.sqrt (p i)*Z i) = p i*Z i := by
    rw [← mul_assoc, ← pow_two, Real.sq_sqrt (hp i).1]
  simp only [hprod, mul_pow, Real.sq_sqrt (hp _).1] at hc
  have hA : (∑ i ∈ S, p i*(Z i)^2) ≤ A :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by
      intro i _ _
      exact mul_nonneg (hp i).1 (sq_nonneg _))
  have hY : Y^2 ≤ W*A := hc.trans (mul_le_mul_of_nonneg_left hA hW)
  have hL : ((1-θ)*μ)^2 ≤ Y^2 :=
    pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr hθ₁) hμ) hlow _
  change (1-θ)^2 * μ^2 / A ≤ W
  apply (div_le_iff₀ hmoment).2
  rw [← mul_pow]
  exact hL.trans hY

#print axioms target_theorem

end SharpBounds
