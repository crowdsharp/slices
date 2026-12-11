/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (JSON `summit_id`: `summit-w12-skewed-chi2-triangular-discrimination-u7`, single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under summits/summit-w12-skewed-chi2-triangular-discrimination-u7/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/- @donor: chi-square-triangular-weighted-bound | Sum bound for positive likelihood masses with independent scales.
-/
private theorem skewed_chi_floor {n : ℕ} (p q : Fin n → ℝ) (a b : ℝ)
    (h : ∀ i, 0 < p i ∧ 0 < q i) :
    (a+b)^2 * (∑ i, (p i-q i)^2 / (p i+q i)) ≤
      a^2 * (∑ i, (p i-q i)^2 / q i) + b^2 * (∑ i, (p i-q i)^2 / p i) := by
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => sub_nonneg.mp ?_
  have hp := (h i).1
  have hq := (h i).2
  have hpq := add_pos hp hq
  have hid :
      a^2*((p i-q i)^2/q i) + b^2*((p i-q i)^2/p i) -
        (a+b)^2*((p i-q i)^2/(p i+q i)) =
      ((a*p i-b*q i)^2 * (p i-q i)^2) / (p i*q i*(p i+q i)) := by
    field_simp [hp.ne', hq.ne', hpq.ne']
    ring
  rw [hid]
  positivity

example {n : ℕ} (p q : Fin n → ℝ) (h : ∀ i, 0 < p i ∧ 0 < q i) :
    9*(∑ i, (p i-q i)^2/(p i+q i)) ≤
      4*(∑ i, (p i-q i)^2/q i) + ∑ i, (p i-q i)^2/p i := by
  have hh := skewed_chi_floor p q 2 1 h
  norm_num at hh ⊢
  exact hh
/- @end_donor -/


open scoped Classical

namespace SharpBounds

/-- Classical ∀n Capstone Summit (`summit-w12-skewed-chi2-triangular-discrimination-u7`, `S-2236`):
    Skewed Pearson–Neyman χ² vs. Triangular-Discrimination All-n f-Divergence Theorem (Weight u = 7).
    Proves the sharp f-divergence dominance 64·Δ(P, Q) ≤ 49·χ²(P‖Q) + χ²(Q‖P) across all finite probability spaces.
    Submit via `POST /api/summits/submit` or PR to `https://github.com/crowdsharp/slices` under `summits/summit-w12-skewed-chi2-triangular-discrimination-u7/`. -/
def target_conjecture : Prop :=
  ∀ (n : ℕ) (p q : Fin n → ℝ),
    (∀ i : Fin n, 0 < p i ∧ 0 < q i) →
    (∑ i : Fin n, p i) = 1 → (∑ i : Fin n, q i) = 1 →
    (64 : ℝ) * (∑ i : Fin n, (p i - q i) ^ 2 / (p i + q i)) ≤
      (49 : ℝ) * (∑ i : Fin n, (p i - q i) ^ 2 / q i) + (∑ i : Fin n, (p i - q i) ^ 2 / p i)

theorem target_theorem : target_conjecture := by
  intro n p q h _ _
  have hh := skewed_chi_floor p q 7 1 h
  norm_num at hh ⊢
  exact hh

end SharpBounds

#print axioms SharpBounds.target_theorem
