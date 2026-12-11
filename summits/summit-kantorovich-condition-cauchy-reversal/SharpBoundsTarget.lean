/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (JSON `summit_id`: `summit-kantorovich-condition-cauchy-reversal`, single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under summits/summit-kantorovich-condition-cauchy-reversal/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped Classical

namespace SharpBounds

/-- Grand Problem Specification — Kantorovich Positive-Definite Condition-Number Reversed Cauchy–Schwarz Inequality (`summit-kantorovich-condition-cauchy-reversal`):
    For positive eigenvalues 0 < m ≤ λ_i ≤ M (condition number κ = M/m) and probability weights w ∈ Δ_n (∑ w_i = 1, w_i ≥ 0), (∑ w_i λ_i)(∑ w_i / λ_i) ≤ (M + m)² / (4 m M) = (κ + 1)² / (4κ) — governing Steepest-Descent linear convergence rate ((κ−1)/(κ+1))²!
    Export required in `SharpBoundsTarget.lean`:
      `theorem target_theorem : target_conjecture := ...`
    using standard Lean 4 axioms only (`--trust=0`, `0 sorry`, `leanprover/lean4:v4.36.0`). 
    Submit via `POST /api/summits/submit` or PR to `https://github.com/crowdsharp/slices` under `summits/summit-kantorovich-condition-cauchy-reversal/`. -/
def target_conjecture : Prop :=
  ∀ (n : ℕ) (lam w : Fin n → ℝ) (m M : ℝ),
    1 ≤ n → 0 < m → m ≤ M →
    (∀ i : Fin n, m ≤ lam i ∧ lam i ≤ M) →
    (∀ i : Fin n, 0 ≤ w i) → (∑ i : Fin n, w i = 1) →
    (∑ i : Fin n, w i * lam i) * (∑ i : Fin n, w i / lam i) ≤ ((M + m) ^ 2) / (4 * m * M)

theorem target_theorem : target_conjecture := by
  intro n lam w m M hn hm hM hlam hw hsum
  let A := ∑ i, w i*lam i
  let B := ∑ i, w i/lam i
  have hM' : 0 < M := hm.trans_le hM
  have hl (i : Fin n) : 0 < lam i := hm.trans_le (hlam i).1
  have hA : 0 ≤ A := Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (hl i).le
  have hB : 0 ≤ B := Finset.sum_nonneg fun i _ => div_nonneg (hw i) (hl i).le
  have hpoint (i : Fin n) : lam i + m*M/lam i ≤ M+m := by
    rw [← le_sub_iff_add_le', div_le_iff₀ (hl i)]
    nlinarith only [mul_nonneg (sub_nonneg.mpr (hlam i).1) (sub_nonneg.mpr (hlam i).2)]
  have h : A+m*M*B ≤ M+m := by
    have hh := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n)))
      (fun i _ => mul_le_mul_of_nonneg_left (hpoint i) (hw i))
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hsum, one_mul] at hh
    have hz (i : Fin n) : w i*(m*M/lam i) = m*M*(w i/lam i) := by ring
    simp_rw [hz, ← Finset.mul_sum] at hh
    exact hh
  have hp : (A+m*M*B)^2 ≤ (M+m)^2 :=
    pow_le_pow_left₀ (by positivity) h _
  change A*B ≤ (M+m)^2/(4*m*M)
  apply (le_div_iff₀ (by positivity : 0 < 4*m*M)).2
  nlinarith only [hp, sq_nonneg (A-m*M*B)]

#print axioms target_theorem

end SharpBounds
