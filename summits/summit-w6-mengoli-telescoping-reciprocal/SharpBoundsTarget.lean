/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.Summits.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... inside `namespace SharpBounds.Summits` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (JSON `summit_id`: `summit-w6-mengoli-telescoping-reciprocal`, single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under summits/summit-w6-mengoli-telescoping-reciprocal/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

open scoped Classical

namespace SharpBounds.Summits

/-- Classical ∀n Capstone Summit — Mengoli's Telescoping Reciprocal Series (∑_{k=1}^n 1/(k(k+1)) = n / (n + 1) < 1) (`summit-w6-mengoli-telescoping-reciprocal`):
    Pietro Mengoli's 1650 partial-fraction telescoping identity ∑_{k=1}^n 1/(k(k+1)) = 1 − 1/(n+1), certifying the exact Basel upper comparison ∑_{k=1}^n 1/k² ≤ 2 − 1/n < 2. 
    Submit via `POST /api/summits/submit` or PR to `https://github.com/crowdsharp/slices` under `summits/summit-w6-mengoli-telescoping-reciprocal/`. -/
def target_conjecture : Prop :=
  ∀ n : ℕ, (∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / ((k : ℝ) * ((k : ℝ) + 1))) = (n : ℝ) / ((n : ℝ) + 1)

private theorem mengoli_term (k : ℕ) (hk : 1 ≤ k) :
    (1 : ℝ) / ((k : ℝ) * ((k : ℝ) + 1)) = 1 / (k : ℝ) - 1 / ((k : ℝ) + 1) := by
  have hp : 0 < (k:ℝ) := by exact_mod_cast hk
  field_simp
  ring

private theorem mengoli_sum (n : ℕ) :
    (∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / ((k : ℝ) * ((k : ℝ) + 1))) = (n : ℝ) / ((n : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, mengoli_term (n+1) (by omega)]
    push_cast
    field_simp
    <;> ring

theorem target_theorem : target_conjecture  := by
  exact mengoli_sum

end SharpBounds.Summits

#print axioms SharpBounds.Summits.target_theorem
