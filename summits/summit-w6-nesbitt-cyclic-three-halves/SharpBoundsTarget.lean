/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.Summits.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... inside `namespace SharpBounds.Summits` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (JSON `summit_id`: `summit-w6-nesbitt-cyclic-three-halves`, single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under summits/summit-w6-nesbitt-cyclic-three-halves/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fin.Tuple.Reflection
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open scoped Classical

namespace SharpBounds.Summits

/-- Classical ∀n Capstone Summit — Nesbitt's Inequality (a/(b+c) + b/(c+a) + c/(a+b) ≥ 3/2 for All Positive Reals a, b, c) (`summit-w6-nesbitt-cyclic-three-halves`):
    Classic 1903 cyclic rational inequality proved in one line by Cauchy–Schwarz (Engel's form) or AM-HM: for all a, b, c > 0, a/(b+c) + b/(c+a) + c/(a+b) ≥ 3/2, with equality iff a = b = c. 
    Submit via `POST /api/summits/submit` or PR to `https://github.com/crowdsharp/slices` under `summits/summit-w6-nesbitt-cyclic-three-halves/`. -/
def target_conjecture : Prop :=
  ∀ (a b c : ℝ), 0 < a → 0 < b → 0 < c →
    (3 : ℝ) / 2 ≤ a / (b + c) + b / (c + a) + c / (a + b)

private theorem nesbitt3 (a b c : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) :
    3/2 ≤ a/(b+c)+b/(c+a)+c/(a+b) := by
  let A := a*(b+c)
  let B := b*(c+a)
  let C := c*(a+b)
  let u : Fin 3 → ℝ := ![a,b,c]
  let v : Fin 3 → ℝ := ![A,B,C]
  have hA : 0 < A := mul_pos ha (add_pos hb hc)
  have hB : 0 < B := mul_pos hb (add_pos hc ha)
  have hC : 0 < C := mul_pos hc (add_pos ha hb)
  have hv (i : Fin 3) : 0 < v i := by fin_cases i <;> simp [v,hA,hB,hC]
  have h : (a+b+c)^2/(A+B+C) ≤ a^2/A+b^2/B+c^2/C := by
    simpa [Fin.sum_univ_three, u, v, add_assoc] using Finset.sq_sum_div_le_sum_sq_div
      Finset.univ u (g := v) (fun i _ => hv i)
  have cancel (x y : ℝ) (hx : x ≠ 0) (hy : y ≠ 0) : x^2/(x*y)=x/y := by
    field_simp [hx,hy]
  have h2 : 3/2 ≤ (a+b+c)^2/(A+B+C) := by
    apply (le_div_iff₀ (by positivity)).2
    dsimp [A,B,C]
    nlinarith only [sq_nonneg (a-b), sq_nonneg (b-c), sq_nonneg (c-a)]
  dsimp only [A,B,C] at h
  rw [cancel a (b+c) ha.ne' (add_pos hb hc).ne', cancel b (c+a) hb.ne' (add_pos hc ha).ne',
    cancel c (a+b) hc.ne' (add_pos ha hb).ne'] at h
  exact h2.trans h

theorem target_theorem : target_conjecture  := by
  exact nesbitt3

end SharpBounds.Summits

#print axioms SharpBounds.Summits.target_theorem
