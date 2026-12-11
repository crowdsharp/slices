/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (JSON `summit_id`: `summit-nesbitt-shapiro-three-four-cyclic-sum`, single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under summits/summit-nesbitt-shapiro-three-four-cyclic-sum/ (exclude .lake/) -/

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped Classical

namespace SharpBounds

/-- Classical ∀n Capstone Specification — Nesbitt's (n = 3) & Shapiro's (n = 4) Sharp Cyclic Rational Inequalities (≥ 3/2 and ≥ 2) (`summit-nesbitt-shapiro-three-four-cyclic-sum`):
    For all positive reals, Nesbitt (1903) proved a/(b+c) + b/(c+a) + c/(a+b) ≥ 3/2 and Shapiro (1954) proved x₁/(x₂+x₃) + x₂/(x₃+x₄) + x₃/(x₄+x₁) + x₄/(x₁+x₂) ≥ 2 (while Lighthill/Zulauf later showed Shapiro's n/2 breaks at even n ≥ 14 and odd n ≥ 25)!
    Export required in `SharpBoundsTarget.lean`:
      `theorem target_theorem : target_conjecture := ...`
    using standard Lean 4 axioms only (`--trust=0`, `0 sorry`, `leanprover/lean4:v4.36.0`). 
    Submit via `POST /api/summits/submit` or PR to `https://github.com/crowdsharp/slices` under `summits/summit-nesbitt-shapiro-three-four-cyclic-sum/`. -/
def target_conjecture : Prop :=
  (∀ a b c : ℝ, 0 < a → 0 < b → 0 < c →
    (3 : ℝ) / 2 ≤ a / (b + c) + b / (c + a) + c / (a + b)) ∧
  (∀ x1 x2 x3 x4 : ℝ, 0 < x1 → 0 < x2 → 0 < x3 → 0 < x4 →
    (2 : ℝ) ≤ x1 / (x2 + x3) + x2 / (x3 + x4) + x3 / (x4 + x1) + x4 / (x1 + x2))

private theorem titu4 (a b c d p q r s : ℝ) (hp : 0<p) (hq : 0<q)
    (hr : 0<r) (hs : 0<s) :
    (a+b+c+d)^2/(p+q+r+s) ≤ a^2/p + b^2/q + c^2/r + d^2/s := by
  let u : Fin 4 → ℝ := ![a,b,c,d]
  let v : Fin 4 → ℝ := ![p,q,r,s]
  have hv (i : Fin 4) : 0 < v i := by fin_cases i <;> simp [v,hp,hq,hr,hs]
  simpa [Fin.sum_univ_four, u, v, add_assoc] using Finset.sq_sum_div_le_sum_sq_div
    Finset.univ u (g := v) (fun i _ => hv i)

private theorem shapiro4 (a b c d : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d) :
    2 ≤ a/(b+c)+b/(c+d)+c/(d+a)+d/(a+b) := by
  let A := a*(b+c)
  let B := b*(c+d)
  let C := c*(d+a)
  let D := d*(a+b)
  have hA : 0 < A := mul_pos ha (add_pos hb hc)
  have hB : 0 < B := mul_pos hb (add_pos hc hd)
  have hC : 0 < C := mul_pos hc (add_pos hd ha)
  have hD : 0 < D := mul_pos hd (add_pos ha hb)
  have h := titu4 a b c d A B C D hA hB hC hD
  have cancel (x y : ℝ) (hx : x ≠ 0) (hy : y ≠ 0) : x^2/(x*y)=x/y := by
    field_simp [hx,hy]
  have h2 : 2 ≤ (a+b+c+d)^2/(A+B+C+D) := by
    apply (le_div_iff₀ (by positivity)).2
    dsimp [A,B,C,D]
    nlinarith only [sq_nonneg (a-c), sq_nonneg (b-d)]
  dsimp only [A,B,C,D] at h
  rw [cancel a (b+c) ha.ne' (add_pos hb hc).ne', cancel b (c+d) hb.ne' (add_pos hc hd).ne',
    cancel c (d+a) hc.ne' (add_pos hd ha).ne', cancel d (a+b) hd.ne' (add_pos ha hb).ne'] at h
  exact h2.trans h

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

theorem target_theorem : target_conjecture := by
  exact ⟨nesbitt3, shapiro4⟩

end SharpBounds

#print axioms SharpBounds.target_theorem
