/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (JSON `summit_id`: `summit-brahmagupta-isoperimetric-quadrilateral-area`, single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under summits/summit-brahmagupta-isoperimetric-quadrilateral-area/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/- @donor: real-four-factor-amgm | Four-factor nonnegative real AM-GM by two pairwise square comparisons -/
namespace SharpBounds

private theorem four_factor_amgm (a b c d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) :
    256 * (a*b*c*d) ≤ (a+b+c+d)^4 := by
  let p := (a+b)/2
  let q := (c+d)/2
  let r := (p+q)/2
  have hp : 0 ≤ p := by dsimp [p]; positivity
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hab : a*b ≤ p^2 := by dsimp [p]; nlinarith only [sq_nonneg (a-b)]
  have hcd : c*d ≤ q^2 := by dsimp [q]; nlinarith only [sq_nonneg (c-d)]
  have hpq : p*q ≤ r^2 := by dsimp [r]; nlinarith only [sq_nonneg (p-q)]
  have hprod : a*b*c*d ≤ (r^2)^2 := calc
    _ = (a*b)*(c*d) := by ring
    _ ≤ p^2*q^2 := mul_le_mul hab hcd (mul_nonneg hc hd) (sq_nonneg p)
    _ = (p*q)^2 := (mul_pow p q 2).symm
    _ ≤ _ := pow_le_pow_left₀ (mul_nonneg hp hq) hpq 2
  calc
    _ ≤ 256 * (r^2)^2 := mul_le_mul_of_nonneg_left hprod (by norm_num)
    _ = _ := by dsimp [r,p,q]; ring

example : 256 * ((1:ℝ)*1*1*1) ≤ (1+1+1+1)^4 :=
  four_factor_amgm 1 1 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end SharpBounds
/- @end_donor -/

open scoped Classical

namespace SharpBounds

/-- Classical ∀n Capstone Specification — Brahmagupta's Cyclic Area Envelope & Isoperimetric 4-Gon Theorem (16 K² ≤ ((a + b + c + d) / 2)⁴) (`summit-brahmagupta-isoperimetric-quadrilateral-area`):
    By Bretschneider's formula K² ≤ (s − a)(s − b)(s − c)(s − d) (attained on cyclic quadrilaterals by Brahmagupta 628 AD), pairing (s−a)(s−b) ≤ ((2s−a−b)/2)² and (s−c)(s−d) ≤ ((2s−c−d)/2)² proves K ≤ (P / 4)² — among all quadrilaterals of perimeter P, the SQUARE uniquely maximizes area!
    Export required in `SharpBoundsTarget.lean`:
      `theorem target_theorem : target_conjecture := ...`
    using standard Lean 4 axioms only (`--trust=0`, `0 sorry`, `leanprover/lean4:v4.36.0`). 
    Submit via `POST /api/summits/submit` or PR to `https://github.com/crowdsharp/slices` under `summits/summit-brahmagupta-isoperimetric-quadrilateral-area/`. -/
def target_conjecture : Prop :=
  ∀ a b c d : ℝ,
    let s := (a + b + c + d) / 2
    0 ≤ s - a → 0 ≤ s - b → 0 ≤ s - c → 0 ≤ s - d →
    16 * ((s - a) * (s - b) * (s - c) * (s - d)) ≤ s ^ 4


theorem target_theorem : target_conjecture := by
  intro a b c d s ha hb hc hd
  have h := four_factor_amgm (s-a) (s-b) (s-c) (s-d) ha hb hc hd
  have hsum : s-a+(s-b)+(s-c)+(s-d) = 2*s := by dsimp [s]; ring
  rw [hsum, mul_pow] at h
  norm_num at h
  linarith only [h]

end SharpBounds

#print axioms SharpBounds.target_theorem
