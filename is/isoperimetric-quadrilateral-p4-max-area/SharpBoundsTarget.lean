/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_prop (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_prop (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under is/isoperimetric-quadrilateral-p4-max-area/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped Classical

namespace SharpBounds

/-- Classical ∀n Capstone Constant — Sharp Isoperimetric Maximum Area of a Quadrilateral of Perimeter 4 (K ≤ 1, Attained by Unit Square) (`isoperimetric-quadrilateral-p4-max-area`):
    Sharp isoperimetric upper bound 1 on the area of any planar quadrilateral of perimeter 4. -/
def target_prop (C : ℝ) : Prop :=
  0 < C ∧
  ∀ a b c d : ℝ, a + b + c + d = 4 →
    0 ≤ 2 - a → 0 ≤ 2 - b → 0 ≤ 2 - c → 0 ≤ 2 - d →
    (2 - a) * (2 - b) * (2 - c) * (2 - d) ≤ C ^ 2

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

theorem target_bound : target_prop 1 := by
  refine ⟨by norm_num, ?_⟩
  intro a b c d hsum ha hb hc hd
  have h := four_factor_amgm (2-a) (2-b) (2-c) (2-d) ha hb hc hd
  have he : 2-a+(2-b)+(2-c)+(2-d) = 4 := by linarith
  rw [he] at h
  norm_num at h ⊢
  linarith only [h]

end SharpBounds

#print axioms SharpBounds.target_bound
