import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.NormNum.Inv
import Mathlib.Tactic.NormNum.Pow
import Mathlib.Tactic.Ring.RingNF
import Mathlib.Tactic.Positivity

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under is/b52-isoperim-quad-exact/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Quadrilateral Isoperimetric Inequality (Bretschneider):
    for all positive sides `a, b, c, d`, `(s-a)(s-b)(s-c)(s-d) ≤ C² · (a+b+c+d)⁴` (sharp `C = 1/16`). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ a b c d : ℝ,
    0 < a → 0 < b → 0 < c → 0 < d →
    let s := (a + b + c + d) / 2
    s > a → s > b → s > c → s > d →
    (s - a) * (s - b) * (s - c) * (s - d) ≤ C ^ 2 * (a + b + c + d) ^ 4

theorem target_bound : target_pred (1/16) := by
  refine ⟨by norm_num,?_⟩
  intro a b c d ha hb hc hd
  intro s h1 h2 h3 h4
  let x := s-a
  let y := s-b
  let z := s-c
  let w := s-d
  have hx : 0 ≤ x := sub_nonneg.mpr h1.le
  have hy : 0 ≤ y := sub_nonneg.mpr h2.le
  have hz : 0 ≤ z := sub_nonneg.mpr h3.le
  have hw : 0 ≤ w := sub_nonneg.mpr h4.le
  have hsum : x+y+(z+w) = a+b+c+d := by dsimp [x,y,z,w,s]; ring
  have hp : x*y ≤ ((x+y)/2)^2 := by nlinarith only [sq_nonneg (x-y)]
  have hq : z*w ≤ ((z+w)/2)^2 := by nlinarith only [sq_nonneg (z-w)]
  have hhalf : ((x+y)/2)*((z+w)/2) ≤ ((x+y+(z+w))/4)^2 := by
    nlinarith only [sq_nonneg ((x+y)-(z+w))]
  change x*y*z*w ≤ (1/16:ℝ)^2*(a+b+c+d)^4
  calc
    _ = (x*y)*(z*w) := by ring
    _ ≤ ((x+y)/2)^2 * ((z+w)/2)^2 :=
      mul_le_mul hp hq (mul_nonneg hz hw) (sq_nonneg _)
    _ = (((x+y)/2)*((z+w)/2))^2 := (mul_pow _ _ _).symm
    _ ≤ (((x+y+(z+w))/4)^2)^2 := pow_le_pow_left₀ (by positivity) hhalf _
    _ = _ := by rw [hsum]; ring

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
