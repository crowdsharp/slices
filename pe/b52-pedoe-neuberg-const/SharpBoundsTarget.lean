import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.NormNum.Inv
import Mathlib.Tactic.NormNum.Pow
import Mathlib.Tactic.Ring.RingNF

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under pe/b52-pedoe-neuberg-const/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Euler's Triangle Inequality `R ≥ C · r` (exact `C = 2`):
    expressed purely in side lengths via `R = abc/(4Δ)` and `r = Δ/s`. -/
def target_pred (C : ℝ) : Prop :=
  ∀ a b c : ℝ,
    0 < a → 0 < b → 0 < c → a + b > c → b + c > a → c + a > b →
    let s := (a + b + c) / 2
    4 * C * (s - a) * (s - b) * (s - c) ≤ a * b * c

theorem target_bound : target_pred (2) := by
  intro a b c ha hb hc hab hbc hca
  let s := (a+b+c)/2
  let x := s-a
  let y := s-b
  let z := s-c
  have hx : 0 ≤ x := by dsimp [x,s]; linarith only [hbc]
  have hy : 0 ≤ y := by dsimp [y,s]; linarith only [hca]
  have hz : 0 ≤ z := by dsimp [z,s]; linarith only [hab]
  have he : (x+y)*(y+z)*(z+x) = a*b*c := by dsimp [x,y,z,s]; ring
  change 4*2*x*y*z ≤ a*b*c
  rw [← he]
  nlinarith only [mul_nonneg hx (sq_nonneg (y-z)),mul_nonneg hy (sq_nonneg (z-x)),
    mul_nonneg hz (sq_nonneg (x-y))]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
