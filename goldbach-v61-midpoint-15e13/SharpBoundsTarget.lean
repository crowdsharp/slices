import Mathlib
import Goldbach.V61MidpointRung10Extended

namespace SharpBounds

def GoldbachV61Midpoint15e13Bound (C actual : ℝ) : Prop :=
  C ≤ actual

end SharpBounds

namespace SharpBounds

open Goldbach.MidpointSift

/-- An upper endpoint with a midpoint witness for every even input from 16 through it. -/
structure MidpointCoverage where
  upper : ℕ
  witness : ∀ n : ℕ, Even n → 16 ≤ n → n ≤ upper → MidpointWitness n

def midpointCoverage : MidpointCoverage where
  upper := 15000000000000
  witness := fun _ he hn hu => midpoint_92_16_to_15000000000000 he hn hu

theorem target_bound :
    GoldbachV61Midpoint15e13Bound 15 ((midpointCoverage.upper : ℝ) / 10 ^ 12) := by
  norm_num [GoldbachV61Midpoint15e13Bound, midpointCoverage]

end SharpBounds

#print axioms SharpBounds.target_bound
