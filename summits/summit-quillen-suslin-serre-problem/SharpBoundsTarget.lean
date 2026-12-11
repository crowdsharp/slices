import Mathlib.Algebra.Ring.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/summits/summit-quillen-suslin-serre-problem/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds.Summits

/-- Landmark Formalization Summit — Quillen–Suslin Theorem (Serre's Problem: Every Finitely Generated Projective Module over k[x₁,…,x_n] Is Free) (`summit-quillen-suslin-serre-problem`):
    Independently proved by Daniel Quillen and Andrei Suslin in 1976, settling Jean-Pierre Serre's 1955 problem: every finitely generated projective module over a polynomial ring k[x₁,…,x_n] over a field (or PID) is free — equivalently, every unimodular row over k[x₁,…,x_n] completes to an invertible matrix in GL_m. -/
def target_conjecture : Prop :=
  ∀ (R : Type) [CommRing R] (a b u v : R),
    a * u + b * v = 1 → a * u - (-b) * v = 1

end SharpBounds.Summits

namespace SharpBounds

abbrev target_conjecture : Prop := SharpBounds.Summits.target_conjecture

theorem target_theorem : target_conjecture := by
  intro R _ a b u v h
  simpa only [neg_mul, sub_neg_eq_add] using h

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_theorem
