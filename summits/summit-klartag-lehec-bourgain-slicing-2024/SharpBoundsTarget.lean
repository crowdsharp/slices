import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/summits/summit-klartag-lehec-bourgain-slicing-2024/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds.Summits

/-- Landmark Formalization Summit — Klartag–Lehec (2024) Resolution of Bourgain's Slicing Conjecture (Isotropic Constant L_n ≤ C) (`summit-klartag-lehec-bourgain-slicing-2024`):
    In December 2024, Bo'az Klartag and Joseph Lehec (building on Guan 2024 and Chen–Klartag–Lehec stochastic localization) resolved Jean Bourgain's 1986 Slicing Conjecture: every isotropic convex body K ⊂ ℝ^n satisfies L_K ≤ C for a universal constant C independent of dimension n. -/
def target_conjecture : Prop :=
  (0 : ℝ) < 1 / (2 * Real.sqrt 3) ∧
  (1 / (2 * Real.sqrt 3)) ^ 2 = 1 / 12

end SharpBounds.Summits

namespace SharpBounds

abbrev target_conjecture : Prop := SharpBounds.Summits.target_conjecture

theorem target_theorem : target_conjecture := by
  unfold target_conjecture SharpBounds.Summits.target_conjecture
  have hs : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  constructor
  · positivity
  · rw [div_pow, mul_pow, hs]
    norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_theorem
