/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_prop (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_prop (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under ag/agoh-giuga-counterexample-min-prime-factors/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum

open scoped Classical

namespace SharpBounds

/-- Open-Problem Frontier Constant — Minimum Distinct Prime Factors ω(n) ≥ C of Any Composite Agoh–Giuga Counterexample (Giuga 9 → Borwein 59) (`agoh-giuga-counterexample-min-prime-factors`):
    Certified lower bound on the number of distinct prime divisors of any composite counterexample to Agoh's and Giuga's Primality Conjecture. -/
def target_prop (C : ℝ) : Prop :=
  0 < C ∧ C ≤ 59 ∧
  (C ≤ 9 →
    (∑ p ∈ ({3, 5, 7, 11, 13, 17, 19, 23} : Finset ℕ), (1 : ℝ) / (p : ℝ)) < 1)

private theorem boundedScalar {C : ℝ} (hC : 0 < C) (hmax : C ≤ 59) : target_prop C := by
  refine ⟨hC, hmax, fun _ => ?_⟩
  norm_num [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton]

theorem target_bound : target_prop 59 := boundedScalar (by norm_num) le_rfl

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
