/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.MssR2WeaverBarrierFactorBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : MssR2WeaverBarrierFactorBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under ms/mss-r2-weaver-barrier-factor/ (exclude .lake/) -/

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — MSS Kadison–Singer r = 2 Two-Partition Weaver Spectral Multiplier ((1 + √2)² / 2 = 3/2 + √2) (`mss-r2-weaver-barrier-factor`):
    Optimal MSS r = 2 barrier-shift balance constant inf_{t > 0} (1 + t)(1 + 2/t)/2 = 3/2 + sqrt(2). -/
def MssR2WeaverBarrierFactorBound (C : ℝ) : Prop :=
  ∃ t : ℝ, 0 < t ∧ ((1 + t) * (1 + 2 / t)) / 2 ≤ C

theorem target_bound : MssR2WeaverBarrierFactorBound (2914213562373095049/1000000000000000000) := by
  let s := Real.sqrt 2
  have hs0 : 0 < s := Real.sqrt_pos.2 (by norm_num)
  have hs2 : s^2 = 2 := Real.sq_sqrt (by norm_num)
  have hs : s ≤ 1414213562373095049 / 1000000000000000000 :=
    Real.sqrt_le_iff.mpr (by constructor <;> norm_num)
  have he : ((1+s)*(1+2/s))/2 = 3/2+s := by
    have hd : 2/s = s := (div_eq_iff hs0.ne').2 (by nlinarith only [hs2])
    rw [hd]
    nlinarith only [hs2]
  refine ⟨s, hs0, ?_⟩
  rw [he]
  linarith

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
