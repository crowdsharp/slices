import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum.Ineq

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.erg_sharkovskii_period3_prop (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : erg_sharkovskii_period3_prop (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under er/erg-sharkovskii-li-yorke-1964-apex-period-3/ (exclude .lake/) -/


/-!
# Sharkovskii (1964) & Li–Yorke (1975) Universal Interval-Chaos Apex Period ('Period 3 Implies All Periods', n = 3)
CrowdSharp constant `erg-sharkovskii-li-yorke-1964-apex-period-3` (Dynamical Systems & Chaos).
-/

namespace SharpBounds

/-- Locked CrowdSharp specification for `erg-sharkovskii-li-yorke-1964-apex-period-3`: Oleksandr Sharkovskii (Ukr. Mat. Zh. 16, 1964) discovered the total Sharkovskii ordering 3 ▷ 5 ▷ 7 ▷ … ▷ 2·3 ▷ … ▷ 2^k ▷ … ▷ 2 ▷ 1 on ℕ governing all continuous 1D maps, and Tien-Yien Li & James Yorke (Amer. Math. Monthly 82, 1975, coining the mathematical term 'Chaos'!) proved that a single period-3 cycle forces every integer period m ≥ 1, an uncountable scrambled set, and h_top(f) ≥ ln((1+√5)/2) > 0! -/
def erg_sharkovskii_period3_prop (C : ℝ) : Prop :=
  C = 3

theorem target_bound : erg_sharkovskii_period3_prop (3) := by
  rfl

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
