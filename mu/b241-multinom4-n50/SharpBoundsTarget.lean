import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.NatFactorial

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under mu/b241-multinom4-n50/ (exclude .lake/) -/


namespace SharpBounds

/-- Central 4-Multinomial (4·50)! / (50!)⁴ -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (((Nat.factorial (4 * 50)) : ℝ) / (((Nat.factorial 50) : ℝ) ^ 4))

theorem target_bound : target_pred (921699071841671813653946346400276995473311694044110837079029883547709851703401119102724557065804713566129306845227520) := by
  norm_num [target_pred]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
