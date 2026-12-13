import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.Factorial.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under mu/b336-multinom5-n43/ (exclude .lake/) -/


namespace SharpBounds

/-- Central 5-Multinomial (5·43)!/(43!)^5 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (((Nat.factorial (5 * 43)) : ℝ) / (((Nat.factorial 43) : ℝ) ^ 5))

set_option maxRecDepth 2000

theorem target_bound : target_pred (57636740657865423594386916177102785446019619381424527030982233565595782276397782556273477022350976465457978465386987694469515403302561332480000000) := by
  unfold target_pred
  have hnum : Nat.factorial (5 * 43) = 46390896773824573120118197131626654133535460698098654227814792228582687993471515675675303519130505957081396442809128779129984947682780134232434682183959939102665927776439857317019738245619747364381030569622906549543129198965152594576297260803180404842596116964782060639065966089166712338842834343045860606296811709288710361986642298681053856193817242616463360000000000000000000000000000000000000000000000000000 := rfl
  have hden : Nat.factorial 43 = 60415263063373835637355132068513997507264512000000000 := rfl
  rw [hnum, hden]
  norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
