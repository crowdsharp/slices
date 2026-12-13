import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.Factorial.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under mu/b336-multinom5-n44/ (exclude .lake/) -/


namespace SharpBounds

/-- Central 5-Multinomial (5·44)!/(44!)^5 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (((Nat.factorial (5 * 44)) : ℝ) / (((Nat.factorial 44) : ℝ) ^ 5))

set_option maxRecDepth 2000

theorem target_bound : target_pred (172057181923900401280565138900535163344946410431197011811624548402738243775609677180121568541108120876167629425221852526491972010200538132315600000000) := by
  unfold target_pred
  have hnum : Nat.factorial (5 * 44) = 22838603359146414573972658651153337270429730715462287017736347161260276926030248458777765497919211029457065581960747795750095505232241970499561769723020565876672261660609763234049775547325430135571331468257475537994508495233770658945310210552725163342784668756149049213658078338458534285571551800849578848226429898670032945513859929938621783523490272646966918544936140800000000000000000000000000000000000000000000000000000 := rfl
  have hden : Nat.factorial 44 = 2658271574788448768043625811014615890319638528000000000 := rfl
  rw [hnum, hden]
  norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
