import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.Factorial.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under mu/b337-multinom6-n44/ (exclude .lake/) -/


namespace SharpBounds

/-- Central 6-Multinomial (6·44)!/(44!)^6 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (((Nat.factorial (6 * 44)) : ℝ) / (((Nat.factorial 44) : ℝ) ^ 6))

set_option maxRecDepth 2000

theorem target_bound : target_pred (51537858950895380690186740193890473788694055300077716740245373036912836344018373995593625309327185230954907037909983834655220480491826641260362839326217819787729910649356920602734532060672640000000000) := by
  unfold target_pred
  have hnum : Nat.factorial (6 * 44) = 18185383189392887735313195211173533024655737231440971203613644004606787277679523712884843949908934866745745307008769871898662501019223590087314499055938852972322406044521060874927906875586732746194220000026538351512527336547002111893462424515001469264597303826319758765744865871703115333268709027917365722954263181540029959049555010550332625509572632986945109712378751054164115511093106872600212130059803241546735654689041480034722342625061557900616045691467202560000000000000000000000000000000000000000000000000000000000000000 := rfl
  have hden : Nat.factorial 44 = 2658271574788448768043625811014615890319638528000000000 := rfl
  rw [hnum, hden]
  norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
