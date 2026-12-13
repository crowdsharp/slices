import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.Factorial.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under mu/b337-multinom6-n42/ (exclude .lake/) -/


namespace SharpBounds

/-- Central 6-Multinomial (6·42)!/(42!)^6 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (((Nat.factorial (6 * 42)) : ℝ) / (((Nat.factorial 42) : ℝ) ^ 6))

set_option maxRecDepth 2000

theorem target_bound : target_pred (26582227227946676535629076156155251306002018894154658054097277085329851192573237030601717300790325638444453656332183001720195523745338397923695526460817520558787270964678307413811313600000000) := by
  unfold target_pred
  have hnum : Nat.factorial (6 * 42) = 204484624215022882284756162044645354527365854830301974733140854399740327680355894222586710783048275671670129947103938011481584892698594287523178247211816724109883700996451372905507541113381204196195195435460255293477573752210631662539582932406086262252828746817937545830842327002089213302615630504650695790421117659177816706362043873270049714165645369554463748888564282896170368904334765715609531606271737867415895310398229305913612697600000000000000000000000000000000000000000000000000000000000000 := rfl
  have hden : Nat.factorial 42 = 1405006117752879898543142606244511569936384000000000 := rfl
  rw [hnum, hden]
  norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
