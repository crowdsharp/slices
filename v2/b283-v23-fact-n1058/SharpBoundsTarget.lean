import Mathlib.Basic.Real.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under v2/b283-v23-fact-n1058/ (exclude .lake/) -/


namespace SharpBounds

/-- Legendre 23-adic Valuation v_23(1058!) -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (((padicValNat 23 (Nat.factorial 1058)) : ℝ))

theorem target_bound : target_pred (48) := by
  let : Fact (Nat.Prime 23) := ⟨by decide⟩
  have hlog : Nat.log 23 1058 < 3 :=
    (Nat.log_lt_iff_lt_pow (by norm_num) (by norm_num)).2 (by norm_num)
  unfold target_pred
  rw [Nat.padicValNat_def, multiplicity_factorial (b := 3) hlog]
  have hval : (∑ j ∈ Finset.Ico (1 : ℕ) 3, 1058 / 23^j) = 48 := by rfl
  rw [hval]
  norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
