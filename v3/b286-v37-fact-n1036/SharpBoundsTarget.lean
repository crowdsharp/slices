import Mathlib.Basic.Real.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under v3/b286-v37-fact-n1036/ (exclude .lake/) -/


namespace SharpBounds

/-- Legendre 37-adic Valuation v_37(1036!) -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (((padicValNat 37 (Nat.factorial 1036)) : ℝ))

theorem target_bound : target_pred (28) := by
  letI : Fact (Nat.Prime 37) := ⟨by decide⟩
  have hb : Nat.log 37 1036 < 2 :=
    Nat.log_lt_of_lt_pow' (by decide) (by decide)
  have hsum : (∑ i ∈ Finset.Ico (1 : ℕ) 2, 1036 / 37 ^ i) = 28 := by
    decide +kernel
  unfold target_pred
  rw [Nat.padicValNat_def, multiplicity_factorial hb, hsum]
  norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
