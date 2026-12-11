/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/v4/b287-v41-fact-n697/ (exclude .lake/) -/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.NumberTheory.Padics.PadicVal.Basic

namespace SharpBounds

/-- Legendre 41-adic Valuation v_41(697!) -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (((padicValNat 41 (Nat.factorial 697)) : ℝ))

private instance primeForValuation : Fact (Nat.Prime 41) := ⟨by decide⟩

private theorem valuation_formula {n : ℕ} (h0 : n ≠ 0) (hn : n < 41 ^ 3) :
    padicValNat 41 n.factorial = n / 41 + n / 1681 := by
  have hlog : Nat.log 41 n < 3 :=
    (Nat.log_lt_iff_lt_pow (by decide) h0).2 hn
  have h := multiplicity_factorial (p := 41) hlog
  have hs : Finset.Ico (1 : ℕ) 3 = {1, 2} := by
    ext i
    simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]
    omega
  rw [hs, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)] at h
  norm_num at h
  simpa only [padicValNat, Nat.fst_maxPowDvdDiv] using h
theorem target_bound : target_pred 17 := by
  unfold target_pred
  rw [valuation_formula (by decide) (by decide)]
  norm_num

#print axioms target_bound

end SharpBounds
