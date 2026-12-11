/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/v2/b284-v29-fact-n522/ (exclude .lake/) -/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.NumberTheory.Padics.PadicVal.Basic

namespace SharpBounds

/-- Legendre 29-adic Valuation v_29(522!) -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (((padicValNat 29 (Nat.factorial 522)) : ℝ))

private instance prime29 : Fact (Nat.Prime 29) := ⟨by decide⟩

private theorem valuation_formula {n : ℕ} (h0 : n ≠ 0) (hn : n < 29 ^ 3) :
    padicValNat 29 n.factorial = n / 29 + n / 841 := by
  have hlog : Nat.log 29 n < 3 :=
    (Nat.log_lt_iff_lt_pow (by decide) h0).2 hn
  have h := multiplicity_factorial (p := 29) hlog
  have hs : Finset.Ico (1 : ℕ) 3 = {1, 2} := by
    ext i
    simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]
    omega
  rw [hs, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)] at h
  norm_num at h
  simpa only [padicValNat, Nat.fst_maxPowDvdDiv] using h
theorem target_bound : target_pred 18 := by
  unfold target_pred
  rw [valuation_formula (by decide) (by decide)]
  norm_num

#print axioms target_bound

end SharpBounds
