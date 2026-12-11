/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/v3/b285-v31-fact-n310/ (exclude .lake/) -/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.NumberTheory.Padics.PadicVal.Basic

namespace SharpBounds

/-- Legendre 31-adic Valuation v_31(310!) -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (((padicValNat 31 (Nat.factorial 310)) : ℝ))

private instance prime31 : Fact (Nat.Prime 31) := ⟨by decide⟩

private theorem valuation_formula {n : ℕ} (h0 : n ≠ 0) (hn : n < 31 ^ 3) :
    padicValNat 31 n.factorial = n / 31 + n / 961 := by
  have hlog : Nat.log 31 n < 3 :=
    (Nat.log_lt_iff_lt_pow (by decide) h0).2 hn
  have h := multiplicity_factorial (p := 31) hlog
  have hs : Finset.Ico (1 : ℕ) 3 = {1, 2} := by
    ext i
    simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]
    omega
  rw [hs, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)] at h
  norm_num at h
  simpa only [padicValNat, Nat.fst_maxPowDvdDiv] using h
theorem target_bound : target_pred 10 := by
  unfold target_pred
  rw [valuation_formula (by decide) (by decide)]
  norm_num

#print axioms target_bound

end SharpBounds
