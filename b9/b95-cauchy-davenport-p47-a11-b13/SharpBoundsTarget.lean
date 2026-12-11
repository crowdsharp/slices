module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Additive.CauchyDavenport
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.Ring

@[expose] public section

open scoped Pointwise

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ca/b95-cauchy-davenport-p47-a11-b13/ (exclude .lake/) -/


namespace SharpBounds

/-- Cauchy–Davenport Sumset Bound in Z/47Z (|A|=11, |B|=13) ≥ C (Exact 23) (Exact Cauchy–Davenport sumset lower bound in ZMod 47). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  ∀ (A B : Finset (ZMod 47)), A.card = 11 → B.card = 13 →
    C ≤ (((A + B).card : ℕ) : ℝ)

theorem target_bound : target_pred (23) := by
  unfold target_pred
  intro A B hA hB
  have ha : A.Nonempty := Finset.card_pos.mp (by rw [hA]; norm_num)
  have hb : B.Nonempty := Finset.card_pos.mp (by rw [hB]; norm_num)
  have h := ZMod.cauchy_davenport (p := 47) (by norm_num) ha hb
  rw [hA,hB] at h
  norm_num at h
  have hh : (23 : ℝ) ≤ ((A+B).card : ℝ) := by exact_mod_cast h
  exact le_trans (by norm_num) hh

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
