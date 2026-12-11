module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Simproc.Factors

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/le/b101-least-prim-root-61/ (exclude .lake/) -/


namespace SharpBounds

/-- Least Primitive Root g(61) ≤ C (Exact 2) (Smallest multiplicative generator of (Z/61Z)×). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  ∃ g : ℕ, 1 ≤ g ∧ (g : ℝ) ≤ C ∧
    orderOf (g : ZMod 61) = 60

theorem target_bound : target_pred (3) := by
  unfold target_pred
  refine ⟨2, by norm_num, by norm_num, ?_⟩
  change orderOf (2 : ZMod 61) = 60
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) ?_
  intro q hq div
  have hmem := (Nat.mem_primeFactorsList_iff_dvd (n := 60) (by norm_num) hq).2 div
  simp only [Nat.primeFactorsList_ofNat, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl <;> decide

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
