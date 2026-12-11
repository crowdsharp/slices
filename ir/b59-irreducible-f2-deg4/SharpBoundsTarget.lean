module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ir/b59-irreducible-f2-deg4/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Irreducible Polynomials of Degree 4 over `𝔽_2`:
    existence of `≥ C` distinct monic degree-4 polynomials over `ZMod 2` with no roots and no degree-2 factors (exact `3`). -/
def target_pred (C : ℝ) : Prop :=
  ∃ S : Finset (ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2),
    C ≤ (S.card : ℝ) ∧
    ∀ p ∈ S,
      (∀ x : ZMod 2, x ^ 4 + p.1 * x ^ 3 + p.2.1 * x ^ 2 + p.2.2.1 * x + p.2.2.2 ≠ 0) ∧
      ¬ (p.1 = 0 ∧ p.2.1 = 1 ∧ p.2.2.1 = 0 ∧ p.2.2.2 = 1)

theorem target_bound : target_pred (3) := by
  unfold target_pred
  let s : Finset (ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2) := {(1, 0, 0, 1), (0, 0, 1, 1), (1, 1, 1, 1)}
  have hc : s.card = 3 := by decide
  exact ⟨s, by norm_num [hc], by decide⟩

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
