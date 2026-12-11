module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/sc/b48-schur-s2-exact-upper/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Schur number `S(2) ≤ C`:
    every `2`-coloring of `{1, ..., N + 1}` (`N ≤ C`) contains a monochromatic solution to `x + y = z`. -/
def target_pred (C : ℝ) : Prop :=
  ∃ N : ℕ, (N : ℝ) ≤ C ∧
    ∀ c : Fin (N + 1) → Fin 2,
      ∃ a b d : Fin (N + 1), (a.1 + 1) + (b.1 + 1) = (d.1 + 1) ∧
        c a = c b ∧ c b = c d

theorem target_bound : target_pred (4) := by
  unfold target_pred
  refine ⟨4, by norm_num, ?_⟩
  decide

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
