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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ha/b54-hales-jewett-hj-3-2/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Hales–Jewett `HJ(3, 2) ≥ C` (exact `4`):
    existence of a 2-coloring of `[3]^2` with no monochromatic combinatorial line (`C ≤ 3`). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  ∃ N : ℕ, C ≤ (N : ℝ) ∧
    ∃ col : (Fin 2 → Fin N) → Bool,
      ∀ (wild : Fin 2 → Bool) (fixed : Fin 2 → Fin N),
        (∃ i, wild i = true) →
          ¬ (∃ b : Bool, ∀ t : Fin N, col (fun i => if wild i then t else fixed i) = b)

theorem target_bound : target_pred (3) := by
  unfold target_pred
  let col (w : Fin 2 → Fin 3) : Bool := Bool.xor (w 0 == 0) (w 1 == 1)
  exact ⟨3, by norm_num, col, by decide⟩

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
