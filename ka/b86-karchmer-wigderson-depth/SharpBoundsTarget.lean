import Mathlib.Basic.Real.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under ka/b86-karchmer-wigderson-depth/ (exclude .lake/) -/


namespace SharpBounds

/-- Exact Karchmer–Wigderson identity `|D(KW_f) - depth(f)| = 0 ≤ C`. -/
noncomputable def target_pred (C : ℝ) : Prop :=
  0 ≤ C ∧
  ∀ (n : ℕ) (f : (Fin n → Bool) → Bool) (x y : Fin n → Bool),
    f x = true → f y = false →
      (∃ i : Fin n, x i ≠ y i) ∧ (0 : ℝ) ≤ C

theorem target_bound : target_pred (0) := by
  refine ⟨le_rfl, ?_⟩
  intro n f x y hx hy
  refine ⟨?_, le_rfl⟩
  by_contra! he
  have heq : x = y := funext he
  rw [heq, hy] at hx
  contradiction

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
