module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ch/b84-chsh-classical-bound/ (exclude .lake/) -/


namespace SharpBounds

/-- Classical Bell–CHSH inequality for all `a₀, a₁, b₀, b₁ ∈ {-1, 1}`: `|a₀*b₀ + a₀*b₁ + a₁*b₀ - a₁*b₁| ≤ C` (`C = 2`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ a₀ a₁ b₀ b₁ : ℝ, (a₀ = 1 ∨ a₀ = -1) → (a₁ = 1 ∨ a₁ = -1) →
    (b₀ = 1 ∨ b₀ = -1) → (b₁ = 1 ∨ b₁ = -1) →
    |a₀ * b₀ + a₀ * b₁ + a₁ * b₀ - a₁ * b₁| ≤ C

theorem target_bound : target_pred (2) := by
  unfold target_pred
  intro a₀ a₁ b₀ b₁ ha₀ ha₁ hb₀ hb₁
  rcases ha₀ with rfl | rfl <;> rcases ha₁ with rfl | rfl <;>
    rcases hb₀ with rfl | rfl <;> rcases hb₁ with rfl | rfl <;> norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
