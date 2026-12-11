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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/pr/b84-pr-box-nosignaling/ (exclude .lake/) -/


namespace SharpBounds

/-- Popescu–Rohrlich no-signaling box algebraic CHSH ceiling: `∀ s₁ s₂ s₃ s₄ ∈ [-1, 1], |s₁+s₂+s₃-s₄| ≤ C` (`C = 4`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ s₁ s₂ s₃ s₄ : ℝ, |s₁| ≤ 1 → |s₂| ≤ 1 → |s₃| ≤ 1 → |s₄| ≤ 1 →
    |s₁ + s₂ + s₃ - s₄| ≤ C

theorem target_bound : target_pred (4) := by
  unfold target_pred
  intro a b c d ha hb hc hd
  obtain ⟨ha₁, ha₂⟩ := abs_le.mp ha
  obtain ⟨hb₁, hb₂⟩ := abs_le.mp hb
  obtain ⟨hc₁, hc₂⟩ := abs_le.mp hc
  obtain ⟨hd₁, hd₂⟩ := abs_le.mp hd
  exact abs_le.mpr ⟨by linarith only [ha₁, hb₁, hc₁, hd₂], by linarith only [ha₂, hb₂, hc₂, hd₁]⟩

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
