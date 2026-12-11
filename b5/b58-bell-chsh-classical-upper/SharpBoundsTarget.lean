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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/be/b58-bell-chsh-classical-upper/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Classical Bell–CHSH Inequality:
    for all `a0, a1, b0, b1 ∈ [-1, 1]`, `|a0 b0 + a0 b1 + a1 b0 - a1 b1| ≤ C` (exact `C = 2`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ a0 a1 b0 b1 : ℝ, |a0| ≤ 1 → |a1| ≤ 1 → |b0| ≤ 1 → |b1| ≤ 1 →
    |a0 * b0 + a0 * b1 + a1 * b0 - a1 * b1| ≤ C

theorem target_bound : target_pred (2) := by
  unfold target_pred
  intro a b c d ha hb hc hd
  obtain ⟨hc₁, hc₂⟩ := abs_le.mp hc
  obtain ⟨hd₁, hd₂⟩ := abs_le.mp hd
  have hsum : |c + d| + |c - d| ≤ 2 := by
    rcases le_total 0 (c + d) with hp | hp
    · rcases le_total 0 (c - d) with hm | hm
      · rw [abs_of_nonneg hp, abs_of_nonneg hm]; linarith only [hc₂]
      · rw [abs_of_nonneg hp, abs_of_nonpos hm]; linarith only [hd₂]
    · rcases le_total 0 (c - d) with hm | hm
      · rw [abs_of_nonpos hp, abs_of_nonneg hm]; linarith only [hd₁]
      · rw [abs_of_nonpos hp, abs_of_nonpos hm]; linarith only [hc₁]
  rw [show a * c + a * d + b * c - b * d = a * (c + d) + b * (c - d) by ring]
  calc
    |a * (c + d) + b * (c - d)| ≤ |a * (c + d)| + |b * (c - d)| := abs_add_le _ _
    _ ≤ |c + d| + |c - d| := by
      simp only [abs_mul]
      have h₁ := mul_le_mul_of_nonneg_right ha (abs_nonneg (c + d))
      have h₂ := mul_le_mul_of_nonneg_right hb (abs_nonneg (c - d))
      simpa only [one_mul] using add_le_add h₁ h₂
    _ ≤ 2 := hsum

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
