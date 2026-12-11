/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.FwAllKRateNumeratorBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : FwAllKRateNumeratorBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/fw/fw-all-k-rate-numerator/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.Order.Archimedean.Real.Basic

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Frank–Wolfe Universal O(C · C_f / (k + 2)) Rate Numerator (`fw-all-k-rate-numerator`):
    Sharp universal numerator C = 2 in Jaggi's 2 C_f / (k + 2) Frank–Wolfe convergence bound. -/
def FwAllKRateNumeratorBound (C : ℝ) : Prop :=
  ∀ (C_f : ℝ) (h : ℕ → ℝ),
    0 ≤ C_f →
    (∀ t : ℕ, h (t + 1) ≤ (1 - (2 : ℝ) / ((t : ℝ) + 2)) * h t + (2 * C_f) / (((t : ℝ) + 2) ^ 2)) →
    ∀ k : ℕ, 1 ≤ k → h k ≤ (C * C_f) / ((k : ℝ) + 2)

private theorem harmonic_bound (C_f : ℝ) (h : ℕ → ℝ) (hf : 0 ≤ C_f)
    (hrec : ∀ t : ℕ, h (t + 1) ≤ (1 - (2 : ℝ) / ((t : ℝ) + 2)) * h t +
      (2 * C_f) / (((t : ℝ) + 2) ^ 2)) :
    ∀ k : ℕ, 1 ≤ k → h k ≤ (2 * C_f) / ((k : ℝ) + 2) := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    have h0 := hrec 0
    norm_num at h0 ⊢
    linarith
  | succ k hk ih =>
    let d : ℝ := (k : ℝ) + 2
    have hd : 0 < d := by dsimp [d]; positivity
    have hd' : 0 < d + 1 := by linarith
    have h2 : (2 : ℝ) ≤ d := by dsimp [d]; linarith [Nat.cast_nonneg k (α := ℝ)]
    have hcoef : 0 ≤ 1 - 2 / d := sub_nonneg.mpr ((div_le_iff₀ hd).2 (by simpa using h2))
    have he : 2 * C_f / (d + 1) - ((1 - 2 / d) * ((2 * C_f) / d) +
        (2 * C_f) / d ^ 2) = (2 * C_f) / (d^2 * (d + 1)) := by
      field_simp
      <;> ring
    have hle := sub_nonneg.mp (he.symm ▸ div_nonneg (by positivity : 0 ≤ 2 * C_f)
      (mul_nonneg (sq_nonneg d) hd'.le))
    calc
      h (k+1) ≤ (1 - 2 / d) * h k + (2 * C_f) / d^2 := hrec k
      _ ≤ (1 - 2 / d) * ((2 * C_f) / d) + (2 * C_f) / d^2 :=
        add_le_add_left (mul_le_mul_of_nonneg_left ih hcoef) _
      _ ≤ (2 * C_f) / (d + 1) := hle
      _ = (2 * C_f) / (((k + 1 : ℕ) : ℝ) + 2) := by push_cast; congr 1; dsimp [d]; ring

theorem target_bound : FwAllKRateNumeratorBound 2 := by
  intro C_f h hf hrec
  exact harmonic_bound C_f h hf hrec

theorem coefficient_floor (C : ℝ) (h : FwAllKRateNumeratorBound C) : 2 ≤ C := by
  by_contra! hC
  let a := (max C 1 + 2) / 2
  have ha₁ : 1 ≤ a := by dsimp [a]; linarith [le_max_right C (1 : ℝ)]
  have ha₂ : a < 2 := by dsimp [a]; linarith [max_lt hC (by norm_num : (1 : ℝ) < 2)]
  have haC : C < a := by dsimp [a]; linarith [le_max_left C (1 : ℝ)]
  have hgap : 0 < 2 - a := by linarith
  let b : ℝ := 4 / (2 - a)
  have hb₄ : 4 ≤ b := (le_div_iff₀ hgap).2 (by linarith)
  have hb : 0 < b := by linarith
  have hba : (2 - a) * b = 4 := by dsimp [b]; field_simp
  let g (t : ℕ) := a / ((t : ℝ) + b)
  have hrec (t : ℕ) : g (t + 1) ≤
      (1 - (2 : ℝ) / ((t : ℝ) + 2)) * g t + (2 * (1 : ℝ)) / (((t : ℝ) + 2) ^ 2) := by
    let x : ℝ := t
    have hx : 0 ≤ x := Nat.cast_nonneg _
    have hd₁ : 0 < x + 2 := by linarith
    have hd₂ : 0 < x + b := by linarith
    have hd₃ : 0 < x + b + 1 := by linarith
    have he : (1-2/(x+2))*(a/(x+b)) + 2/(x+2)^2 - a/(x+b+1) =
        ((2-a)*x^2 + (2*(2-a)*b+2-2*a)*x + 2*b*(b+1-2*a)) /
        ((x+2)^2*(x+b)*(x+b+1)) := by
      field_simp [hd₁.ne', hd₂.ne', hd₃.ne']
      <;> ring
    have hc : 0 ≤ 2*(2-a)*b+2-2*a := by nlinarith only [hba, ha₂]
    have hd : 0 ≤ b+1-2*a := by linarith
    have hn := add_nonneg (add_nonneg (mul_nonneg hgap.le (sq_nonneg x)) (mul_nonneg hc hx))
      (mul_nonneg (by positivity : 0 ≤ 2*b) hd)
    have hh := sub_nonneg.mp (he.symm ▸ div_nonneg hn (by positivity))
    simp only [g, Nat.cast_add, Nat.cast_one, mul_one]
    change a / (x + 1 + b) ≤ _
    rw [add_right_comm x 1 b]
    exact hh
  obtain ⟨k, hk⟩ := exists_nat_gt ((C*b - 2*a)/(a-C))
  have hk₁ : ((C*b - 2*a)/(a-C)) < ((k+1 : ℕ) : ℝ) := by
    push_cast
    linarith
  have h₁ := h 1 g (by norm_num) hrec (k+1) (by omega)
  let x : ℝ := (k+1 : ℕ)
  have hx : 0 ≤ x := Nat.cast_nonneg _
  have hd₁ : 0 < x + 2 := by linarith
  have hd₂ : 0 < x + b := by linarith
  have hmul : a*(x+2) ≤ C*(x+b) := (div_le_div_iff₀ hd₂ hd₁).1 (by simpa only [g, mul_one] using h₁)
  have hcontra := (div_lt_iff₀ (show 0 < a-C by linarith)).1 hk₁
  change C*b - 2*a < x*(a-C) at hcontra
  nlinarith only [hmul, hcontra]

#print axioms coefficient_floor

#print axioms target_bound

end SharpBounds
