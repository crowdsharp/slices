/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ed/b31-edp-c1-exact-12-discrepancy/ (exclude .lake/) -/

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Group.Unbundled.Int
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Upper bound `C` (`C = 12` exact) on the minimal length `N` forcing discrepancy `≥ 2` for every `f : ℕ → {±1}`. -/
def target_pred (C : ℝ) : Prop :=
  ∃ N : ℕ, 1 ≤ N ∧ (N : ℝ) ≤ C ∧
    ∀ f : ℕ → ℤ, (∀ n, 1 ≤ n → n ≤ N → f n = 1 ∨ f n = -1) →
      ∃ d m : ℕ, 1 ≤ d ∧ 1 ≤ m ∧ m * d ≤ N ∧ 2 ≤ |∑ k ∈ Finset.Icc 1 m, f (k * d)|

private theorem discrepancy_one_contradiction (f : ℕ → ℤ)
    (hs : ∀ n, 1 ≤ n → n ≤ 12 → f n = 1 ∨ f n = -1)
    (hd : ∀ d m : ℕ, 1 ≤ d → 1 ≤ m → m * d ≤ 12 →
      |∑ k ∈ Finset.Icc 1 m, f (k * d)| ≤ 1) : False := by
  have even_zero (d m : ℕ) (hd₀ : 1 ≤ d) (hm₀ : 1 ≤ m)
      (hm : m * d ≤ 12) (he : m % 2 = 0) : (∑ k ∈ Finset.Icc 1 m, f (k * d)) = 0 := by
    have parity (t : ℕ) (ht : t ≤ m) :
        (∑ k ∈ Finset.Icc 1 t, f (k * d)) % 2 = (t : ℤ) % 2 := by
      induction t with
      | zero => simp
      | succ t ih =>
        rw [Finset.sum_Icc_succ_top (by omega), Int.add_emod, ih (by omega), Nat.cast_succ]
        have hpos : 1 ≤ (t + 1) * d := Nat.succ_le_iff.mpr (Nat.mul_pos (by omega) (by omega))
        have htop := (Nat.mul_le_mul_right d ht).trans hm
        rcases hs ((t + 1) * d) hpos htop with hp | hp <;> rw [hp] <;> omega
    have hp := parity m le_rfl
    have he' : (m : ℤ) % 2 = 0 := by exact_mod_cast he
    have habs := abs_le.mp (hd d m hd₀ hm₀ hm)
    omega
  have i2 : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide +kernel
  have i4 : Finset.Icc 1 4 = ({1, 2, 3, 4} : Finset ℕ) := by decide +kernel
  have i6 : Finset.Icc 1 6 = ({1, 2, 3, 4, 5, 6} : Finset ℕ) := by decide +kernel
  have i8 : Finset.Icc 1 8 = ({1, 2, 3, 4, 5, 6, 7, 8} : Finset ℕ) := by decide +kernel
  have i10 : Finset.Icc 1 10 = ({1, 2, 3, 4, 5, 6, 7, 8, 9, 10} : Finset ℕ) := by decide +kernel
  have h₁ := even_zero 1 2 (by decide) (by decide) (by decide) (by decide)
  have h₂ := even_zero 2 2 (by decide) (by decide) (by decide) (by decide)
  have h₃ := even_zero 3 2 (by decide) (by decide) (by decide) (by decide)
  have h₄ := even_zero 6 2 (by decide) (by decide) (by decide) (by decide)
  have h₅ := even_zero 1 4 (by decide) (by decide) (by decide) (by decide)
  have h₆ := even_zero 2 4 (by decide) (by decide) (by decide) (by decide)
  have h₇ := even_zero 3 4 (by decide) (by decide) (by decide) (by decide)
  have h₈ := even_zero 2 6 (by decide) (by decide) (by decide) (by decide)
  have h₉ := even_zero 1 8 (by decide) (by decide) (by decide) (by decide)
  have h₁₀ := even_zero 1 10 (by decide) (by decide) (by decide) (by decide)
  norm_num [i2, i4, i6, i8, i10, Finset.sum_insert] at h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀
  have hf := hs 1 (by decide) (by decide)
  rcases hf with hf | hf <;> omega

private theorem discrepancy_one_fails (f : ℕ → ℤ)
    (hs : ∀ n, 1 ≤ n → n ≤ 12 → f n = 1 ∨ f n = -1) :
    ∃ d m : ℕ, 1 ≤ d ∧ 1 ≤ m ∧ m * d ≤ 12 ∧
      2 ≤ |∑ k ∈ Finset.Icc 1 m, f (k * d)| := by
  by_contra! h
  apply discrepancy_one_contradiction f hs
  intro d m hd hm hdm
  have hh := h d m hd hm hdm
  omega

theorem target_bound : target_pred 12 := by
  exact ⟨12, by decide, by norm_num, discrepancy_one_fails⟩

#print axioms target_bound

end SharpBounds
