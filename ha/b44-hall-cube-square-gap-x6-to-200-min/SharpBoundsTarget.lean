/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under ha/b44-hall-cube-square-gap-x6-to-200-min/ (exclude .lake/) -/

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Sqrt
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum.Prime

namespace SharpBounds

/-- Hall Cube–Square Separation min_{6≤x≤200, y≥1, x³≠y²} |x³ − y²| ≥ C (Attained at 32³ − 181² = 7) (`min_{6 <= x <= 200, 1 <= y <= 3000, x^3 != y^2} |x^3 - y^2| >= C  (1 -> sharp 7)`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ x ∈ Finset.Icc 6 200, ∀ y ∈ Finset.Icc 1 3000, x ^ 3 ≠ y ^ 2 → C ≤ |((x ^ 3 : ℕ) : ℝ) - ((y ^ 2 : ℕ) : ℝ)|

private abbrev cubeGapNeighbors (N g : ℕ) : Prop :=
  g ≤ N - (N.sqrt - 1)^2 ∧ (N ≠ N.sqrt^2 → g ≤ N - N.sqrt^2) ∧
    g ≤ (N.sqrt + 1)^2 - N

private theorem squareGapFromNeighbors (N y g : ℕ) (hg : 0 < g)
    (h : cubeGapNeighbors N g) (hne : N ≠ y^2) :
    (g : ℝ) ≤ |(N : ℝ) - ((y^2 : ℕ) : ℝ)| := by
  let r := N.sqrt
  have hroot : r^2 ≤ N := Nat.sqrt_le' N
  have hsucc : N < (r+1)^2 := Nat.lt_succ_sqrt' N
  obtain ⟨hl, he, hr⟩ := h
  change g ≤ N - (r - 1)^2 at hl
  change N ≠ r^2 → g ≤ N - r^2 at he
  change g ≤ (r + 1)^2 - N at hr
  rcases lt_trichotomy y r with hlt | rfl | hgt
  · have hpow := Nat.pow_le_pow_left (show y ≤ r-1 by omega) 2
    have hsum : g + y^2 ≤ N := by omega
    have hR : (g : ℝ) + ((y^2 : ℕ) : ℝ) ≤ N := by exact_mod_cast hsum
    exact (le_sub_iff_add_le.mpr hR).trans (le_abs_self _)
  · have hsum : g + r^2 ≤ N := by have := he hne; omega
    have hR : (g : ℝ) + ((r^2 : ℕ) : ℝ) ≤ N := by exact_mod_cast hsum
    exact (le_sub_iff_add_le.mpr hR).trans (le_abs_self _)
  · have hpow := Nat.pow_le_pow_left (show r+1 ≤ y by omega) 2
    have hsum : g + N ≤ y^2 := by omega
    have hR : (g : ℝ) + (N : ℝ) ≤ ((y^2 : ℕ) : ℝ) := by exact_mod_cast hsum
    have hh : (g : ℝ) ≤ -((N : ℝ) - ((y^2 : ℕ) : ℝ)) := by
      rwa [neg_sub, le_sub_iff_add_le]
    exact hh.trans (neg_le_abs _)

private theorem cubeGapCheck (j : Fin 195) : cubeGapNeighbors ((j.val + 6)^3) 7 := by
  have table : ∀ j : Fin 195, cubeGapNeighbors ((j.val + 6)^3) 7 := by decide +kernel
  exact table j

theorem target_bound : target_pred 7 := by
  intro x hx y _ hne
  have hx₁ := (Finset.mem_Icc.mp hx).1
  have hx₂ := (Finset.mem_Icc.mp hx).2
  let j : Fin 195 := ⟨x - 6, by omega⟩
  have hj : j.val + 6 = x := by dsimp [j]; omega
  have h := cubeGapCheck j
  rw [hj] at h
  simpa only [Nat.cast_ofNat] using squareGapFromNeighbors (x^3) y 7 (by decide) h hne

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
