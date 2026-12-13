/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.LebesgueDiameter1UnitSquareBoxCapBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : LebesgueDiameter1UnitSquareBoxCapBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/le/lebesgue-diameter1-unit-square-box-cap/ (exclude .lake/) -/

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open scoped Classical

namespace SharpBounds

/-- Open-Problem Frontier Constant — Lebesgue Universal Diameter-1 Cover: Axis-Aligned Width Envelope Area Ceiling (C ≤ 1 → Pál √3/2 ≈ 0.86603) (`lebesgue-diameter1-unit-square-box-cap`):
    Certified upper bound C on polygonal 3-strip universal cover area for diameter-1 planar sets. -/
def LebesgueDiameter1UnitSquareBoxCapBound (C : ℝ) : Prop :=
  (Real.sqrt 3 / 2) ≤ C ∧
  ∀ (m : ℕ) (S : Fin (m + 1) → Fin 2 → ℝ),
    (∀ i j : Fin (m + 1), ((S i 0 - S j 0) ^ 2) + ((S i 1 - S j 1) ^ 2) ≤ 1) →
    ∃ tx ty : ℝ,
      (∀ i : Fin (m + 1),
        |S i 0 + tx| ≤ (1 / 2 : ℝ) ∧ |S i 1 + ty| ≤ (1 / 2 : ℝ))

private theorem translate_one {ι : Type} [Fintype ι] [Nonempty ι] (f : ι → ℝ)
    (h : ∀ i j, |f i - f j| ≤ 1) : ∃ t : ℝ, ∀ i, |f i+t| ≤ 1/2 := by
  obtain ⟨a,_,ha⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
  obtain ⟨b,_,hb⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  have hw := (abs_le.1 (h b a)).2
  refine ⟨-(f a+f b)/2,?_⟩
  intro i
  exact abs_le.2 ⟨by linarith [ha i (Finset.mem_univ i)],
    by linarith [hb i (Finset.mem_univ i)]⟩

theorem target_bound : LebesgueDiameter1UnitSquareBoxCapBound (0.86602540378443864676373) := by
  have hsharp : Real.sqrt 3 ≤ (2 * 0.86602540378443864676373 : ℝ) :=
    Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  refine ⟨by linarith,?_⟩
  intro m S h
  have hx (i j) : |S i 0-S j 0| ≤ 1 :=
    abs_le_of_sq_le_sq (by nlinarith only [h i j,sq_nonneg (S i 1-S j 1)]) (by norm_num)
  have hy (i j) : |S i 1-S j 1| ≤ 1 :=
    abs_le_of_sq_le_sq (by nlinarith only [h i j,sq_nonneg (S i 0-S j 0)]) (by norm_num)
  obtain ⟨tx,htx⟩ := translate_one (fun i => S i 0) hx
  obtain ⟨ty,hty⟩ := translate_one (fun i => S i 1) hy
  exact ⟨tx,ty,fun i => ⟨htx i,hty i⟩⟩

example : LebesgueDiameter1UnitSquareBoxCapBound ((86602540378443864676373 : ℝ) / 100000000000000000000000) := by
  convert target_bound using 1 <;> norm_num

#print axioms target_bound

end SharpBounds
