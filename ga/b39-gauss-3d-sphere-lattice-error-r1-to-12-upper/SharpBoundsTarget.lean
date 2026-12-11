/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit OR PR to https://github.com/crowdsharp/slices under slices/ga/b39-gauss-3d-sphere-lattice-error-r1-to-12-upper/ (exclude .lake/) -/

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.IntervalCases

open Classical

namespace SharpBounds

/-- 3D Gauss Sphere Remainder Ratio max_{1≤R≤12} |N₃(R) − (4/3)π R³| / R² ≤ C (`max_{1 <= R <= 12} |#{(x,y,z) in Z^3 : x^2+y^2+z^2<=R^2} - (4/3)*pi*R^3| / R^2 <= C  (7 - 4*pi/3 = 2.811210...)`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ R : ℕ, 1 ≤ R ∧ R ≤ 12 → |(((((Finset.Icc (-(R : ℤ)) (R : ℤ) ×ˢ (Finset.Icc (-(R : ℤ)) (R : ℤ) ×ˢ Finset.Icc (-(R : ℤ)) (R : ℤ))).filter (fun t => t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 ≤ (R : ℤ) ^ 2)).card : ℕ) : ℝ) - (4 / 3) * Real.pi * (R : ℝ) ^ 3)| ≤ C * ((R : ℝ) ^ 2)

end SharpBounds

namespace SharpBounds

private def ball (r : ℕ) :=
  let I := Finset.Icc (-(r:ℤ)) r
  ((I ×ˢ (I ×ˢ I)).filter (fun p => p.1^2+p.2.1^2+p.2.2^2 ≤ (r:ℤ)^2)).card

private def gridSum (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => gridSum f n + f n

private theorem gridSum_eq (f : ℕ → ℕ) (n : ℕ) :
    gridSum f n = ∑ j ∈ Finset.range n, f j := by
  induction n with
  | zero => simp [gridSum]
  | succ n ih => rw [gridSum, ih, Finset.sum_range_succ]

private theorem sum_coords (r : ℕ) (f : ℤ → ℕ) :
    (∑ x ∈ Finset.Icc (-(r : ℤ)) r, f x) =
      gridSum (fun i => f ((i : ℤ) - r)) (2 * r + 1) := by
  rw [gridSum_eq]
  symm
  apply Finset.sum_bij (fun (i : ℕ) _ => (i : ℤ) - r)
  · intro i hi
    have hi' := Finset.mem_range.mp hi
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro i _ j _ h
    omega
  · intro x hx
    obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hx
    exact ⟨(x + r).toNat, Finset.mem_range.mpr (by omega), by omega⟩
  · intro i hi
    rfl

private theorem ball_rows (r : ℕ) :
    ball r = gridSum (fun i => gridSum (fun j => gridSum (fun k =>
      if ((i : ℤ) - r)^2 + ((j : ℤ) - r)^2 + ((k : ℤ) - r)^2 ≤ (r : ℤ)^2
        then 1 else 0) (2*r+1)) (2*r+1)) (2*r+1) := by
  dsimp only [ball]
  rw [Finset.card_filter, Finset.sum_product]
  simp_rw [Finset.sum_product, sum_coords]

section BallCounts

set_option maxRecDepth 4000

private theorem count_1 : ball 1 = 7 := (ball_rows 1).trans rfl
private theorem count_2 : ball 2 = 33 := (ball_rows 2).trans rfl
private theorem count_3 : ball 3 = 123 := (ball_rows 3).trans rfl
private theorem count_4 : ball 4 = 257 := (ball_rows 4).trans rfl
private theorem count_5 : ball 5 = 515 := (ball_rows 5).trans rfl
private theorem count_6 : ball 6 = 925 := (ball_rows 6).trans rfl
private theorem count_7 : ball 7 = 1419 := (ball_rows 7).trans rfl
private theorem count_8 : ball 8 = 2109 := (ball_rows 8).trans rfl
private theorem count_9 : ball 9 = 3071 := (ball_rows 9).trans rfl
private theorem count_10 : ball 10 = 4169 := (ball_rows 10).trans rfl
private theorem count_11 : ball 11 = 5575 := (ball_rows 11).trans rfl
private theorem count_12 : ball 12 = 7153 := (ball_rows 12).trans rfl

end BallCounts

theorem target_bound : target_pred (843362938564082704616/300000000000000000000) := by
  intro r ⟨hr,hr'⟩
  change |(ball r:ℝ) - (4/3:ℝ)*Real.pi*(r:ℝ)^3| ≤ _
  interval_cases r
  all_goals simp only [count_1, count_2, count_3, count_4, count_5, count_6,
    count_7, count_8, count_9, count_10, count_11, count_12]
  all_goals
    rw [abs_le]
    norm_num
    constructor <;> linarith only [Real.pi_gt_d20,Real.pi_lt_d20]

end SharpBounds
set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
