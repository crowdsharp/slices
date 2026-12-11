module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/wi/b50-wirtinger-discrete-n8/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Discrete Wirtinger Inequality on `C_8`:
    for all mean-zero `x : ZMod 8 → ℝ`, `C · ∑ x_k² ≤ ∑ (x_(k+1) - x_k)²`. -/
def target_pred (C : ℝ) : Prop :=
  ∀ x : ZMod 8 → ℝ,
    (∑ k : ZMod 8, x k) = 0 →
    C * (∑ k : ZMod 8, (x k) ^ 2) ≤ ∑ k : ZMod 8, (x (k + 1) - x k) ^ 2

theorem target_bound : target_pred (292893 / 500000) := by
  unfold target_pred
  intro x h
  let N := ∑ i : ZMod 8, x i ^ 2
  let T := ∑ i : ZMod 8, x i
  let E := ∑ i : ZMod 8, (x (i+1) - x i) ^ 2
  change T = 0 at h
  change (292893 / 500000 : ℝ) * N ≤ E
  have hN : N = (x 0 ^ 2 + (x 1 ^ 2 + (x 2 ^ 2 + (x 3 ^ 2 + (x 4 ^ 2 + (x 5 ^ 2 + (x 6 ^ 2 + (x 7 ^ 2 + (0))))))))) := by
    change (∑ i : Fin 8, (x i) ^ 2) = _
    first | rfl | (simp only [N, Fin.sum_univ_succ, Fin.sum_univ_zero]; rfl)
  have hT : T = (x 0 + (x 1 + (x 2 + (x 3 + (x 4 + (x 5 + (x 6 + (x 7 + (0))))))))) := by
    change (∑ i : Fin 8, x i) = _
    first | rfl | (simp only [T, Fin.sum_univ_succ, Fin.sum_univ_zero]; rfl)
  have hE : E = ((x 1 - x 0) ^ 2 + ((x 2 - x 1) ^ 2 + ((x 3 - x 2) ^ 2 + ((x 4 - x 3) ^ 2 + ((x 5 - x 4) ^ 2 + ((x 6 - x 5) ^ 2 + ((x 7 - x 6) ^ 2 + ((x 0 - x 7) ^ 2 + (0))))))))) := by
    change (∑ i : Fin 8, (x ((show ZMod 8 from i)+1) - x (show ZMod 8 from i))^2) = _
    first | rfl | (simp only [E, Fin.sum_univ_succ, Fin.sum_univ_zero]; rfl)
  have hc : E - (292893 / 500000 : ℝ) * N + (292893 / 4000000 : ℝ) * T ^ 2 =
      (5949749 / 4000000 : ℝ) * ((1 : ℝ) * x 0 + (-3707107 / 5949749 : ℝ) * x 1 + (292893 / 5949749 : ℝ) * x 2 + (292893 / 5949749 : ℝ) * x 3 + (292893 / 5949749 : ℝ) * x 4 + (292893 / 5949749 : ℝ) * x 5 + (292893 / 5949749 : ℝ) * x 6 + (-3707107 / 5949749 : ℝ) * x 7) ^ 2 +
        (1353554428347 / 1487437250000 : ℝ) * ((1 : ℝ) * x 1 + (-2621321309449 / 2707108856694 : ℝ) * x 2 + (292893 / 2242642 : ℝ) * x 3 + (292893 / 2242642 : ℝ) * x 4 + (292893 / 2242642 : ℝ) * x 5 + (292893 / 2242642 : ℝ) * x 6 + (-1500000309449 / 2707108856694 : ℝ) * x 7) ^ 2 +
        (170710980703354043 / 270710885669400000 : ℝ) * ((1 : ℝ) * x 2 + (-1103554492436054043 / 853554903516770215 : ℝ) * x 3 + (353553190551 / 1207108547245 : ℝ) * x 4 + (353553190551 / 1207108547245 : ℝ) * x 5 + (353553190551 / 1207108547245 : ℝ) * x 6 + (-500000218813554043 / 853554903516770215 : ℝ) * x 7) ^ 2 +
        (44194358246859269433601 / 106694362939596276875000 : ℝ) * ((1 : ℝ) * x 3 + (-301777419713953844683601 / 176777432987437077734404 : ℝ) * x 4 + (207106690551 / 292894237796 : ℝ) * x 5 + (207106690551 / 292894237796 : ℝ) * x 6 + (-125000077362345758683601 / 176777432987437077734404 : ℝ) * x 7) ^ 2 +
        (18306076631575915090056156921 / 88388716493718538867202000000 : ℝ) * ((1 : ℝ) * x 4 + (-44194490312613371160886552307 / 18306076631575915090056156921 : ℝ) * x 5 + (176776685910945957 / 73224215889662129 : ℝ) * x 6 + (-18305812500067711635485052307 / 18306076631575915090056156921 : ℝ) * x 7) ^ 2 +
        (27351775990564175455035145849 / 4576519157893978772514039230250000 : ℝ) * ((1 : ℝ) * x 5 + (-426777278262554043 / 250000747076108086 : ℝ) * x 6 + (176776531186445957 / 250000747076108086 : ℝ) * x 7) ^ 2 +
        (373538149801683601 / 125000373538054043000000 : ℝ) * ((1 : ℝ) * x 6 + (-1 : ℝ) * x 7) ^ 2 := by
    rw [hE, hN, hT]
    ring
  have hh : 0 ≤ E - (292893 / 500000 : ℝ) * N + (292893 / 4000000 : ℝ) * T ^ 2 := hc.symm ▸ (by positivity)
  rw [h] at hh
  linarith only [hh]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
