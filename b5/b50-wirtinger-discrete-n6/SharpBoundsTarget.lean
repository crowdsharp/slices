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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/wi/b50-wirtinger-discrete-n6/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Discrete Wirtinger Inequality on `C_6`:
    for all mean-zero `x : ZMod 6 → ℝ`, `C · ∑ x_k² ≤ ∑ (x_(k+1) - x_k)²`. -/
def target_pred (C : ℝ) : Prop :=
  ∀ x : ZMod 6 → ℝ,
    (∑ k : ZMod 6, x k) = 0 →
    C * (∑ k : ZMod 6, (x k) ^ 2) ≤ ∑ k : ZMod 6, (x (k + 1) - x k) ^ 2

theorem target_bound : target_pred (1) := by
  unfold target_pred
  intro x h
  let N := ∑ i : ZMod 6, x i ^ 2
  let T := ∑ i : ZMod 6, x i
  let E := ∑ i : ZMod 6, (x (i+1) - x i) ^ 2
  change T = 0 at h
  change (1 : ℝ) * N ≤ E
  have hN : N = (x 0 ^ 2 + (x 1 ^ 2 + (x 2 ^ 2 + (x 3 ^ 2 + (x 4 ^ 2 + (x 5 ^ 2 + (0))))))) := by
    change (∑ i : Fin 6, (x i) ^ 2) = _
    first | rfl | (simp only [N, Fin.sum_univ_succ, Fin.sum_univ_zero]; rfl)
  have hT : T = (x 0 + (x 1 + (x 2 + (x 3 + (x 4 + (x 5 + (0))))))) := by
    change (∑ i : Fin 6, x i) = _
    first | rfl | (simp only [T, Fin.sum_univ_succ, Fin.sum_univ_zero]; rfl)
  have hE : E = ((x 1 - x 0) ^ 2 + ((x 2 - x 1) ^ 2 + ((x 3 - x 2) ^ 2 + ((x 4 - x 3) ^ 2 + ((x 5 - x 4) ^ 2 + ((x 0 - x 5) ^ 2 + (0))))))) := by
    change (∑ i : Fin 6, (x ((show ZMod 6 from i)+1) - x (show ZMod 6 from i))^2) = _
    first | rfl | (simp only [E, Fin.sum_univ_succ, Fin.sum_univ_zero]; rfl)
  have hc : E - (1 : ℝ) * N + (1 / 6 : ℝ) * T ^ 2 =
      (7 / 6 : ℝ) * ((1 : ℝ) * x 0 + (-5 / 7 : ℝ) * x 1 + (1 / 7 : ℝ) * x 2 + (1 / 7 : ℝ) * x 3 + (1 / 7 : ℝ) * x 4 + (-5 / 7 : ℝ) * x 5) ^ 2 +
        (4 / 7 : ℝ) * ((1 : ℝ) * x 1 + (-5 / 4 : ℝ) * x 2 + (1 / 2 : ℝ) * x 3 + (1 / 2 : ℝ) * x 4 + (-3 / 4 : ℝ) * x 5) ^ 2 +
        (1 / 4 : ℝ) * ((1 : ℝ) * x 2 + (-2 : ℝ) * x 3 + (2 : ℝ) * x 4 + (-1 : ℝ) * x 5) ^ 2 := by
    rw [hE, hN, hT]
    ring
  have hh : 0 ≤ E - (1 : ℝ) * N + (1 / 6 : ℝ) * T ^ 2 := hc.symm ▸ (by positivity)
  rw [h] at hh
  linarith only [hh]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
