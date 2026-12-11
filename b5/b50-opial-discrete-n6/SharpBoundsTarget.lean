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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/op/b50-opial-discrete-n6/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Discrete Opial Inequality on `Fin 6` with `x 0 = 0`:
    `∑ k : Fin 5, |x k| * |x (k+1) - x k| ≤ C · ∑ k : Fin 5, (x (k+1) - x k)²`. -/
def target_pred (C : ℝ) : Prop :=
  ∀ x : Fin 6 → ℝ, x 0 = 0 →
    (∑ k : Fin 5, |x k.castSucc| * |x k.succ - x k.castSucc|) ≤
      C * ∑ k : Fin 5, (x k.succ - x k.castSucc) ^ 2

theorem target_bound : target_pred (2) := by
  unfold target_pred
  intro x hx
  let d (i : Fin 5) := |x i.succ - x i.castSucc|
  have hstep (i : Fin 5) : |x i.succ| ≤ |x i.castSucc| + d i := by
    rw [add_comm]
    calc
      _ = |x i.succ - x i.castSucc + x i.castSucc| := by rw [sub_add_cancel]
      _ ≤ _ := abs_add_le _ _
  have h0 : |x 0| ≤ 0 := by rw [hx, abs_zero]
  have h1 : |x 1| ≤ d 0 := by
    have hi : |x 1| ≤ |x 0| + d 0 := hstep 0
    linarith only [hi, h0]
  have h2 : |x 2| ≤ d 0 + d 1 := by
    have hi : |x 2| ≤ |x 1| + d 1 := hstep 1
    linarith only [hi, h1]
  have h3 : |x 3| ≤ d 0 + d 1 + d 2 := by
    have hi : |x 3| ≤ |x 2| + d 2 := hstep 2
    linarith only [hi, h2]
  have h4 : |x 4| ≤ d 0 + d 1 + d 2 + d 3 := by
    have hi : |x 4| ≤ |x 3| + d 3 := hstep 3
    linarith only [hi, h3]
  have hn (i : Fin 5) : 0 ≤ d i := abs_nonneg _
  have hm0 : |x 0| * d 0 ≤ (0) * d 0 :=
    mul_le_mul_of_nonneg_right h0 (hn 0)
  have hm1 : |x 1| * d 1 ≤ (d 0) * d 1 :=
    mul_le_mul_of_nonneg_right h1 (hn 1)
  have hm2 : |x 2| * d 2 ≤ (d 0 + d 1) * d 2 :=
    mul_le_mul_of_nonneg_right h2 (hn 2)
  have hm3 : |x 3| * d 3 ≤ (d 0 + d 1 + d 2) * d 3 :=
    mul_le_mul_of_nonneg_right h3 (hn 3)
  have hm4 : |x 4| * d 4 ≤ (d 0 + d 1 + d 2 + d 3) * d 4 :=
    mul_le_mul_of_nonneg_right h4 (hn 4)
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (|x 0| * d 0 + (|x 1| * d 1 + (|x 2| * d 2 + (|x 3| * d 3 + (|x 4| * d 4 + (0)))))) ≤ 2 * ((x 1 - x 0) ^ 2 + ((x 2 - x 1) ^ 2 + ((x 3 - x 2) ^ 2 + ((x 4 - x 3) ^ 2 + ((x 5 - x 4) ^ 2 + (0))))))
  have hs (i : Fin 5) : (x i.succ - x i.castSucc) ^ 2 = d i ^ 2 := (sq_abs _).symm
  have ht : ((x 1 - x 0) ^ 2 + ((x 2 - x 1) ^ 2 + ((x 3 - x 2) ^ 2 + ((x 4 - x 3) ^ 2 + ((x 5 - x 4) ^ 2 + (0)))))) = (d 0 ^ 2 + (d 1 ^ 2 + (d 2 ^ 2 + (d 3 ^ 2 + (d 4 ^ 2 + (0)))))) := by
    have ht0 : (x 1 - x 0) ^ 2 = d 0 ^ 2 := hs 0
    have ht1 : (x 2 - x 1) ^ 2 = d 1 ^ 2 := hs 1
    have ht2 : (x 3 - x 2) ^ 2 = d 2 ^ 2 := hs 2
    have ht3 : (x 4 - x 3) ^ 2 = d 3 ^ 2 := hs 3
    have ht4 : (x 5 - x 4) ^ 2 = d 4 ^ 2 := hs 4
    rw [ht0, ht1, ht2, ht3, ht4]
  rw [ht]
  nlinarith only [hm0, hm1, hm2, hm3, hm4, sq_nonneg (d 0 - d 1), sq_nonneg (d 0 - d 2), sq_nonneg (d 0 - d 3), sq_nonneg (d 0 - d 4), sq_nonneg (d 1 - d 2), sq_nonneg (d 1 - d 3), sq_nonneg (d 1 - d 4), sq_nonneg (d 2 - d 3), sq_nonneg (d 2 - d 4), sq_nonneg (d 3 - d 4)]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
