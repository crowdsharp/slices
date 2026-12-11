/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/pa/b51-paley17-lambda2-exact/ (exclude .lake/) -/

import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Bits
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open Classical

namespace SharpBounds

/-- Airtight Mathlib-bound spec for a `8`-regular `17`-vertex graph with second eigenvalue `λ_2 ≤ C`:
    existence of a symmetric loopless `8`-regular graph `adj` on `Fin 17` such that every mean-zero
    `x : Fin 17 → ℝ` satisfies `∑ u, ∑ v, (if adj u v then x u * x v else 0) ≤ C · ∑ u, (x u)²`. -/
def target_pred (C : ℝ) : Prop :=
  ∃ adj : Fin 17 → Fin 17 → Bool,
    (∀ u : Fin 17, adj u u = false) ∧
    (∀ u v : Fin 17, adj u v = adj v u) ∧
    (∀ u : Fin 17, (Finset.univ.filter (fun v : Fin 17 => adj u v = true)).card = 8) ∧
    ∀ x : Fin 17 → ℝ, (∑ u : Fin 17, x u) = 0 →
      (∑ u : Fin 17, ∑ v : Fin 17, if adj u v = true then x u * x v else 0) ≤
        C * ∑ u : Fin 17, (x u) ^ 2

private def mat {n : ℕ} (adj : Fin n → Fin n → Bool) (u v : Fin n) : ℝ :=
  if adj u v = true then 1 else 0

private def action {n : ℕ} (adj : Fin n → Fin n → Bool) (x : Fin n → ℝ) (v : Fin n) : ℝ :=
  ∑ u, mat adj v u * x u

private def quad {n : ℕ} (adj : Fin n → Fin n → Bool) (x : Fin n → ℝ) : ℝ :=
  ∑ u, ∑ v, if adj u v = true then x u * x v else 0

private def normSq {n : ℕ} (x : Fin n → ℝ) : ℝ := ∑ u, x u ^ 2

private theorem quad_eq {n : ℕ} (adj : Fin n → Fin n → Bool) (x : Fin n → ℝ) :
    (∑ u, ∑ v, mat adj u v * x u * x v) = quad adj x := by
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  by_cases h : adj u v = true <;> simp [mat, h]

private theorem cross_eq {n : ℕ} (adj : Fin n → Fin n → Bool) (x : Fin n → ℝ) :
    (∑ u, x u * action adj x u) = quad adj x := by
  rw [← quad_eq]
  apply Finset.sum_congr rfl
  intro u _
  simp only [action, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  ring

private theorem srg_square (n d l m : ℕ) (adj : Fin n → Fin n → Bool)
    (hloop : ∀ u, adj u u = false) (hsym : ∀ u v, adj u v = adj v u)
    (hreg : ∀ u, (Finset.univ.filter (fun v : Fin n => adj u v = true)).card = d)
    (hcommon : ∀ u v, u ≠ v →
      (Finset.univ.filter (fun w : Fin n => adj u w = true ∧ adj v w = true)).card =
        if adj u v = true then l else m)
    (x : Fin n → ℝ) :
    (∑ v, action adj x v ^ 2) =
      ((d : ℝ) - m) * normSq x + ((l : ℝ) - m) * quad adj x +
      (m : ℝ) * (∑ u, x u)^2 := by
  classical
  have hAsym (u v : Fin n) : mat adj u v = mat adj v u := by simp only [mat, hsym u v]
  have hprod (u v w : Fin n) : mat adj u v * mat adj v w =
      if adj u v = true ∧ adj w v = true then 1 else 0 := by
    rw [hAsym v w]
    by_cases h1 : adj u v = true <;> by_cases h2 : adj w v = true <;> simp [mat, h1, h2]
  have hA2 (u w : Fin n) : (∑ v, mat adj u v * mat adj v w) =
      (if u = w then (d : ℝ) - m else 0) + (m : ℝ) + ((l : ℝ) - m) * mat adj u w := by
    have he : (∑ v, mat adj u v * mat adj v w) =
        ((Finset.univ.filter (fun v => adj u v = true ∧ adj w v = true)).card : ℝ) := by
      simp_rw [hprod]
      exact Finset.sum_boole _ _
    rw [he]
    by_cases huw : u = w
    · subst w
      simp only [and_self, mat, hreg, hloop, Bool.false_eq_true, ite_false, ite_true, mul_zero, add_zero]
      ring
    · rw [hcommon _ _ huw, ite_eq_right huw]
      cases h : adj u w <;> simp [mat, h]
  have hdiag (u : Fin n) :
      (∑ w : Fin n, (if u = w then (d : ℝ) - m else 0) * x u * x w) =
        ((d : ℝ) - m) * x u ^ 2 := by
    simp_rw [ite_mul, zero_mul]
    simp [pow_two, mul_assoc]
  have hJ : (∑ u, ∑ w, (m : ℝ) * x u * x w) = (m : ℝ) * (∑ u, x u)^2 := by
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
    ring
  have hK : (∑ u, ∑ w, ((l : ℝ) - m) * mat adj u w * x u * x w) =
      ((l : ℝ) - m) * quad adj x := by
    have ht (u w : Fin n) : ((l : ℝ) - m) * mat adj u w * x u * x w =
        ((l : ℝ) - m) * (mat adj u w * x u * x w) := by ring
    simp only [ht, ← Finset.mul_sum, quad_eq]
  calc
    (∑ v, action adj x v ^ 2) = ∑ v, ∑ u, ∑ w, (mat adj u v * mat adj v w) * x u * x w := by
      apply Finset.sum_congr rfl
      intro v _
      simp only [action, pow_two, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u _
      apply Finset.sum_congr rfl
      intro w _
      rw [hAsym v u]
      ring
    _ = ∑ u, ∑ w, ∑ v, (mat adj u v * mat adj v w) * x u * x w := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro u _
      rw [Finset.sum_comm]
    _ = ∑ u, ∑ w, ((if u = w then (d : ℝ) - m else 0) + (m : ℝ) + ((l : ℝ) - m) * mat adj u w) *
          x u * x w := by
      simp_rw [← Finset.sum_mul, hA2]
    _ = _ := by
      simp only [add_mul, Finset.sum_add_distrib, hdiag, hJ, hK]
      rw [← Finset.mul_sum]
      unfold normSq
      ring

private theorem upper_bound (n d l m : ℕ) (adj : Fin n → Fin n → Bool) (r : ℝ)
    (hroot : (d : ℝ) - m = r * (r - ((l : ℝ) - m)))
    (hgap : 0 < 2 * r - ((l : ℝ) - m))
    (hloop : ∀ u, adj u u = false) (hsym : ∀ u v, adj u v = adj v u)
    (hreg : ∀ u, (Finset.univ.filter (fun v : Fin n => adj u v = true)).card = d)
    (hcommon : ∀ u v, u ≠ v →
      (Finset.univ.filter (fun w : Fin n => adj u w = true ∧ adj v w = true)).card =
        if adj u v = true then l else m)
    (x : Fin n → ℝ) (hx : ∑ u, x u = 0) :
    quad adj x ≤ r * normSq x := by
  have hsq := srg_square n d l m adj hloop hsym hreg hcommon x
  rw [hx, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, add_zero, hroot] at hsq
  have hpos : 0 ≤ ∑ u, (action adj x u - r * x u)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have he (u : Fin n) : (action adj x u - r*x u)^2 =
      action adj x u ^ 2 - (2*r) * (x u * action adj x u) + r^2 * x u^2 := by ring
  have hN : (∑ u, x u ^ 2) = normSq x := rfl
  simp only [he, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    hsq, cross_eq, hN] at hpos
  apply le_of_mul_le_mul_left _ hgap
  nlinarith only [hpos]

private def rows : Array ℕ := #[107286, 83501, 35931, 71862, 12653, 25306, 50612, 101224, 71377, 11683, 23366, 46732, 93464, 55857, 111714, 92357, 53643]

private def adj (u v : Fin 17) : Bool := (rows[u.val]?.getD 0).testBit v.val

private theorem no_loops : ∀ u : Fin 17, adj u u = false := by decide +kernel

set_option maxRecDepth 4096 in
private theorem symmetric : ∀ u v : Fin 17, adj u v = adj v u := by decide +kernel

set_option maxRecDepth 4096 in
private theorem regular : ∀ u : Fin 17, (Finset.univ.filter (fun v => adj u v = true)).card = 8 := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
private theorem common_neighbors : ∀ u v : Fin 17, u ≠ v →
    (Finset.univ.filter (fun w => adj u w = true ∧ adj v w = true)).card =
      if adj u v = true then 3 else 4 := by
  decide +kernel

theorem target_bound : target_pred 1.561552812809 := by
  refine ⟨adj, no_loops, symmetric, regular, ?_⟩
  intro x hx
  let r := (Real.sqrt 17 - 1) / 2
  have hs : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
  have hroot : (8 : ℝ) - 4 = r * (r - ((3 : ℝ) - 4)) := by
    dsimp [r]
    nlinarith only [hs]
  have hgap : 0 < 2*r - ((3 : ℝ) - 4) := by
    dsimp [r]
    linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 17)]
  have hr : r ≤ 1.561552812809 := by
    have hl : Real.sqrt 17 ≤ 2 * 1.561552812809 + 1 :=
      Real.sqrt_le_iff.mpr (by norm_num)
    dsimp [r]
    linarith
  exact (upper_bound 17 8 3 4 adj r hroot hgap no_loops symmetric regular common_neighbors x hx).trans
    (mul_le_mul_of_nonneg_right hr (Finset.sum_nonneg fun _ _ => sq_nonneg _))

#print axioms target_bound

end SharpBounds
