/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ho/b51-hoffman-singleton-lambdamin/ (exclude .lake/) -/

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

/-- Airtight Mathlib-bound spec for a `7`-regular `50`-vertex graph with smallest eigenvalue `λ_min ≥ C`:
    existence of a symmetric loopless `7`-regular graph `adj` on `Fin 50` such that every `x` satisfies
    `C · ∑ (x u)² ≤ ∑ u, ∑ v, (if adj u v then x u * x v else 0)`. -/
def target_pred (C : ℝ) : Prop :=
  ∃ adj : Fin 50 → Fin 50 → Bool,
    (∀ u : Fin 50, adj u u = false) ∧
    (∀ u v : Fin 50, adj u v = adj v u) ∧
    (∀ u : Fin 50, (Finset.univ.filter (fun v : Fin 50 => adj u v = true)).card = 7) ∧
    ∀ x : Fin 50 → ℝ,
      C * (∑ u : Fin 50, (x u) ^ 2) ≤
        ∑ u : Fin 50, ∑ v : Fin 50, if adj u v = true then x u * x v else 0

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

private theorem hoffman_lower (adj : Fin 50 → Fin 50 → Bool)
    (hloop : ∀ u, adj u u = false) (hsym : ∀ u v, adj u v = adj v u)
    (hreg : ∀ u, (Finset.univ.filter (fun v : Fin 50 => adj u v = true)).card = 7)
    (hcommon : ∀ u v, u ≠ v →
      (Finset.univ.filter (fun w : Fin 50 => adj u w = true ∧ adj v w = true)).card =
        if adj u v = true then 0 else 1)
    (x : Fin 50 → ℝ) : -3 * normSq x ≤ quad adj x := by
  let s : ℝ := ∑ u, x u
  let z : Fin 50 → ℝ := fun u => action adj x u + 3*x u
  have hrow (u : Fin 50) : ∑ v, mat adj u v = 7 := by simp only [mat, Finset.sum_boole, hreg, Nat.cast_ofNat]
  have hcol (v : Fin 50) : ∑ u, mat adj u v = 7 := by simpa only [mat, hsym v] using hrow v
  have hsum : ∑ u, z u = 10*s := by
    simp only [z, action, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [Finset.sum_comm (f := fun u v => mat adj u v * x v)]
    simp only [← Finset.sum_mul, hcol, ← Finset.mul_sum, s]
    ring
  have hsq := srg_square 50 7 0 1 adj hloop hsym hreg hcommon x
  have he (u : Fin 50) : z u^2 = action adj x u^2 + 6 * (x u * action adj x u) + 9*x u^2 := by dsimp [z]; ring
  have hN : (∑ u, x u ^ 2) = normSq x := rfl
  have hzsq : ∑ u, z u ^ 2 = 15 * normSq x + 5 * quad adj x + s^2 := by
    simp only [he, Finset.sum_add_distrib, ← Finset.mul_sum, hsq, cross_eq, hN, s]
    norm_num
    ring
  have hC := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 50)) (fun _ => (1 : ℝ)) z
  simp only [one_mul, one_pow, hsum, hzsq, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_ofNat, mul_one] at hC
  nlinarith only [hC, sq_nonneg s]

private def rows : Array ℕ := #[36319350751250, 72638701502469, 145277403004938, 290554806009876, 581109612019721, 571885666435648, 53055798116512, 72026735771968, 142988319654528, 285943353311520, 284228084320256, 567391016719360, 44066498684928, 88099711373312, 142114562253824, 158407017955328, 282729174433792, 565425062871040, 40134590988288, 79204029071360, 75058900893696, 150084483284992, 299103814680576, 564122768900096, 37529970540544, 403735585, 807471170, 574754948, 109322504, 218645008, 12887138817, 25774276642, 18262524996, 3238037640, 6443569424, 412321581313, 824642146818, 584132403236, 103080411208, 206160790672, 13194148003969, 26388295976194, 18691698985476, 3298537508904, 6597074002000, 422212482109505, 844424931713154, 598134327656708, 105553120527880, 211106241054768]

private def adj (u v : Fin 50) : Bool := (rows[u.val]?.getD 0).testBit v.val

private theorem no_loops : ∀ u : Fin 50, adj u u = false := by decide +kernel

set_option maxRecDepth 4096 in
private theorem symmetric : ∀ u v : Fin 50, adj u v = adj v u := by decide +kernel

set_option maxRecDepth 4096 in
private theorem regular : ∀ u : Fin 50, (Finset.univ.filter (fun v => adj u v = true)).card = 7 := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
private theorem common_neighbors : ∀ u v : Fin 50, u ≠ v →
    (Finset.univ.filter (fun w => adj u w = true ∧ adj v w = true)).card =
      if adj u v = true then 0 else 1 := by
  intro u
  fin_cases u <;> decide +kernel

theorem target_bound : target_pred (-3) := by
  exact ⟨adj, no_loops, symmetric, regular, hoffman_lower adj no_loops symmetric regular common_neighbors⟩

#print axioms target_bound

end SharpBounds
