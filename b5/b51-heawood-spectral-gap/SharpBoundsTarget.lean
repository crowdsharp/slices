/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/he/b51-heawood-spectral-gap/ (exclude .lake/) -/

import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Bits
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open Classical

namespace SharpBounds

/-- Airtight Mathlib-bound spec for Laplacian algebraic connectivity `λ_2(L) ≥ C` of a `3`-regular `14`-vertex graph:
    for every mean-zero `x`, `C · ∑ (x u)² ≤ (1/2) ∑ u, ∑ v, (if adj u v then (x u - x v)² else 0)`. -/
def target_pred (C : ℝ) : Prop :=
  ∃ adj : Fin 14 → Fin 14 → Bool,
    (∀ u : Fin 14, adj u u = false) ∧
    (∀ u v : Fin 14, adj u v = adj v u) ∧
    (∀ u : Fin 14, (Finset.univ.filter (fun v : Fin 14 => adj u v = true)).card = 3) ∧
    ∀ x : Fin 14 → ℝ, (∑ u : Fin 14, x u) = 0 →
      C * (∑ u : Fin 14, (x u) ^ 2) ≤
        (1 / 2 : ℝ) * ∑ u : Fin 14, ∑ v : Fin 14, if adj u v = true then (x u - x v) ^ 2 else 0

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



private def rows : Array ℕ := #[1408, 2816, 5632, 11264, 6272, 12544, 8832, 81, 35, 70, 13, 26, 52, 104]
private def adj (u v : Fin 14) : Bool := (rows[u.val]?.getD 0).testBit v.val
private def part (u : Fin 14) : Bool := decide (u.val < 7)
private def sign (u : Fin 14) : ℝ := if part u then 1 else -1

private theorem no_loops : ∀ u : Fin 14, adj u u = false := by decide +kernel
private theorem symmetric : ∀ u v : Fin 14, adj u v = adj v u := by decide +kernel
private theorem regular : ∀ u : Fin 14, (Finset.univ.filter (fun v => adj u v = true)).card = 3 := by decide +kernel
private theorem bipartite : ∀ u v : Fin 14, adj u v = true → part u ≠ part v := by decide +kernel

set_option maxRecDepth 4096 in
private theorem common_neighbors : ∀ u v : Fin 14, u ≠ v →
    (Finset.univ.filter (fun w => adj u w = true ∧ adj v w = true)).card =
      if part u = part v then 1 else 0 := by decide +kernel

private theorem sign_sq (u : Fin 14) : sign u ^ 2 = 1 := by
  cases h : part u <;> norm_num [sign, h]

private theorem sign_edge (u v : Fin 14) (h : adj u v = true) : sign u = -sign v := by
  have hb := bipartite u v h
  cases hu : part u <;> cases hv : part v <;> simp_all [sign]

private theorem sign_indicator (u v : Fin 14) :
    (if part u = part v then (1 : ℝ) else 0) = (1 + sign u * sign v) / 2 := by
  cases hu : part u <;> cases hv : part v <;> norm_num [sign, hu, hv]

private theorem squared_adjacency (u w : Fin 14) :
    (∑ v, mat adj u v * mat adj v w) =
      (if u = w then (2 : ℝ) else 0) + (1 + sign u * sign w) / 2 := by
  have hprod (v : Fin 14) : mat adj u v * mat adj v w =
      if adj u v = true ∧ adj w v = true then 1 else 0 := by
    rw [show mat adj v w = mat adj w v by simp only [mat, symmetric v w]]
    by_cases h1 : adj u v = true <;> by_cases h2 : adj w v = true <;> simp [mat, h1, h2]
  simp only [hprod, Finset.sum_boole]
  by_cases huw : u = w
  · subst w
    simp only [and_self, regular, ite_true, Nat.cast_ofNat, ← sq, sign_sq]
    norm_num
  · rw [common_neighbors _ _ huw, ite_eq_right huw, zero_add]
    rw [← sign_indicator]
    split_ifs <;> norm_num

private theorem double_sum (x : Fin 14 → ℝ) :
    (∑ u, ∑ v, x u * x v) = (∑ u, x u) ^ 2 := by
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  ring

private theorem squared_action (x : Fin 14 → ℝ) (hx : ∑ u, x u = 0) :
    (∑ v, action adj x v ^ 2) = 2 * normSq x + (∑ u, sign u * x u)^2 / 2 := by
  have hAsym (u v : Fin 14) : mat adj u v = mat adj v u := by simp only [mat, symmetric u v]
  have hdiag (u : Fin 14) :
      (∑ w : Fin 14, (if u = w then (2 : ℝ) else 0) * x u * x w) = 2 * x u ^ 2 := by
    simp_rw [ite_mul, zero_mul]
    simp [pow_two, mul_assoc]
  have hpart (u w : Fin 14) : ((1 + sign u * sign w) / 2) * x u * x w =
      (1 / 2) * (x u * x w) + (1 / 2) * ((sign u * x u) * (sign w * x w)) := by ring
  have hJ : (∑ u, ∑ w, ((1 + sign u * sign w) / 2) * x u * x w) =
      (∑ u, sign u * x u)^2 / 2 := by
    simp only [hpart, Finset.sum_add_distrib]
    have hfactor (y : Fin 14 → ℝ) : (∑ u, ∑ w, (1 / 2 : ℝ) * (y u * y w)) =
        (1 / 2) * (∑ u, ∑ w, y u * y w) := by simp only [Finset.mul_sum]
    rw [hfactor x, hfactor (fun u => sign u*x u), double_sum, double_sum, hx]
    ring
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
    _ = ∑ u, ∑ w, ((if u = w then (2 : ℝ) else 0) + (1 + sign u * sign w) / 2) * x u * x w := by
      simp_rw [← Finset.sum_mul, squared_adjacency]
    _ = _ := by
      simp only [add_mul, Finset.sum_add_distrib, hdiag, hJ, ← Finset.mul_sum, normSq]

private theorem sign_action (x : Fin 14 → ℝ) :
    (∑ u, sign u * action adj x u) = -3 * ∑ u, sign u * x u := by
  have hcol (v : Fin 14) : ∑ u, sign u * mat adj u v = (-3) * sign v := by
    have ht (u : Fin 14) : sign u * mat adj u v = (-sign v) * mat adj v u := by
      by_cases h : adj u v = true
      · simp [mat, h, ← symmetric u v, sign_edge u v h]
      · simp [mat, h, ← symmetric u v]
    simp only [ht, ← Finset.mul_sum]
    simp only [mat, Finset.sum_boole, regular, Nat.cast_ofNat]
    ring
  simp only [action, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [← mul_assoc, ← Finset.sum_mul, hcol]

private theorem heawood_upper (x : Fin 14 → ℝ) (hx : ∑ u, x u = 0) :
    quad adj x ≤ Real.sqrt 2 * normSq x := by
  let r := Real.sqrt 2
  let z : Fin 14 → ℝ := fun u => action adj x u - r*x u
  let S : ℝ := ∑ u, sign u*x u
  have hr : r^2 = 2 := Real.sq_sqrt (by norm_num)
  have hrp : 0 < r := Real.sqrt_pos.mpr (by norm_num)
  have hN : (∑ u, x u^2) = normSq x := rfl
  have hsum : (∑ u, sign u * z u) = -(3+r)*S := by
    have he (u : Fin 14) : sign u * z u = sign u * action adj x u - r*(sign u*x u) := by
      dsimp [z]
      ring
    simp only [he, Finset.sum_sub_distrib, ← Finset.mul_sum, sign_action, S]
    ring
  have hsq : (∑ u, z u ^ 2) = 4*normSq x - 2*r*quad adj x + S^2/2 := by
    have he (u : Fin 14) : z u ^ 2 = action adj x u ^ 2 - (2*r)*(x u*action adj x u) + r^2*x u^2 := by
      dsimp [z]
      ring
    simp only [he, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, squared_action x hx,
      cross_eq, hN, hr, S]
    ring
  have hC := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 14)) sign z
  simp only [hsum, sign_sq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat, mul_one, hsq, mul_pow, neg_sq] at hC
  have hAb : 7 ≤ (3+r)^2 := by nlinarith only [hr, hrp]
  have hAb' := mul_le_mul_of_nonneg_right hAb (sq_nonneg S)
  have hpos : 0 < 28*r := by positivity
  change quad adj x ≤ r * normSq x
  apply le_of_mul_le_mul_left _ hpos
  nlinarith only [hC, hAb', congrArg (fun t : ℝ => t * normSq x) hr]

private theorem laplacian (n d : ℕ) (adj : Fin n → Fin n → Bool) (x : Fin n → ℝ)
    (hsym : ∀ u v, adj u v = adj v u)
    (hreg : ∀ u, (Finset.univ.filter (fun v => adj u v = true)).card = d) :
    (d : ℝ) * normSq x - quad adj x =
      (1/2 : ℝ) * ∑ u, ∑ v, if adj u v = true then (x u - x v)^2 else 0 := by
  unfold normSq quad
  let A : Fin n → Fin n → ℝ := fun u v => if adj u v = true then 1 else 0
  have hrow (u : Fin n) : ∑ v, A u v = d := by simp only [A, Finset.sum_boole, hreg]
  have hcol (v : Fin n) : ∑ u, A u v = d := by simpa only [A, hsym v] using hrow v
  have hL (u v : Fin n) : (if adj u v = true then (x u - x v)^2 else 0) =
      x u^2 * A u v + x v^2 * A u v -
        2 * (if adj u v = true then x u*x v else 0) := by
    by_cases h : adj u v = true
    · simp [A, h]
      ring
    · simp [A, h]
  have h₁ : (∑ u : Fin n, ∑ v : Fin n, x u^2 * A u v) = (∑ u, x u^2) * d := by
    simp_rw [← Finset.mul_sum, hrow, ← Finset.sum_mul]
  have h₂ : (∑ u : Fin n, ∑ v : Fin n, x v^2 * A u v) = (∑ u, x u^2) * d := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hcol, ← Finset.sum_mul]
  simp only [hL, Finset.sum_sub_distrib, Finset.sum_add_distrib, h₁, h₂]
  simp only [← Finset.mul_sum]
  ring

theorem target_bound : target_pred 1.585786437626 := by
  refine ⟨adj, no_loops, symmetric, regular, ?_⟩
  intro x hx
  rw [← laplacian 14 3 adj x symmetric regular]
  have hr : Real.sqrt 2 ≤ 3 - 1.585786437626 := Real.sqrt_le_iff.mpr (by norm_num)
  have hN : 0 ≤ normSq x := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hh := mul_le_mul_of_nonneg_right hr hN
  have hK := heawood_upper x hx
  change 1.585786437626 * normSq x ≤ (3 : ℝ) * normSq x - quad adj x
  linarith only [hh, hK]

#print axioms target_bound

end SharpBounds
