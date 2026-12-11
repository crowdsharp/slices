import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.B23CapsetEllenbergGijswijt2756Bound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : B23CapsetEllenbergGijswijt2756Bound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ca/b23-capset-ellenberg-gijswijt-2756/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec: Ellenberg-Gijswijt (2017) cap set bound in `𝔽₃^n`.
    For every dimension `n ≥ 1` and every 3-AP-free subset `A ⊆ Fin n → ZMod 3`
    (`x + y + z = 0 → x = y`), `|A| ≤ C^n` (Ellenberg-Gijswijt proved `C = 2.755105`). -/
def B23CapsetEllenbergGijswijt2756Bound (C : ℝ) : Prop :=
  ∀ (n : ℕ) (A : Finset (Fin n → ZMod 3)), 1 ≤ n →
    (∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x + y + z = 0 → x = y) →
      (A.card : ℝ) ≤ C ^ n

section
/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/


/-!
# Multicolored sum-free families

A family of triples `(x i, y i, z i)` in an abelian group is multicolored sum-free if
`x i + y j + z k = 0` holds exactly when `i = j = k`.

## Main definitions

* `ArithmeticTriangleRemovalInVectorSpaces.IsMulticoloredSumFree x y z`: the family of triples
  `(x i, y i, z i)` is multicolored sum-free.

## Main statements

* `ArithmeticTriangleRemovalInVectorSpaces.IsMulticoloredSumFree.pi`: the coordinatewise power of a
  multicolored sum-free family, indexed by `κ → ι`, is multicolored sum-free.
* `ArithmeticTriangleRemovalInVectorSpaces.IsMulticoloredSumFree.map`: the image of a multicolored
  sum-free family under an injective additive map is multicolored sum-free.
* `ArithmeticTriangleRemovalInVectorSpaces.IsMulticoloredSumFree.comp`: a subfamily of a
  multicolored sum-free family is multicolored sum-free.
-/


namespace ArithmeticTriangleRemovalInVectorSpaces

variable {ι G H : Type*} [AddCommGroup G] [AddCommGroup H]

/-- A family of triples `(x i, y i, z i)` is multicolored sum-free if `x i + y j + z k = 0` holds
exactly when `i = j = k`. -/
def IsMulticoloredSumFree (x y z : ι → G) : Prop :=
  ∀ i j k, x i + y j + z k = 0 ↔ i = j ∧ j = k

namespace IsMulticoloredSumFree

variable {x y z : ι → G}

/-- The coordinatewise power of a multicolored sum-free family is multicolored sum-free. -/
lemma pi (h : IsMulticoloredSumFree x y z) (κ : Type*) :
    IsMulticoloredSumFree (fun (I : κ → ι) t ↦ x (I t)) (fun I t ↦ y (I t)) fun I t ↦ z (I t) := by
  intro I J K
  simp only [funext_iff, Pi.add_apply, Pi.zero_apply, h _ _ _]
  grind

/-- The image of a multicolored sum-free family under an injective additive map is multicolored
sum-free. -/
lemma map (h : IsMulticoloredSumFree x y z) (e : G →+ H) (he : Function.Injective e) :
    IsMulticoloredSumFree (e ∘ x) (e ∘ y) (e ∘ z) := by
  intro i j k
  rw [← h, Function.comp_apply, Function.comp_apply, Function.comp_apply, ← map_add, ← map_add,
    ← e.map_zero, he.eq_iff]

/-- A subfamily of a multicolored sum-free family, indexed through an injective map, is
multicolored sum-free. -/
lemma comp {κ : Type*} (h : IsMulticoloredSumFree x y z) {f : κ → ι} (hf : Function.Injective f) :
    IsMulticoloredSumFree (x ∘ f) (y ∘ f) (z ∘ f) := by
  intro i j k
  rw [Function.comp_apply, Function.comp_apply, Function.comp_apply, h, hf.eq_iff, hf.eq_iff]

end IsMulticoloredSumFree

end ArithmeticTriangleRemovalInVectorSpaces
end

section
/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/


/-!
# Monomials of low degree

The polynomial method bounds a multicolored sum-free family in `Fin d → ZMod p` by three times the
number of monomials in `d` variables of degree at most `(p - 1) * d / 3` in which each variable has
degree less than `p`. This file defines the set of their exponent vectors and bounds its size by a
Chernoff bound.

## Main definitions

* `ArithmeticTriangleRemovalInVectorSpaces.lowDegreeExponents p d`: the exponent vectors
  `α : Fin d → ℕ` with `α t < p` for each `t` and `3 * ∑ t, α t ≤ (p - 1) * d`.

## Main statements

* `ArithmeticTriangleRemovalInVectorSpaces.card_lowDegreeExponents_le`: for `0 < x ≤ 1`, there are
  at most `(x ^ (-(p - 1) / 3) * ∑ j ∈ range p, x ^ j) ^ d` such exponent vectors.
-/


open Finset

namespace ArithmeticTriangleRemovalInVectorSpaces

/-- The exponent vectors `α : Fin d → ℕ` of the monomials in `d` variables in which each variable
has degree less than `p` and whose degree is at most `(p - 1) * d / 3`. -/
def lowDegreeExponents (p d : ℕ) : Finset (Fin d → ℕ) :=
  {α ∈ Fintype.piFinset fun _ ↦ range p | 3 * ∑ t, α t ≤ (p - 1) * d}

/-- A Chernoff bound for the number of monomials of low degree: for `0 < x ≤ 1` there are at most
`(x ^ (-(p - 1) / 3) * ∑ j ∈ range p, x ^ j) ^ d` of them. -/
lemma card_lowDegreeExponents_le {p : ℕ} (hp : 1 ≤ p) (d : ℕ) {x : ℝ} (hx₀ : 0 < x)
    (hx₁ : x ≤ 1) :
    #(lowDegreeExponents p d) ≤ (x ^ (-((p : ℝ) - 1) / 3) * ∑ j ∈ range p, x ^ j) ^ d := by
  calc (#(lowDegreeExponents p d) : ℝ)
      = ∑ α ∈ lowDegreeExponents p d, 1 := by simp
    _ ≤ ∑ α ∈ lowDegreeExponents p d, x ^ ((∑ t, α t : ℕ) - ((p : ℝ) - 1) * d / 3) := by
      gcongr with α hα
      refine Real.one_le_rpow_of_pos_of_le_one_of_nonpos hx₀ hx₁ ?_
      obtain ⟨-, h⟩ := mem_filter.1 hα
      rw [← Nat.cast_le (α := ℝ)] at h
      push_cast [Nat.cast_sub hp] at h ⊢
      linarith
    _ ≤ ∑ α ∈ Fintype.piFinset fun _ : Fin d ↦ range p,
          x ^ ((∑ t, α t : ℕ) - ((p : ℝ) - 1) * d / 3) := by
      apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      intros
      positivity
    _ = x ^ (-(((p : ℝ) - 1) * d / 3)) * ∏ _t : Fin d, ∑ j ∈ range p, x ^ j := by
      rw [prod_univ_sum, mul_sum]
      congr with α
      rw [Real.rpow_sub hx₀, Real.rpow_natCast, ← prod_pow_eq_pow_sum, div_eq_mul_inv,
        Real.rpow_neg hx₀.le, mul_comm]
    _ = _ := by
      rw [prod_const, card_univ, Fintype.card_fin, mul_pow, ← Real.rpow_mul_natCast hx₀.le]
      ring_nf

end ArithmeticTriangleRemovalInVectorSpaces
end

section
/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/


/-!
# The slice rank of a diagonal tensor

A function `T : ι → ι → ι → F` has slice rank at most `r` if it is a sum of `r` products, each of
a function of one of the three variables and a function of the other two. This file proves Tao's
lemma: the diagonal function `fun i j k ↦ if i = j ∧ j = k then 1 else 0` has slice rank
`Fintype.card ι`. We only state the inequality that the polynomial method uses.

## Main statements

* `ArithmeticTriangleRemovalInVectorSpaces.exists_mem_finrank_le_card`: a subspace `W` of `ι → F`
  contains a vector with at least `finrank F W` nonzero coordinates.
* `ArithmeticTriangleRemovalInVectorSpaces.card_le_card_add_card_add_card`: if the diagonal
  function is a sum of `#A + #B + #C` such products, then `Fintype.card ι ≤ #A + #B + #C`.
-/


open Finset Matrix Module

namespace ArithmeticTriangleRemovalInVectorSpaces

variable {ι F : Type*} [Fintype ι] [Field F]

omit [Fintype ι] in
/-- A subspace `W` of `ι → F` with `#s < finrank F W` contains a nonzero vector that vanishes on
`s`. -/
private lemma exists_mem_ne_zero_forall_eq_zero_of_card_lt_finrank [Finite ι]
    (W : Submodule F (ι → F))
    {s : Finset ι} (hs : #s < finrank F W) : ∃ v ∈ W, v ≠ 0 ∧ ∀ i ∈ s, v i = 0 := by
  obtain ⟨⟨v, hvW⟩, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt
      (f := (LinearMap.funLeft F F ((↑) : s → ι)).comp W.subtype) (by simpa))
  refine ⟨v, hvW, by simpa using hv0, ?_⟩
  intro i hi
  simpa using congr_fun (LinearMap.mem_ker.1 hv) ⟨i, hi⟩

/-- A subspace `W` of `ι → F` contains a vector with at least `finrank F W` nonzero coordinates. -/
private lemma exists_mem_finrank_le_card [DecidableEq F] (W : Submodule F (ι → F)) :
    ∃ w ∈ W, finrank F W ≤ #{i | w i ≠ 0} := by
  classical
  obtain ⟨s, hs, hmax⟩ := exists_max_image
    ({s | ∃ w ∈ W, ({i | w i ≠ 0} : Finset ι) = s} : Finset (Finset ι)) card
    ⟨∅, by simpa using ⟨0, W.zero_mem, by simp⟩⟩
  obtain ⟨-, w, hw, rfl⟩ := mem_filter.1 hs
  refine ⟨w, hw, not_lt.1 ?_⟩
  intro hlt
  obtain ⟨v, hvW, hv0, hvs⟩ := exists_mem_ne_zero_forall_eq_zero_of_card_lt_finrank W hlt
  obtain ⟨i₀, hi₀⟩ : ∃ i, v i ≠ 0 := Function.ne_iff.1 hv0
  simp only [mem_filter, mem_univ, true_and] at hvs
  refine (hmax _ (mem_filter.2 ⟨mem_univ _, w + v, W.add_mem hw hvW, rfl⟩)).not_gt
    (card_lt_card ⟨?_, ?_⟩)
  · intro i hi
    simp_all
  · rw [not_subset]
    exact ⟨i₀, by simp [(by grind : w i₀ = 0), hi₀], by grind⟩

/-- For functions `f a : ι → F` indexed by `a ∈ A`, some `w : ι → F` orthogonal to all of them has
at least `Fintype.card ι - #A` nonzero coordinates. -/
private lemma exists_forall_sum_mul_eq_zero_card_le [DecidableEq F] {α : Type*} (A : Finset α)
    (f : α → ι → F) :
    ∃ w : ι → F, (∀ a ∈ A, ∑ i, w i * f a i = 0) ∧ Fintype.card ι ≤ #A + #{i | w i ≠ 0} := by
  let L : Matrix A ι F := of fun a i ↦ f a i
  obtain ⟨w, hw, hcard⟩ := exists_mem_finrank_le_card (LinearMap.ker L.mulVecLin)
  refine ⟨w, ?_, ?_⟩
  · intro a ha
    simpa [L, mulVec, dotProduct, mul_comm] using congr_fun (LinearMap.mem_ker.1 hw) ⟨a, ha⟩
  · have := L.rank_le_card_height
    rw [Matrix.rank, Fintype.card_coe] at this
    grind [L.mulVecLin.finrank_range_add_finrank_ker, finrank_fintype_fun_eq_card]

/-- If the diagonal function on `ι × ι × ι` is a sum of products of functions as in
`card_le_card_add_card_add_card`, and `w` is orthogonal to the functions `f a`, then `w` has at
most `#B + #C` nonzero coordinates: the diagonal matrix with diagonal `w` factors through
`B ⊕ C`. -/
private lemma card_filter_ne_zero_le_card_add_card [DecidableEq ι] [DecidableEq F] {α β γ : Type*}
    {A : Finset α} {B : Finset β} {C : Finset γ} (f : α → ι → F) (g : α → ι → ι → F)
    (f' : β → ι → F) (g' : β → ι → ι → F) (f'' : γ → ι → F) (g'' : γ → ι → ι → F)
    (h : ∀ i j k, (if i = j ∧ j = k then 1 else 0 : F) =
      ∑ a ∈ A, f a i * g a j k + ∑ b ∈ B, f' b j * g' b i k + ∑ c ∈ C, f'' c k * g'' c i j)
    {w : ι → F} (hw : ∀ a ∈ A, ∑ i, w i * f a i = 0) :
    #{i | w i ≠ 0} ≤ #B + #C := by
  let P : Matrix ι (B ⊕ C) F :=
    fun j x ↦ x.elim (fun b : B ↦ f' b j) fun c : C ↦ ∑ i, w i * g'' c i j
  let Q : Matrix (B ⊕ C) ι F :=
    fun x k ↦ x.elim (fun b : B ↦ ∑ i, w i * g' b i k) fun c : C ↦ f'' c k
  have hPQ : diagonal w = P * Q := by
    ext j k
    trans ∑ i, w i * (if i = j ∧ j = k then 1 else 0 : F)
    · by_cases hjk : j = k <;> simp [diagonal, hjk]
    rw [Matrix.mul_apply, Fintype.sum_sum_type]
    simp only [P, Q, Sum.elim_inl, Sum.elim_inr]
    rw [sum_coe_sort B fun b ↦ f' b j * ∑ i, w i * g' b i k,
      sum_coe_sort C fun c ↦ (∑ i, w i * g'' c i j) * f'' c k]
    simp_rw [h, mul_add, sum_add_distrib, mul_sum, sum_mul]
    rw [sum_comm, sum_eq_zero, zero_add, sum_comm, sum_comm (s := univ)]
    · congr 1 <;> congr with x <;> congr with i <;> ring
    · intro a ha
      simp_rw [← mul_assoc, ← sum_mul, hw a ha, zero_mul]
  rw [← Fintype.card_subtype, ← rank_diagonal, hPQ]
  grw [rank_mul_le_left, rank_le_card_width]
  simp

/-- **Tao's lemma** on the slice rank of a diagonal tensor. If the function
`fun i j k ↦ if i = j ∧ j = k then 1 else 0` on `ι × ι × ι` is a sum of `#A + #B + #C` products,
each of a function of one variable and a function of the other two, then `ι` has at most
`#A + #B + #C` elements. -/
lemma card_le_card_add_card_add_card [DecidableEq ι] {α β γ : Type*} {A : Finset α} {B : Finset β}
    {C : Finset γ} (f : α → ι → F) (g : α → ι → ι → F) (f' : β → ι → F) (g' : β → ι → ι → F)
    (f'' : γ → ι → F) (g'' : γ → ι → ι → F)
    (h : ∀ i j k, (if i = j ∧ j = k then 1 else 0 : F) =
      ∑ a ∈ A, f a i * g a j k + ∑ b ∈ B, f' b j * g' b i k + ∑ c ∈ C, f'' c k * g'' c i j) :
    Fintype.card ι ≤ #A + #B + #C := by
  classical
  obtain ⟨w, hw, hcard⟩ := exists_forall_sum_mul_eq_zero_card_le A f
  grw [hcard, card_filter_ne_zero_le_card_add_card f g f' g' f'' g'' h hw, add_assoc]

end ArithmeticTriangleRemovalInVectorSpaces
end

section
/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/


/-!
# The slice rank bound for multicolored sum-free families

The indicator function of `x + y + z = 0` on `(Fin d → ZMod p) ^ 3` is the product over the
coordinates `t` of `1 - (x t + y t + z t) ^ (p - 1)`, a polynomial of degree at most `(p - 1) * d`.
Each of its monomials has degree at most `(p - 1) * d / 3` in one of `x`, `y` and `z`, so the
function has slice rank at most `3 * #(lowDegreeExponents p d)`. On a multicolored sum-free family
it restricts to a diagonal function, and Tao's lemma bounds the size of the family. This is the
argument of Croot, Lev and Pach, Ellenberg and Gijswijt, and Blasiak, Church, Cohn, Grochow,
Naslund, Sawin and Umans, in the slice rank language of Tao.

## Main statements

* `ArithmeticTriangleRemovalInVectorSpaces.exists_ite_add_add_eq_zero_eq_sum`: the indicator
  function of `u + v + w = 0` on `ZMod p` is a polynomial of degree at most `p - 1`.
* `ArithmeticTriangleRemovalInVectorSpaces.exists_ite_eq_sum_slices`: the decomposition of the
  indicator function of `x + y + z = 0` into `3 * #(lowDegreeExponents p d)` slices.
* `ArithmeticTriangleRemovalInVectorSpaces.IsMulticoloredSumFree.card_le_three_mul_card`: a
  multicolored sum-free family in `Fin d → ZMod p` has at most `3 * #(lowDegreeExponents p d)`
  members.
-/


open Finset MvPolynomial

namespace ArithmeticTriangleRemovalInVectorSpaces

variable {p : ℕ} [Fact p.Prime]

/-- The indicator function of `u + v + w = 0` on `ZMod p` is a polynomial of degree at most
`p - 1`. -/
private lemma exists_ite_add_add_eq_zero_eq_sum :
    ∃ S : Finset (Fin 3 →₀ ℕ), ∃ κ : (Fin 3 →₀ ℕ) → ZMod p, (∀ e ∈ S, e 0 + e 1 + e 2 ≤ p - 1) ∧
      ∀ u v w : ZMod p,
        (if u + v + w = 0 then 1 else 0) = ∑ e ∈ S, κ e * (u ^ e 0 * v ^ e 1 * w ^ e 2) := by
  let P : MvPolynomial (Fin 3) (ZMod p) := 1 - (X 0 + X 1 + X 2) ^ (p - 1)
  refine ⟨P.support, fun e ↦ P.coeff e, ?_, ?_⟩
  · intro e he
    have hdeg := le_totalDegree he
    have hP : P.totalDegree ≤ p - 1 := by
      grw [totalDegree_sub, totalDegree_one, totalDegree_pow, totalDegree_add, totalDegree_add,
        totalDegree_X, totalDegree_X, totalDegree_X]
      simp
    rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_three] at hdeg
    grind
  · intro u v w
    have hP := eval_eq' ![u, v, w] P
    simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hP
    rw [← hP]
    simp only [P, map_sub, map_one, map_pow, map_add, eval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    by_cases h : u + v + w = 0
    · simp [h, zero_pow (Nat.sub_ne_zero_of_lt (Fact.out : p.Prime).one_lt)]
    · simp [h, ZMod.pow_card_sub_one_eq_one h]

/-- If the indicator function of `u + v + w = 0` on `ZMod p` is the polynomial with coefficients
`κ e` and exponent vectors `e ∈ S`, then the indicator function of `x + y + z = 0` on
`Fin d → ZMod p` is the product of these polynomials over the coordinates, expanded as a sum over
`σ : Fin d → Fin 3 →₀ ℕ`. -/
private lemma ite_eq_sum_prod {S : Finset (Fin 3 →₀ ℕ)} {κ : (Fin 3 →₀ ℕ) → ZMod p}
    (hf : ∀ u v w : ZMod p,
      (if u + v + w = 0 then 1 else 0) = ∑ e ∈ S, κ e * (u ^ e 0 * v ^ e 1 * w ^ e 2))
    {d : ℕ} (x y z : Fin d → ZMod p) :
    (if x + y + z = 0 then 1 else 0) = ∑ σ ∈ Fintype.piFinset fun _ ↦ S,
      ∏ t, κ (σ t) * (x t ^ σ t 0 * y t ^ σ t 1 * z t ^ σ t 2) := by
  rw [← prod_univ_sum (fun _ ↦ S) fun t e ↦ κ e * (x t ^ e 0 * y t ^ e 1 * z t ^ e 2)]
  simp_rw [← hf]
  rw [prod_boole]
  simp [funext_iff]

omit [Fact p.Prime] in
/-- If every `σ t` is the exponent vector of a monomial of degree at most `p - 1`, then the
degrees of the monomial `∏ t, x t ^ σ t 0 * y t ^ σ t 1 * z t ^ σ t 2` in `x`, `y` and `z` add up
to at most `(p - 1) * d`. -/
private lemma sum_add_sum_add_sum_le {S : Finset (Fin 3 →₀ ℕ)}
    (hS : ∀ e ∈ S, e 0 + e 1 + e 2 ≤ p - 1)
    {d : ℕ} {σ : Fin d → Fin 3 →₀ ℕ} (hσ : σ ∈ Fintype.piFinset fun _ ↦ S) :
    ∑ t, σ t 0 + ∑ t, σ t 1 + ∑ t, σ t 2 ≤ (p - 1) * d := by
  rw [← sum_add_distrib, ← sum_add_distrib]
  trans ∑ _t : Fin d, (p - 1)
  · apply sum_le_sum
    intro t _
    exact hS _ (Fintype.mem_piFinset.1 hσ t)
  · simp [mul_comm]

/-- If every `σ t` is the exponent vector of a monomial of degree at most `p - 1` and the degree
`∑ t, σ t s` in the `s`-th variable is at most `(p - 1) * d / 3`, then `fun t ↦ σ t s` is in
`lowDegreeExponents p d`. -/
private lemma mem_lowDegreeExponents_of_three_mul_sum_le {S : Finset (Fin 3 →₀ ℕ)}
    (hS : ∀ e ∈ S, e 0 + e 1 + e 2 ≤ p - 1) {d : ℕ} {σ : Fin d → Fin 3 →₀ ℕ}
    (hσ : σ ∈ Fintype.piFinset fun _ ↦ S) {s : Fin 3} (hs : 3 * ∑ t, σ t s ≤ (p - 1) * d) :
    (fun t ↦ σ t s) ∈ lowDegreeExponents p d := by
  refine mem_filter.2 ⟨Fintype.mem_piFinset.2 ?_, hs⟩
  intro t
  have := hS _ (Fintype.mem_piFinset.1 hσ t)
  fin_cases s <;> grind [(Fact.out : p.Prime).one_lt]

omit [Fact p.Prime] in
/-- Grouping a sum according to a map into a finite set. -/
private lemma sum_mul_eq_sum_mul_sum {κ α R : Type*} [CommSemiring R] [DecidableEq α] {s : Finset κ}
    {A : Finset α} (a : κ → α) (ha : ∀ σ ∈ s, a σ ∈ A) (u : α → R) (v : κ → R) :
    ∑ σ ∈ s, u (a σ) * v σ = ∑ α ∈ A, u α * ∑ σ ∈ s with a σ = α, v σ := by
  rw [← sum_fiberwise_of_maps_to ha]
  congr with α
  rw [mul_sum, sum_filter, sum_filter]
  congr with σ
  grind

variable (p) in
/-- The indicator function of `x + y + z = 0` on `(Fin d → ZMod p) ^ 3` is a sum of
`3 * #(lowDegreeExponents p d)` slices: products of a monomial `x ^ α`, `y ^ β` or `z ^ γ` of low
degree and a function of the other two variables. -/
private lemma exists_ite_eq_sum_slices (d : ℕ) :
    ∃ F G H : (Fin d → ℕ) → (Fin d → ZMod p) → (Fin d → ZMod p) → ZMod p,
      ∀ x y z : Fin d → ZMod p, (if x + y + z = 0 then 1 else 0) =
        ∑ α ∈ lowDegreeExponents p d, (∏ t, x t ^ α t) * F α y z +
        ∑ β ∈ lowDegreeExponents p d, (∏ t, y t ^ β t) * G β x z +
        ∑ γ ∈ lowDegreeExponents p d, (∏ t, z t ^ γ t) * H γ x y := by
  classical
  obtain ⟨S, κ, hS, hf⟩ := exists_ite_add_add_eq_zero_eq_sum (p := p)
  let P := Fintype.piFinset fun _ : Fin d ↦ S
  let a (σ : Fin d → Fin 3 →₀ ℕ) (s : Fin 3) : Fin d → ℕ := fun t ↦ σ t s
  let low (σ : Fin d → Fin 3 →₀ ℕ) (s : Fin 3) : Prop := 3 * ∑ t, a σ s t ≤ (p - 1) * d
  refine ⟨fun α y z ↦ ∑ σ ∈ (P.filter (low · 0)).filter (a · 0 = α),
      ∏ t, κ (σ t) * (y t ^ σ t 1 * z t ^ σ t 2),
    fun β x z ↦ ∑ σ ∈ ((P.filter (¬low · 0)).filter (low · 1)).filter (a · 1 = β),
      ∏ t, κ (σ t) * (x t ^ σ t 0 * z t ^ σ t 2),
    fun γ x y ↦ ∑ σ ∈ ((P.filter (¬low · 0)).filter (¬low · 1)).filter (a · 2 = γ),
      ∏ t, κ (σ t) * (x t ^ σ t 0 * y t ^ σ t 1), ?_⟩
  intro x y z
  rw [ite_eq_sum_prod hf, ← sum_filter_add_sum_filter_not P (low · 0),
    ← sum_filter_add_sum_filter_not (P.filter (¬low · 0)) (low · 1), add_assoc,
    ← sum_mul_eq_sum_mul_sum (s := P.filter (low · 0)) (a · 0) ?_,
    ← sum_mul_eq_sum_mul_sum (s := (P.filter (¬low · 0)).filter (low · 1)) (a · 1) ?_,
    ← sum_mul_eq_sum_mul_sum (s := (P.filter (¬low · 0)).filter (¬low · 1)) (a · 2) ?_]
  · simp [a, ← prod_mul_distrib, mul_assoc, mul_comm, mul_left_comm]
  · intro σ hσ
    simp only [mem_filter, low, a] at hσ
    obtain ⟨⟨hσP, hσ₀⟩, hσ₁⟩ := hσ
    exact mem_lowDegreeExponents_of_three_mul_sum_le hS hσP
      (by grind [sum_add_sum_add_sum_le hS hσP])
  · intro σ hσ
    simp only [mem_filter] at hσ
    obtain ⟨⟨hσP, -⟩, hσ₁⟩ := hσ
    exact mem_lowDegreeExponents_of_three_mul_sum_le hS hσP hσ₁
  · intro σ hσ
    obtain ⟨hσP, hσ₀⟩ := mem_filter.1 hσ
    exact mem_lowDegreeExponents_of_three_mul_sum_le hS hσP hσ₀

/-- **The slice rank bound** for multicolored sum-free families: a multicolored sum-free family in
`Fin d → ZMod p` has at most `3 * #(lowDegreeExponents p d)` members. -/
lemma IsMulticoloredSumFree.card_le_three_mul_card {ι : Type*} [Fintype ι] {d : ℕ}
    {x y z : ι → Fin d → ZMod p} (h : IsMulticoloredSumFree x y z) :
    Fintype.card ι ≤ 3 * #(lowDegreeExponents p d) := by
  classical
  obtain ⟨F, G, H, hT⟩ := exists_ite_eq_sum_slices p d
  grw [card_le_card_add_card_add_card (A := lowDegreeExponents p d) (B := lowDegreeExponents p d)
    (C := lowDegreeExponents p d) (fun α i ↦ ∏ t, x i t ^ α t) (fun α j k ↦ F α (y j) (z k))
    (fun β j ↦ ∏ t, y j t ^ β t) (fun β i k ↦ G β (x i) (z k)) (fun γ k ↦ ∏ t, z k t ^ γ t)
    (fun γ i j ↦ H γ (x i) (y j)) ?_]
  · grind
  · intro i j k
    rw [← hT]
    simp [h i j k]

end ArithmeticTriangleRemovalInVectorSpaces
end

section
/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/


/-!
# The Kleinberg–Sawin–Speyer bound

A multicolored sum-free family in a finite vector space `G` over `ZMod p` has at most
`#G ^ (1 - c p)` members. The slice rank bound and the Chernoff bound give this up to a factor `3`,
and the bound for the coordinatewise powers of the family removes the factor, as in Kleinberg,
Sawin and Speyer.

## Main statements

* `ArithmeticTriangleRemovalInVectorSpaces.IsMulticoloredSumFree.card_le_three_mul_pow`: the bound
  `3 * (t ^ (-(p - 1) / 3) * ∑ j ∈ range p, t ^ j) ^ finrank (ZMod p) G` for `0 < t ≤ 1`.
* `ArithmeticTriangleRemovalInVectorSpaces.IsMulticoloredSumFree.card_le_pow`: the same bound
  without the factor `3`, for `0 < t < 1`.
* `ArithmeticTriangleRemovalInVectorSpaces.IsMulticoloredSumFree.card_le_card_rpow`: the bound
  `#G ^ (1 - c p)`.
-/


open Finset Module

namespace ArithmeticTriangleRemovalInVectorSpaces

/-- If `a ^ k ≤ M * b ^ k` for every `k` and `b > 0`, then `a ≤ b`. -/
lemma le_of_forall_pow_le_mul_pow {a b M : ℝ} (hb : 0 < b) (h : ∀ k : ℕ, a ^ k ≤ M * b ^ k) :
    a ≤ b := by
  by_contra! hba
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt M ((one_lt_div hb).2 hba)
  rw [div_pow, lt_div_iff₀ (by positivity)] at hk
  linarith [h k]

variable {p : ℕ} [Fact p.Prime] {G ι : Type*} [AddCommGroup G] [Module (ZMod p) G] [Fintype ι]
  {x y z : ι → G}

/-- A multicolored sum-free family in a finite vector space `G` over `ZMod p` has at most
`3 * (t ^ (-(p - 1) / 3) * ∑ j ∈ range p, t ^ j) ^ finrank (ZMod p) G` members, for `0 < t ≤ 1`. -/
private lemma IsMulticoloredSumFree.card_le_three_mul_pow [Finite G]
    (h : IsMulticoloredSumFree x y z) {t : ℝ} (ht₀ : 0 < t) (ht₁ : t ≤ 1) :
    Fintype.card ι ≤
      3 * (t ^ (-((p : ℝ) - 1) / 3) * ∑ j ∈ range p, t ^ j) ^ finrank (ZMod p) G := by
  let e := (Module.finBasis (ZMod p) G).equivFun
  grw [← card_lowDegreeExponents_le (Fact.out : p.Prime).one_lt.le _ ht₀ ht₁]
  exact_mod_cast (h.map e.toLinearMap.toAddMonoidHom e.injective).card_le_three_mul_card

/-- The tensor power trick removes the factor `3` of `card_le_three_mul_pow`: a multicolored
sum-free family in a finite vector space `G` over `ZMod p` has at most
`(t ^ (-(p - 1) / 3) * ∑ j ∈ range p, t ^ j) ^ finrank (ZMod p) G` members, for `0 < t < 1`. -/
private lemma IsMulticoloredSumFree.card_le_pow [Finite G] (h : IsMulticoloredSumFree x y z) {t : ℝ}
    (ht₀ : 0 < t) (ht₁ : t < 1) :
    Fintype.card ι ≤ (t ^ (-((p : ℝ) - 1) / 3) * ∑ j ∈ range p, t ^ j) ^ finrank (ZMod p) G := by
  refine le_of_forall_pow_le_mul_pow (M := 3) (pow_pos ?_ _) ?_
  · have hsum : 0 < ∑ j ∈ range p, t ^ j := by
      apply sum_pos (fun j _ => pow_pos ht₀ j)
      exact nonempty_range_iff.mpr (Fact.out : p.Prime).ne_zero
    exact mul_pos (Real.rpow_pos_of_pos ht₀ _) hsum
  · intro k
    have := (h.pi (Fin k)).card_le_three_mul_pow (p := p) ht₀ ht₁.le
    rw [finrank_pi_fintype, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, pow_mul',
      Fintype.card_fun, Fintype.card_fin] at this
    exact_mod_cast this

end ArithmeticTriangleRemovalInVectorSpaces
end

theorem target_bound : B23CapsetEllenbergGijswijt2756Bound (2755104614/1000000000) := by
  classical
  intro n A _ hfree
  let x (a : (A : Set (Fin n → ZMod 3))) : Fin n → ZMod 3 := a.1
  have hx : ArithmeticTriangleRemovalInVectorSpaces.IsMulticoloredSumFree x x x := by
    intro a b c
    constructor
    · intro h
      have hab : x a = x b := hfree _ a.2 _ b.2 _ c.2 h
      have h' : x b + x c + x a = 0 := by
        calc
          _ = x a + x b + x c := by abel
          _ = _ := h
      have hbc : x b = x c := hfree _ b.2 _ c.2 _ a.2 h'
      exact ⟨Subtype.ext hab, Subtype.ext hbc⟩
    · rintro ⟨rfl, rfl⟩
      funext i
      change x a i + x a i + x a i = (0 : ZMod 3)
      calc
        _ = 3 * x a i := by ring
        _ = 0 := by rw [show (3 : ZMod 3) = 0 by decide, zero_mul]
  let t : ℝ := 59307 / 100000
  have ht₀ : 0 < t := by norm_num [t]
  have ht₁ : t < 1 := by norm_num [t]
  have h := hx.card_le_pow (p := 3) ht₀ ht₁
  have hdim : Module.finrank (ZMod 3) (Fin n → ZMod 3) = n := by
    simp only [Module.finrank_pi_fintype, Module.finrank_self, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_one]
  have hcard : Fintype.card (A : Set (Fin n → ZMod 3)) = A.card := Fintype.card_coe A
  rw [hdim, hcard] at h
  have hb : t ^ (-((3 : ℝ) - 1) / 3) * (∑ j ∈ Finset.range 3, t ^ j) ≤
      (2755104614 / 1000000000 : ℝ) := by
    have hsum : (∑ j ∈ Finset.range 3, t ^ j) = 1 + t + t ^ 2 := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, zero_add]
    have hc : (t ^ (-((3 : ℝ) - 1) / 3)) ^ (3 : ℕ) = (t ^ (2 : ℕ))⁻¹ := by
      rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul ht₀.le,
        show (-((3 : ℝ) - 1) / 3) * (↑(3 : ℕ) : ℝ) = -(↑(2 : ℕ) : ℝ) by norm_num,
        Real.rpow_neg ht₀.le, Real.rpow_natCast]
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (3 : ℕ) ≠ 0)).mp
    rw [mul_pow, hc, hsum]
    norm_num [t]
  exact h.trans (pow_le_pow_left₀ (by positivity) hb _)

end SharpBounds

#print axioms SharpBounds.target_bound
