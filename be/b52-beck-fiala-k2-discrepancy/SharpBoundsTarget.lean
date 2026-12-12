import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
/-
Adapted from Juan Pablo Traverso Gianini's BeckFialaMatrix.Basic (Apache-2.0).
The two-incidence proof preserves rows with two or more floating entries whenever a row has at least three.
-/
open Finset

namespace BeckFialaMatrix

variable {m N : ℕ}

/-- The set of *floating* coordinates of `x`: those strictly between `0` and `1`. -/
def floatingCoordinates (x : Fin N → ℚ) : Finset (Fin N) :=
  univ.filter (fun i => 0 < x i ∧ x i < 1)

/-- The *floating degree* of row `j`: the number of floating coordinates in that row. -/
def floatingDegree (A : Fin m → Fin N → ℤ) (x : Fin N → ℚ) (j : Fin m) : ℕ :=
  ((floatingCoordinates x).filter (fun i => A j i = 1)).card

lemma mem_floatingCoordinates {x : Fin N → ℚ} {i : Fin N} :
    i ∈ floatingCoordinates x ↔ 0 < x i ∧ x i < 1 := by
  simp [floatingCoordinates]

/-- A coordinate that is not floating and lies in `[0,1]` is `0` or `1`. -/
lemma eq_zero_or_one_of_not_floating {x : Fin N → ℚ} {i : Fin N}
    (hx : 0 ≤ x i ∧ x i ≤ 1) (h : i ∉ floatingCoordinates x) : x i = 0 ∨ x i = 1 := by
  rw [mem_floatingCoordinates] at h
  push Not at h
  rcases lt_or_eq_of_le hx.1 with h0 | h0
  · exact Or.inr (le_antisymm hx.2 (h h0))
  · exact Or.inl h0.symm

lemma exists_null_vector (A : Fin m → Fin N → ℤ) (F : Finset (Fin N)) (T : Finset (Fin m))
    (hcard : T.card < F.card) :
    ∃ v : Fin N → ℚ, (∀ i ∉ F, v i = 0) ∧ (∃ i ∈ F, v i ≠ 0) ∧
      ∀ j ∈ T, ∑ i, (A j i : ℚ) * v i = 0 := by
  classical
  -- the linear map `ℚ^F → ℚ^T` given by the tight rows of `A`
  let L : ({i // i ∈ F} → ℚ) →ₗ[ℚ] ({j // j ∈ T} → ℚ) :=
    { toFun := fun w j => ∑ i : {i // i ∈ F}, (A j.1 i.1 : ℚ) * w i
      map_add' := by
        intro w1 w2; funext j
        simp only [Pi.add_apply, mul_add]
        rw [Finset.sum_add_distrib]
      map_smul' := by
        intro c w; funext j
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl (fun i _ => by ring) }
  -- since `#T < #F`, `L` cannot be injective
  have hninj : ¬ Function.Injective L := by
    intro hinj
    have h1 := LinearMap.finrank_le_finrank_of_injective (f := L) hinj
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card] at h1
    simp only [Fintype.card_coe] at h1
    omega
  obtain ⟨w1, w2, hEq, hne⟩ := Function.not_injective_iff.mp hninj
  refine ⟨fun i => if h : i ∈ F then (w1 - w2) ⟨i, h⟩ else 0, ?_, ?_, ?_⟩
  · intro i hi; simp [hi]
  · have hwne : w1 - w2 ≠ 0 := sub_ne_zero.mpr hne
    obtain ⟨i0, hi0⟩ := Function.ne_iff.mp hwne
    exact ⟨i0.1, i0.2, by simpa using hi0⟩
  · intro j hj
    have hw0 : L (w1 - w2) = 0 := by rw [map_sub, hEq, sub_self]
    have hzero := congrFun hw0 ⟨j, hj⟩
    simp only [L, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at hzero
    calc ∑ i, (A j i : ℚ) * (if h : i ∈ F then (w1 - w2) ⟨i, h⟩ else 0)
        = ∑ i ∈ F, (A j i : ℚ) * (if h : i ∈ F then (w1 - w2) ⟨i, h⟩ else 0) :=
          (Finset.sum_subset (Finset.subset_univ F) (by intro i _ hi; simp [hi])).symm
      _ = ∑ i ∈ F.attach, (A j i.1 : ℚ) * (w1 - w2) i := by
          rw [← Finset.sum_attach F
            (fun i => (A j i : ℚ) * (if h : i ∈ F then (w1 - w2) ⟨i, h⟩ else 0))]
          exact Finset.sum_congr rfl (fun i _ => by simp [i.2])
      _ = 0 := hzero

/-- Walking along a direction `v` supported on the floating set until a coordinate hits
`0` or `1`. -/
lemma exists_step_along (x : Fin N → ℚ) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1)
    (F : Finset (Fin N)) (hF : ∀ i ∈ F, 0 < x i ∧ x i < 1)
    (v : Fin N → ℚ) (hv0 : ∀ i ∉ F, v i = 0) (i0 : Fin N) (hi0 : i0 ∈ F) (hvi0 : v i0 ≠ 0) :
    ∃ s : ℚ, 0 < s ∧ (∀ i, 0 ≤ x i + s * v i ∧ x i + s * v i ≤ 1) ∧
      ∃ i ∈ F, x i + s * v i = 0 ∨ x i + s * v i = 1 := by
  classical
  set G := F.filter (fun i => v i ≠ 0) with hG
  have hGne : G.Nonempty := ⟨i0, by simp [hG, hi0, hvi0]⟩
  set b : Fin N → ℚ := fun i => if 0 < v i then (1 - x i) / v i else (-x i) / v i with hb
  set s := G.inf' hGne b with hsdef
  have hmemG : ∀ i ∈ G, i ∈ F ∧ v i ≠ 0 := by
    intro i hi; simpa [hG] using mem_filter.mp hi
  have hbpos : ∀ i ∈ G, 0 < b i := by
    intro i hi
    obtain ⟨hiF, hvne⟩ := hmemG i hi
    obtain ⟨h0, h1⟩ := hF i hiF
    by_cases hv : 0 < v i
    · simp only [hb, ite_eq_left hv]
      exact div_pos (by linarith) hv
    · have hvneg : v i < 0 := lt_of_le_of_ne (not_lt.mp hv) hvne
      simp only [hb, ite_eq_right hv]
      exact div_pos_of_neg_of_neg (by linarith) hvneg
  have hs : 0 < s := (Finset.lt_inf'_iff hGne).mpr hbpos
  have hsle : ∀ i ∈ G, s ≤ b i := fun i hi => Finset.inf'_le b hi
  have hrange : ∀ i, 0 ≤ x i + s * v i ∧ x i + s * v i ≤ 1 := by
    intro i
    by_cases hvz : v i = 0
    · simpa only [hvz, mul_zero, add_zero] using hx i
    · have hiF : i ∈ F := by by_contra h; exact hvz (hv0 i h)
      have hiG : i ∈ G := by simp [hG, hiF, hvz]
      obtain ⟨h0, h1⟩ := hF i hiF
      have hle := hsle i hiG
      by_cases hv : 0 < v i
      · simp only [hb, ite_eq_left hv] at hle
        have : s * v i ≤ 1 - x i := (le_div_iff₀ hv).mp hle
        have hpos : 0 < s * v i := mul_pos hs hv
        constructor <;> linarith
      · have hvneg : v i < 0 := lt_of_le_of_ne (not_lt.mp hv) hvz
        simp only [hb, ite_eq_right hv] at hle
        have : -x i ≤ s * v i := (le_div_iff_of_neg hvneg).mp hle
        have hneg : s * v i < 0 := mul_neg_of_pos_of_neg hs hvneg
        constructor <;> linarith
  obtain ⟨i1, hi1G, hi1eq⟩ := Finset.exists_mem_eq_inf' hGne b
  obtain ⟨hi1F, hi1v⟩ := hmemG i1 hi1G
  refine ⟨s, hs, hrange, i1, hi1F, ?_⟩
  by_cases hv : 0 < v i1
  · right
    rw [hsdef, hi1eq]
    simp only [hb, ite_eq_left hv]
    field_simp
    ring
  · left
    rw [hsdef, hi1eq]
    simp only [hb, ite_eq_right hv]
    field_simp
    ring

/-- One rounding step: if some row is tight, we can strictly decrease the number of floating
coordinates while keeping the frozen coordinates and all tight-row sums fixed. -/

private theorem sparse_count (A : Fin m → Fin N → ℤ)
    (hdeg : ∀ i, (univ.filter (fun j => A j i = 1)).card ≤ 2)
    (x : Fin N → ℚ) (j₀ : Fin m) (hj₀ : 2 < floatingDegree A x j₀) :
    (univ.filter (fun j => 1 < floatingDegree A x j)).card < (floatingCoordinates x).card := by
  classical
  let F := floatingCoordinates x
  let T := univ.filter (fun j => 1 < floatingDegree A x j)
  have hT {j} (hj : j ∈ T) : 1 < floatingDegree A x j := (Finset.mem_filter.mp hj).2
  have hj₀T : j₀ ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
  have hsum : ∑ j ∈ T, floatingDegree A x j = ∑ i ∈ F, (T.filter (fun j => A j i = 1)).card := by
    simp only [floatingDegree, Finset.card_filter, F]
    exact Finset.sum_comm
  have hcol (i) : (T.filter (fun j => A j i = 1)).card ≤ 2 :=
    (Finset.card_le_card (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)).trans (hdeg i)
  have hcard : T.card * 2 < F.card * 2 := by
    calc
      _ = ∑ _j ∈ T, (2 : ℕ) := by rw [Finset.sum_const, smul_eq_mul]
      _ < ∑ j ∈ T, floatingDegree A x j :=
        Finset.sum_lt_sum (fun j hj => by have := hT hj; omega) ⟨j₀, hj₀T, hj₀⟩
      _ = ∑ i ∈ F, (T.filter (fun j => A j i = 1)).card := hsum
      _ ≤ ∑ _i ∈ F, (2 : ℕ) := Finset.sum_le_sum (fun i _ => hcol i)
      _ = _ := by rw [Finset.sum_const, smul_eq_mul]
  change T.card < F.card
  omega
private theorem sparse_step (A : Fin m → Fin N → ℤ)
    (hdeg : ∀ i, (univ.filter (fun j => A j i = 1)).card ≤ 2)
    (x : Fin N → ℚ) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1)
    (j0 : Fin m) (hj0 : 2 < floatingDegree A x j0) :
    ∃ x' : Fin N → ℚ, (∀ i, 0 ≤ x' i ∧ x' i ≤ 1) ∧
      (∀ i ∉ floatingCoordinates x, x' i = x i) ∧
      (floatingCoordinates x').card < (floatingCoordinates x).card ∧
      (∀ j, 1 < floatingDegree A x j → ∑ i, (A j i : ℚ) * x' i = ∑ i, (A j i : ℚ) * x i) := by
  classical
  set F := floatingCoordinates x with hFdef
  set T := univ.filter (fun j => 1 < floatingDegree A x j) with hTdef
  have hcard : T.card < F.card := sparse_count A hdeg x j0 hj0
  obtain ⟨v, hv0, ⟨i0, hi0F, hvi0⟩, hvnull⟩ := exists_null_vector A F T hcard
  have hFmem : ∀ i ∈ F, 0 < x i ∧ x i < 1 := fun i hi => mem_floatingCoordinates.mp hi
  obtain ⟨s, hs, hrange, i1, hi1F, hi1⟩ :=
    exists_step_along x hx F hFmem v hv0 i0 hi0F hvi0
  refine ⟨fun i => x i + s * v i, hrange, ?_, ?_, ?_⟩
  · intro i hi
    simp only [hv0 i hi, mul_zero, add_zero]
  · have hsub : floatingCoordinates (fun i => x i + s * v i) ⊆ F := by
      intro i hi
      by_contra hiF
      rw [mem_floatingCoordinates] at hi
      simp only [hv0 i hiF, mul_zero, add_zero] at hi
      exact hiF (mem_floatingCoordinates.mpr hi)
    have hi1not : i1 ∉ floatingCoordinates (fun i => x i + s * v i) := by
      rw [mem_floatingCoordinates]
      rcases hi1 with h | h <;> simp [h]
    exact Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsub).mpr ⟨i1, hi1F, hi1not⟩)
  · intro j hj
    have hjT : j ∈ T := by simp [hTdef, hj]
    have := hvnull j hjT
    calc ∑ i, (A j i : ℚ) * (x i + s * v i)
        = (∑ i, (A j i : ℚ) * x i) + s * ∑ i, (A j i : ℚ) * v i := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl (fun i _ => by ring)
      _ = ∑ i, (A j i : ℚ) * x i := by rw [this]; ring

/-- If every row is slack, rounding all floating coordinates down already works. -/

private theorem sparse_row (A : Fin m → Fin N → ℤ)
    (hA : ∀ j i, A j i = 0 ∨ A j i = 1) (x : Fin N → ℚ)
    (y : Fin N → ℤ) (hagree : ∀ i ∉ floatingCoordinates x, (y i : ℚ) = x i)
    (j : Fin m) (d : ℚ)
    (hterm : ∀ i ∈ floatingCoordinates x, |(y i : ℚ) - x i| ≤ d) :
    |∑ i, (A j i : ℚ) * ((y i : ℚ) - x i)| ≤ (floatingDegree A x j : ℚ) * d := by
  classical
  let S := (floatingCoordinates x).filter (fun i => A j i = 1)
  have hsum : ∑ i, (A j i : ℚ) * ((y i : ℚ) - x i) = ∑ i ∈ S, ((y i : ℚ) - x i) := by
    rw [← Finset.sum_subset (Finset.subset_univ S)]
    · refine Finset.sum_congr rfl (fun i hi => ?_)
      rw [(Finset.mem_filter.mp hi).2]
      simp only [Int.cast_one, one_mul]
    · intro i _ hi
      by_cases hfl : i ∈ floatingCoordinates x
      · have ha : A j i ≠ 1 := fun he => hi (Finset.mem_filter.mpr ⟨hfl, he⟩)
        simp only [(hA j i).resolve_right ha, Int.cast_zero, zero_mul]
      · simp only [hagree i hfl, sub_self, mul_zero]
  rw [hsum]
  calc
    _ ≤ ∑ i ∈ S, |(y i : ℚ) - x i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ S, d := Finset.sum_le_sum (fun i hi => hterm i (Finset.mem_filter.mp hi).1)
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; rfl

theorem sparse_round (A : Fin m → Fin N → ℤ) (hA : ∀ j i, A j i = 0 ∨ A j i = 1)
    (hdeg : ∀ i, (univ.filter (fun j => A j i = 1)).card ≤ 2)
    (x : Fin N → ℚ) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) :
    ∃ y : Fin N → ℤ, (∀ i, y i = 0 ∨ y i = 1) ∧
      (∀ i ∉ floatingCoordinates x, (y i : ℚ) = x i) ∧
      ∀ j, |∑ i, (A j i : ℚ) * ((y i : ℚ) - x i)| ≤ 1 := by
  classical
  generalize hk : (floatingCoordinates x).card = k
  induction k using Nat.strong_induction_on generalizing x with
  | ind k ih =>
    by_cases hall : ∀ j, floatingDegree A x j ≤ 2
    · let y : Fin N → ℤ := fun i => if x i ≤ 1 / 2 then 0 else 1
      have hy (i) : y i = 0 ∨ y i = 1 := by unfold y; split <;> simp
      have haf (i) (hi : i ∉ floatingCoordinates x) : (y i : ℚ) = x i := by
        rcases eq_zero_or_one_of_not_floating (hx i) hi with h | h <;> norm_num [y,h]
      have hterm (i) : |(y i : ℚ) - x i| ≤ 1 / 2 := by
        obtain ⟨h0,h1⟩ := hx i
        unfold y
        split <;> push_cast <;> rw [abs_le] <;> constructor <;> linarith
      refine ⟨y, hy, haf, fun j => ?_⟩
      have hcard : (floatingDegree A x j : ℚ) ≤ 2 := by exact_mod_cast hall j
      exact (sparse_row A hA x y haf j (1 / 2) (fun i _ => hterm i)).trans (by linarith)
    · push Not at hall
      obtain ⟨j₀, hj₀⟩ := hall
      obtain ⟨x', hx', hfix, hlt, htight⟩ := sparse_step A hdeg x hx j₀ hj₀
      obtain ⟨y, hy, hagree', hbound⟩ :=
        ih (floatingCoordinates x').card (hk ▸ hlt) x' hx' rfl
      have hagree (i) (hi : i ∉ floatingCoordinates x) : (y i : ℚ) = x i := by
        have he := hfix i hi
        exact (hagree' i (by simpa only [mem_floatingCoordinates, he] using hi)).trans he
      refine ⟨y, hy, hagree, fun j => ?_⟩
      by_cases hs : floatingDegree A x j ≤ 1
      · have hterm (i) (_ : i ∈ floatingCoordinates x) : |(y i : ℚ) - x i| ≤ 1 := by
          obtain ⟨h0,h1⟩ := hx i
          rcases hy i with h | h <;> rw [h] <;> push_cast <;>
            rw [abs_le] <;> constructor <;> linarith
        have hcard : (floatingDegree A x j : ℚ) ≤ 1 := by exact_mod_cast hs
        exact (sparse_row A hA x y hagree j 1 hterm).trans (by simpa only [mul_one] using hcard)
      · have hsum (z : Fin N → ℚ) : ∑ i, (A j i : ℚ) * ((y i : ℚ) - z i) =
            (∑ i, (A j i : ℚ) * (y i : ℚ)) - ∑ i, (A j i : ℚ) * z i := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl (fun i _ => by ring)
        rw [hsum, ← htight j (by omega), ← hsum]
        exact hbound j

end BeckFialaMatrix

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under be/b52-beck-fiala-k2-discrepancy/ (exclude .lake/) -/


open Classical

namespace SharpBounds

/-- Airtight Mathlib-bound spec for Beck–Fiala Discrepancy of 2-Sparse Set Systems:
    if every element belongs to at most 2 sets, there exists a `±1` coloring with discrepancy `≤ C` (exact `2`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ (n m : ℕ) (A : Fin m → Finset (Fin n)),
    (∀ j : Fin n, (Finset.univ.filter (fun i : Fin m => j ∈ A i)).card ≤ 2) →
    ∃ χ : Fin n → ℤ, (∀ j, χ j = 1 ∨ χ j = -1) ∧
      ∀ i : Fin m, |(∑ j ∈ A i, χ j : ℝ)| ≤ C

theorem target_bound : target_pred (2) := by
  intro n m A hdegree
  classical
  let M (i : Fin m) (j : Fin n) : ℤ := if j ∈ A i then 1 else 0
  have hM (i : Fin m) (j : Fin n) : M i j = 0 ∨ M i j = 1 := by
    unfold M
    split <;> simp
  have hdeg (j : Fin n) : (Finset.univ.filter (fun i => M i j = 1)).card ≤ 2 := by
    simpa [M] using hdegree j
  obtain ⟨y, hy, _, hbound⟩ :=
    BeckFialaMatrix.sparse_round M hM hdeg (fun _ => 1 / 2) (by intro; norm_num)
  let χ (j : Fin n) : ℤ := 2 * y j - 1
  refine ⟨χ, ?_, ?_⟩
  · intro j
    rcases hy j with h | h <;> norm_num [χ,h]
  · intro i
    have hr : |∑ j : Fin n, (M i j : ℝ) * ((y j : ℝ) - 1 / 2)| ≤ 1 := by
      have hreal : ((|∑ j : Fin n, (M i j : ℚ) * ((y j : ℚ) - 1 / 2)| : ℚ) : ℝ) ≤
          ((1 : ℚ) : ℝ) := Rat.cast_le.mpr (hbound i)
      push_cast at hreal
      exact hreal
    have he : (∑ j ∈ A i, (χ j : ℝ)) = 2 * ∑ j : Fin n, (M i j : ℝ) * ((y j : ℝ) - 1 / 2) := by
      rw [Finset.mul_sum, ← Finset.sum_subset (Finset.subset_univ (A i))]
      · apply Finset.sum_congr rfl
        intro j hj
        simp only [M, ite_eq_left hj, Int.cast_one, one_mul, χ, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
        ring
      · intro j _ hj
        simp only [M, ite_eq_right hj, Int.cast_zero, zero_mul, mul_zero]
    rw [he, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    linarith

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
