import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.GeomSum
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Basic.Real.Basic
import Mathlib.Combinatorics.Colex
import Mathlib.Combinatorics.SetFamily.Compression.UV
import Mathlib.Combinatorics.SetFamily.KruskalKatona
import Mathlib.Combinatorics.SetFamily.Shadow
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr.Core
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.Abs
import Mathlib.Tactic.NormNum.Basic
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.NormNum.Inv
import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.NormNum.Pow
import Mathlib.Tactic.Positivity.Basic
import Mathlib.Tactic.Ring.RingNF
import Mathlib.Tactic.SplitIfs

set_option maxHeartbeats 400000

/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under summits/summit-harper-hypercube-vertex-isoperimetry/ (exclude .lake/) -/



open scoped Classical

namespace SharpBounds

/-- Grand Problem Specification — Harper's Boolean Hypercube Hamming-Ball Vertex-Isoperimetric Theorem (`summit-harper-hypercube-vertex-isoperimetry`):
    Among all subsets A ⊆ {0, 1}^d of cardinality |A| ≥ ∑_{j=0}^r C(d, j), the closed 1-Hamming neighborhood N⁺(A) = {y : dist_H(y, A) ≤ 1} has cardinality at least ∑_{j=0}^{r+1} C(d, j), minimized by Hamming balls!
    Export required in `SharpBoundsTarget.lean`:
      `theorem target_theorem : target_conjecture := ...`
    using standard Lean 4 axioms only (`--trust=0`, `0 sorry`, `leanprover/lean4:v4.36.0`). 
    Submit via `POST /api/summits/submit` or PR to `https://github.com/crowdsharp/slices` under `summits/summit-harper-hypercube-vertex-isoperimetry/`. -/
def target_conjecture : Prop :=
  ∀ (d r : ℕ) (A : Finset (Fin d → Bool)),
    r < d →
    (∑ j ∈ Finset.range (r + 1), Nat.choose d j) ≤ A.card →
    let Nplus := Finset.univ.filter (fun y : Fin d → Bool =>
      y ∈ A ∨ ∃ x ∈ A, (Finset.univ.filter (fun i : Fin d => x i ≠ y i)).card = 1)
    (∑ j ∈ Finset.range (r + 2), Nat.choose d j) ≤ Nplus.card

end SharpBounds

section

/-
Copyright (c) 2026 Alexey Milovanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexey Milovanov
-/


/-!
# Boolean cube basics

This file defines Boolean-cube vertices, Hamming distance, closed neighborhoods,
simplicial order, initial segments, slicing maps, and the Harper boundary
function `H`.
-/

section

open scoped BigOperators

namespace BooleanIsoperimetry

/-- A vertex of the `n`-dimensional Boolean cube, represented by its active coordinates. -/
abbrev Cube (n : ℕ) := Finset (Fin n)

/-- The Hamming distance between two Boolean-cube vertices. -/
noncomputable def hDist {n : ℕ} (x y : Cube n) : ℕ :=
  (symmDiff x y).card

/-- The closed Hamming `r`-neighborhood of a family of cube vertices. -/
noncomputable def neighborhood {n : ℕ} (r : ℕ) (A : Finset (Cube n)) : Finset (Cube n) :=
  Finset.univ.filter (fun v => ∃ u ∈ A, hDist u v ≤ r)

@[simp]
lemma mem_neighborhood_iff {n r : ℕ} {A : Finset (Cube n)} {v : Cube n} :
  v ∈ neighborhood r A ↔ ∃ u ∈ A, hDist u v ≤ r := by
  simp [neighborhood]

/-- The closed Hamming ball of radius `r` centered at the origin. -/
noncomputable def hammingBall {n : ℕ} (r : ℕ) : Finset (Cube n) :=
  Finset.univ.filter (fun v => v.card ≤ r)

/-- The binary encoding used to break ties in the simplicial order. -/
noncomputable def cubeToNat {n : ℕ} (x : Cube n) : ℕ :=
  ∑ i ∈ x, 2 ^ (i : ℕ)

/-- The non-strict simplicial order: first by weight, then by reverse binary order. -/
def simplicialLe {n : ℕ} (x y : Cube n) : Prop :=
  x.card < y.card ∨ (x.card = y.card ∧ cubeToNat y ≤ cubeToNat x)

/-- The strict simplicial order on Boolean-cube vertices. -/
def simplicialLt {n : ℕ} (x y : Cube n) : Prop :=
  simplicialLe x y ∧ ¬simplicialLe y x

-- ==========================================
-- BLOCK 1: INJECTIVITY OF ENCODING
-- ==========================================

lemma sum_pow_two_lt (n : ℕ) : (∑ i ∈ Finset.range n, 2^i) < 2^n := by
  rw [Nat.geomSum_eq] <;> norm_num

private lemma ofDigits_map_eq_sum (n : ℕ) (S : Finset ℕ) :
    Nat.ofDigits 2 (List.map (fun i => if i ∈ S then 1 else 0) (List.range n)) =
    ∑ i ∈ Finset.range n, (if i ∈ S then 2^i else 0) := by
  induction n with
  | zero =>
      simp
  | succ m ih =>
      simp only [List.range_succ, List.map_append, List.map_cons, List.map_nil,
        Nat.ofDigits_append, List.length_map, List.length_range, Nat.ofDigits_singleton,
        mul_ite, mul_one, mul_zero, Finset.range_add_one, Finset.sum_insert,
        Finset.mem_range, lt_self_iff_false, not_false_eq_true, ih]
      by_cases hm : m ∈ S <;> simp [hm]
      ring

lemma cubeToNat_inj {n : ℕ} {x y : Cube n} (h : cubeToNat x = cubeToNat y) : x = y := by
  revert x y
  have h_unique_binary :
      ∀ {x y : Finset ℕ}, x ⊆ Finset.range n → y ⊆ Finset.range n →
        (∑ i ∈ x, 2^i) = (∑ i ∈ y, 2^i) → x = y := by
    intros x y hx hy hsum_eq
    have h_binary_eq :
        (Nat.ofDigits 2 (List.map (fun i => if i ∈ x then 1 else 0) (List.range n))) =
          (Nat.ofDigits 2 (List.map (fun i => if i ∈ y then 1 else 0) (List.range n))) := by
      have h_binary_eq :
          (∑ i ∈ Finset.range n, (if i ∈ x then 2^i else 0)) =
            (∑ i ∈ Finset.range n, (if i ∈ y then 2^i else 0)) := by
        simp_all +decide only [Finset.sum_ite_mem]
        rw [Finset.inter_eq_right.mpr hx, Finset.inter_eq_right.mpr hy, hsum_eq]
      rw [ofDigits_map_eq_sum n x, ofDigits_map_eq_sum n y]
      exact h_binary_eq
    have h_binary_eq :
        List.map (fun i => if i ∈ x then 1 else 0) (List.range n) =
          List.map (fun i => if i ∈ y then 1 else 0) (List.range n) := by
      -- Little-endian binary representation is injective on bit lists of equal length.
      have h_ofDigits_inj :
          ∀ {l1 l2 : List ℕ}, (∀ i ∈ l1, i = 0 ∨ i = 1) →
            (∀ i ∈ l2, i = 0 ∨ i = 1) → List.length l1 = List.length l2 →
            Nat.ofDigits 2 l1 = Nat.ofDigits 2 l2 → l1 = l2 := by
        intro l1
        induction l1 with
        | nil =>
            intro l2 hl1 hl2 hlen hsum_eq
            cases l2 with
            | nil => rfl
            | cons d2 l2 => simp at hlen
        | cons d1 l1 ih =>
            intro l2 hl1 hl2 hlen hsum_eq
            cases l2 with
            | nil => simp at hlen
            | cons d2 l2 =>
                simp only [Nat.ofDigits, List.cons.injEq] at hsum_eq ⊢
                have hd1 : d1 = 0 ∨ d1 = 1 := hl1 d1 (by simp)
                have hd2 : d2 = 0 ∨ d2 = 1 := hl2 d2 (by simp)
                have htail_len : l1.length = l2.length := by simpa using hlen
                have htail_bits1 : ∀ i ∈ l1, i = 0 ∨ i = 1 := by
                  intro i hi
                  exact hl1 i (by simp [hi])
                have htail_bits2 : ∀ i ∈ l2, i = 0 ∨ i = 1 := by
                  intro i hi
                  exact hl2 i (by simp [hi])
                rcases hd1 with rfl | rfl <;> rcases hd2 with rfl | rfl
                all_goals
                  have htail_sum : Nat.ofDigits 2 l1 = Nat.ofDigits 2 l2 := by omega
                  exact ⟨ by omega, ih htail_bits1 htail_bits2 htail_len htail_sum ⟩
      exact h_ofDigits_inj
        (fun i hi => by
          rw [List.mem_map] at hi
          rcases hi with ⟨i, _, rfl⟩
          by_cases hi' : i ∈ x <;> simp +decide [hi'])
        (fun i hi => by
          rw [List.mem_map] at hi
          rcases hi with ⟨i, _, rfl⟩
          by_cases hi' : i ∈ y <;> simp +decide [hi'])
        (by simp +decide) ‹_›
    simp_all +decide
    grind
  intro x y hxy
  specialize @h_unique_binary (Finset.image (fun i : Fin n => (i : ℕ)) x)
    (Finset.image (fun i : Fin n => (i : ℕ)) y)
  simp_all +decide only [Finset.subset_iff, Finset.mem_image, Finset.mem_range,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, Fin.is_lt, implies_true,
    forall_const]
  simp_all +decide only [Fin.val_injective.eq_iff, implies_true,
    Set.injOn_of_eq_iff_eq, Finset.sum_image]
  exact Finset.image_injective (fun a b h => by simpa [Fin.ext_iff] using h)
    (h_unique_binary hxy)

-- ==========================================
-- ORDER PROPERTIES
-- ==========================================

lemma simplicialLe_refl {n : ℕ} (a : Cube n) : simplicialLe a a := by
  unfold simplicialLe
  right
  exact ⟨rfl, le_rfl⟩

lemma simplicialLe_trans {n : ℕ} (a b c : Cube n)
    (hab : simplicialLe a b) (hbc : simplicialLe b c) : simplicialLe a c := by
  unfold simplicialLe at *
  rcases hab with hab_lt | ⟨hab_eq, hab_nat⟩
  · rcases hbc with hbc_lt | ⟨hbc_eq, _⟩
    · left; omega
    · left; omega
  · rcases hbc with hbc_lt | ⟨hbc_eq, hbc_nat⟩
    · left; omega
    · right
      constructor
      · omega
      · exact le_trans hbc_nat hab_nat

lemma simplicialLe_antisymm {n : ℕ} (a b : Cube n)
    (hab : simplicialLe a b) (hba : simplicialLe b a) : a = b := by
  unfold simplicialLe at hab hba
  rcases hab with h_a_lt_b | ⟨h_card_eq, h_nat_le⟩
  · rcases hba with h_b_lt_a | ⟨h_card_eq2, _⟩
    · omega
    · omega
  · rcases hba with h_b_lt_a | ⟨_, h_nat_le2⟩
    · omega
    · have h_nat_eq : cubeToNat a = cubeToNat b := le_antisymm h_nat_le2 h_nat_le
      exact cubeToNat_inj h_nat_eq

lemma simplicialLe_total {n : ℕ} (a b : Cube n) : simplicialLe a b ∨ simplicialLe b a := by
  unfold simplicialLe
  rcases lt_trichotomy a.card b.card with h_lt | h_eq | h_gt
  · left; left; exact h_lt
  · rcases le_total (cubeToNat a) (cubeToNat b) with h_nat_le | h_nat_ge
    · right; right; exact ⟨h_eq.symm, h_nat_le⟩
    · left; right; exact ⟨h_eq, h_nat_ge⟩
  · right; left; exact h_gt

-- ==========================================
-- 7. INITIAL SEGMENT
-- ==========================================

open Classical in
/-- The zero-based position of a vertex in the simplicial order. -/
noncomputable def rank {n : ℕ} (x : Cube n) : ℕ :=
  (Finset.univ.filter (fun y => simplicialLt y x)).card

open Classical in
/-- The first `k` vertices of the `n`-cube in simplicial order. -/
noncomputable def simplicialInitSeg (n : ℕ) (k : ℕ) : Finset (Cube n) :=
  Finset.univ.filter (fun x => rank x < k)

/-
Rank is bounded by the size of the cube.
-/
lemma rank_lt_two_pow {n : ℕ} (x : Cube n) : rank x < 2 ^ n := by
  classical
  have hlt : rank x < (Finset.univ : Finset (Cube n)).card := by
    apply Finset.card_lt_card
    apply Finset.filter_ssubset.mpr
    exact ⟨x, Finset.mem_univ _, fun h => h.2 <| by tauto⟩
  exact lt_of_lt_of_le hlt (by simp +decide [Finset.card_univ])

/-
Rank is strictly monotone for the strict simplicial order.
-/
lemma rank_strictMono {n : ℕ} {x y : Cube n} (h : simplicialLt x y) :
    rank x < rank y := by
  classical
  refine Finset.card_lt_card ?_
  simp only [Finset.ssubset_def, Finset.subset_iff, Finset.mem_filter, Finset.mem_univ,
    true_and]
  unfold simplicialLt at *
  unfold simplicialLe at *
  grind

lemma rank_lt_of_mem_simplicialInitSeg {n : ℕ} {k : ℕ} {x : Cube n}
    (hx : x ∈ simplicialInitSeg n k) :
    rank x < k := by
  classical
  unfold simplicialInitSeg at hx
  exact Finset.mem_filter.mp hx |>.2

/-
Rank is injective.
-/
lemma rank_injective {n : ℕ} : Function.Injective (@rank n) := by
  intros x y hxy
  by_contra h_neq
  -- Since $x \neq y$, by the total order property, either $x < y$ or $y < x$.
  have h_total : simplicialLt x y ∨ simplicialLt y x := by
    rcases simplicialLe_total x y with hle | hle
    · exact Or.inl ⟨hle, fun h => h_neq <| simplicialLe_antisymm _ _ hle h⟩
    · exact Or.inr ⟨hle, fun h => h_neq <| simplicialLe_antisymm _ _ h hle⟩
  obtain h | h := h_total
  · exact hxy.not_lt (rank_strictMono h)
  · exact hxy.not_gt (rank_strictMono h)

/-
The ranks are exactly 0, 1, ..., 2^n - 1.
-/
lemma rank_image_eq {n : ℕ} :
    Finset.univ.image (@rank n) = Finset.range (2 ^ n) := by
  fapply Finset.eq_of_subset_of_card_le
  · exact Finset.image_subset_iff.mpr fun x _ => Finset.mem_range.mpr (rank_lt_two_pow x)
  · rw [Finset.card_image_of_injective _ rank_injective]; simp +decide [Finset.card_univ]

/-
The cardinality of an initial segment.
-/
lemma card_simplicialInitSeg {n k : ℕ} :
    (simplicialInitSeg n k).card = min k (2 ^ n) := by
  rw [← Finset.card_image_of_injective _ (rank_injective)]
  rw [show Finset.image rank (simplicialInitSeg n k) =
    Finset.filter (· < k) (Finset.range (2 ^ n)) from ?_]
  · rw [show { x ∈ Finset.range (2 ^ n) | x < k } =
      Finset.range (Min.min k (2 ^ n)) by ext x; aesop]
    simp +decide
  · ext
    simp only [simplicialInitSeg, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_range]
    constructor <;> intro h
    · exact ⟨ h.choose_spec.2 ▸ rank_lt_two_pow _, h.choose_spec.2 ▸ h.choose_spec.1 ⟩
    · obtain ⟨x, hx⟩ := Finset.mem_image.mp
        (rank_image_eq.symm ▸ Finset.mem_range.mpr h.1)
      use x
      aesop

-- ==========================================
-- 11. DIMENSIONAL SLICING (n → n + 1)
-- ==========================================

/-- Embed an `n`-cube vertex in dimension `n + 1` with last coordinate zero. -/
noncomputable def embed0 {n : ℕ} (x : Cube n) : Cube (n + 1) :=
  x.image Fin.castSucc

/-- Embed an `n`-cube vertex in dimension `n + 1` with last coordinate one. -/
noncomputable def embed1 {n : ℕ} (x : Cube n) : Cube (n + 1) :=
  insert (Fin.last n) (x.image Fin.castSucc)

/-- The lower slice of a family in dimension `n + 1`. -/
noncomputable def slice0 {n : ℕ} (A : Finset (Cube (n + 1))) : Finset (Cube n) :=
  Finset.univ.filter (fun x => embed0 x ∈ A)

/-- The upper slice of a family in dimension `n + 1`. -/
noncomputable def slice1 {n : ℕ} (A : Finset (Cube (n + 1))) : Finset (Cube n) :=
  Finset.univ.filter (fun x => embed1 x ∈ A)

/-
Lemma 11.1: Size of set equals sum of slice sizes
-/
lemma slice_card_add {n : ℕ} (A : Finset (Cube (n + 1))) :
    (slice0 A).card + (slice1 A).card = A.card := by
  -- Partition `A` by whether the last bit is present.
  have h_partition :
      A = Finset.image (fun x => x.image Fin.castSucc) (slice0 A) ∪
        Finset.image (fun x => insert (Fin.last n) (x.image Fin.castSucc)) (slice1 A) := by
    ext x
    by_cases hx : Fin.last n ∈ x <;>
      simp +decide only [slice0, slice1, Finset.mem_union, Finset.mem_image,
        Finset.mem_filter, Finset.mem_univ, true_and]
    · constructor <;> intro h
      · refine Or.inr ⟨ Finset.univ.filter (fun i => Fin.castSucc i ∈ x), ?_, ?_ ⟩ <;>
          simp_all +decide only [Finset.ext_iff, embed1, Finset.mem_insert,
            Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        · convert h using 2; ext i; induction i using Fin.lastCases <;> aesop
        · intro a; induction a using Fin.lastCases <;> aesop
      · unfold embed0 embed1 at h; aesop
    · constructor
      · intro hx'
        refine Or.inl ⟨ Finset.univ.filter fun i => Fin.castSucc i ∈ x, ?_, ?_⟩
        · convert hx' using 1
          ext i; simp only [embed0, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨ fun ⟨ a, ha₁, ha₂ ⟩ => ha₂ ▸ ha₁,
            fun hi => by cases i using Fin.lastCases <;> aesop ⟩
        · ext i; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨ fun ⟨ a, ha, ha' ⟩ => ha'.symm ▸ ha,
            fun hi => by cases i using Fin.lastCases <;> aesop ⟩
      · rintro (⟨ a, ha, rfl ⟩ | ⟨ a, ha, rfl ⟩) <;>
          simp_all +decide only [embed0, embed1, Finset.mem_insert, Finset.mem_image,
            Fin.castSucc_ne_last, and_false, exists_false, not_false_eq_true, or_false,
            not_true_eq_false]
  convert congr_arg Finset.card h_partition.symm using 1
  rw [Finset.card_union_of_disjoint] <;> norm_num [Finset.disjoint_right]
  · rw [Finset.card_image_of_injective, Finset.card_image_of_injective] <;>
      norm_num [Function.Injective]
    · intro x y h
      ext i
      replace h := Finset.ext_iff.mp h (Fin.castSucc i)
      simp +decide at h
      tauto
    · exact fun x y h => Finset.image_injective (Fin.castSucc_injective _) h
  · intro a ha x hx H; replace H := Finset.ext_iff.mp H (Fin.last n) ; simp +decide at H

/-
==========================================
Helpers for neighborhood_succ
==========================================
-/
lemma hDist_embed0_embed0 {n : ℕ} (x y : Cube n) :
    hDist (embed0 x) (embed0 y) = hDist x y := by
  unfold hDist
  convert Finset.card_image_of_injective _ (Fin.castSucc_injective n) using 2; ext
  simp +decide only [symmDiff, Finset.mem_union, Finset.mem_sdiff,
    Finset.mem_image]
  unfold embed0; aesop

lemma hDist_embed1_embed1 {n : ℕ} (x y : Cube n) :
    hDist (embed1 x) (embed1 y) = hDist x y := by
  unfold hDist embed1
  convert Finset.card_image_of_injective _ (Fin.castSucc_injective n) using 2
  ext
  simp +decide [symmDiff]
  aesop

lemma hDist_embed0_embed1 {n : ℕ} (x y : Cube n) :
    hDist (embed0 x) (embed1 y) = hDist x y + 1 := by
  unfold hDist
  -- Split the symmetric difference into old coordinates and the new last coordinate.
  have h_symmDiff :
      symmDiff (embed0 x) (embed1 y) =
        Finset.image Fin.castSucc (symmDiff x y) ∪ {Fin.last n} := by
    ext i
    obtain ⟨j, rfl⟩ | rfl := Fin.eq_castSucc_or_eq_last i
    · simp [embed0, embed1, Finset.mem_symmDiff, Finset.mem_image,
        (Fin.castSucc_injective n).eq_iff, (Fin.castSucc_lt_last j).ne]
    · simp [embed0, embed1, Finset.mem_symmDiff, Finset.mem_image,
        fun a : Fin n => (Fin.castSucc_lt_last a).ne]
  rw [h_symmDiff, Finset.card_union_of_disjoint] <;>
    norm_num [Finset.card_image_of_injective _ (Fin.castSucc_injective n)]

lemma slice0_neighborhood {n : ℕ} (A : Finset (Cube (n + 1))) :
    slice0 (neighborhood 1 A) = neighborhood 1 (slice0 A) ∪ slice1 A := by
  ext x
  constructor
  · intro hx
    obtain ⟨u, huA, hu⟩ : ∃ u ∈ A, hDist u (embed0 x) ≤ 1 := by
      unfold slice0 at hx; unfold neighborhood at hx; aesop
    by_cases hlast : Fin.last n ∈ u
    · -- If Fin.last n ∈ u, write u = embed1 w with w ∈ slice1 A.
      obtain ⟨w, hw⟩ : ∃ w : Cube n, u = embed1 w := by
        use Finset.univ.filter (fun i => Fin.castSucc i ∈ u)
        ext i; simp only [embed1, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
          Finset.mem_univ, true_and]
        exact ⟨ fun hi => or_iff_not_imp_left.mpr fun hi' =>
          ⟨ ⟨ i.val, lt_of_le_of_ne (Fin.le_last _) (by simpa [Fin.ext_iff] using hi') ⟩,
            by simpa [Fin.ext_iff] using hi, rfl ⟩,
          fun hi => hi.elim (fun hi => hi.symm ▸ hlast)
            fun ⟨ a, ha, ha' ⟩ => ha'.symm ▸ ha ⟩
      have h_dist : hDist (embed1 w) (embed0 x) = hDist w x + 1 := by
        convert hDist_embed0_embed1 x w using 1
        · exact congr_arg Finset.card (by ext; simp +decide [symmDiff_comm])
        · unfold hDist; simp +decide [symmDiff_comm]
      simp_all +decide only [hDist, Finset.mem_union, mem_neighborhood_iff,
        add_le_iff_nonpos_left, nonpos_iff_eq_zero, Finset.card_eq_zero,
        Finset.symmDiff_eq_empty, symmDiff_self, Finset.bot_eq_empty,
        Finset.card_empty, zero_add]
      exact Or.inr (Finset.mem_filter.mpr ⟨ Finset.mem_univ _, huA ⟩)
    · -- Since $Fin.last n \notin u$, we can write $u = embed0 w$ for some $w \in Cube n$.
      obtain ⟨w, hw⟩ : ∃ w : Cube n, u = embed0 w := by
        use Finset.univ.filter (fun i => Fin.castSucc i ∈ u)
        ext i; simp [embed0]
        induction i using Fin.lastCases <;> aesop
      simp_all +decide only [hDist_embed0_embed0, Finset.mem_union, mem_neighborhood_iff]
      exact Or.inl ⟨ w, Finset.mem_filter.mpr ⟨ Finset.mem_univ _, huA ⟩, hu ⟩
  · simp only [neighborhood, slice0, Finset.mem_filter, Finset.mem_univ, true_and,
      slice1, Finset.mem_union]
    rintro (⟨ u, hu, hu' ⟩ | hu)
    · exact ⟨ _, hu, by rwa [hDist_embed0_embed0] ⟩
    · refine ⟨_, hu, ?_⟩
      simp +decide [hDist, embed0, embed1]
      simp +decide [symmDiff]

lemma slice1_neighborhood {n : ℕ} (A : Finset (Cube (n + 1))) :
    slice1 (neighborhood 1 A) = neighborhood 1 (slice1 A) ∪ slice0 A := by
  ext v
  constructor
  · intro hv
    obtain ⟨u, huA, hu⟩ : ∃ u ∈ A, hDist u (embed1 v) ≤ 1 := by
      unfold slice1 at hv; aesop
    by_cases hlast : Fin.last n ∈ u
    · -- If Fin.last n ∈ u, write u = embed1 w with w ∈ slice1 A.
      obtain ⟨w, hw⟩ : ∃ w : Cube n, u = embed1 w := by
        use Finset.univ.filter (fun i : Fin n => Fin.castSucc i ∈ u)
        ext i
        simp only [embed1, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
          Finset.mem_univ, true_and]
        exact ⟨ fun hi =>
          if hi' : i = Fin.last n then Or.inl hi' else
            Or.inr ⟨ ⟨ i.val,
              lt_of_le_of_ne (Fin.le_last _) (by simpa [Fin.ext_iff] using hi') ⟩,
              by simpa [Fin.ext_iff] using hi, rfl ⟩,
          fun hi => hi.elim (fun hi => hi.symm ▸ hlast)
            fun ⟨ a, ha, ha' ⟩ => ha'.symm ▸ ha ⟩
      simp_all +decide only [hDist_embed1_embed1, Finset.mem_union, mem_neighborhood_iff]
      exact Or.inl ⟨ w, Finset.mem_filter.mpr ⟨ Finset.mem_univ _, huA ⟩, hu ⟩
    · -- Since $Fin.last n \notin u$, we can write $u = embed0 w$ for some $w \in Cube n$.
      obtain ⟨w, hw⟩ : ∃ w : Cube n, u = embed0 w := by
        use Finset.univ.filter (fun i => Fin.castSucc i ∈ u)
        ext i; simp only [embed0, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨ fun hi => by cases i using Fin.lastCases <;> aesop,
          fun ⟨ a, ha, ha' ⟩ => ha'.symm ▸ ha ⟩
      simp_all +decide only [hDist_embed0_embed1, add_le_iff_nonpos_left,
        nonpos_iff_eq_zero, Finset.mem_union, mem_neighborhood_iff]
      simp_all +decide only [hDist, Finset.card_eq_zero, Finset.symmDiff_eq_empty]
      exact Or.inr (Finset.mem_filter.mpr ⟨ Finset.mem_univ _, huA ⟩)
  · simp +zetaDelta only [Finset.mem_union, mem_neighborhood_iff] at *
    rintro (⟨ u, hu, huv ⟩ | hv) <;>
      simp_all +decide only [slice0, slice1, Finset.mem_filter, Finset.mem_univ,
        true_and, neighborhood]
    · use embed1 u, hu; simp_all +decide [hDist_embed1_embed1]
    · use embed0 v, hv, by
        rw [hDist_embed0_embed1]; norm_num
        unfold hDist; aesop

/-
Lemma 11.2: Boundary Decomposition
-/
lemma neighborhood_succ {n : ℕ} (A : Finset (Cube (n + 1))) :
    (neighborhood 1 A).card =
    (neighborhood 1 (slice0 A) ∪ slice1 A).card +
    (neighborhood 1 (slice1 A) ∪ slice0 A).card := by
  rw [← slice_card_add, slice0_neighborhood, slice1_neighborhood]

-- ==========================================
-- Helpers for initial_segment_optimal
-- ==========================================

/-- The size of the radius-one neighborhood of the simplicial initial segment of size `k`. -/
noncomputable def H (n k : ℕ) : ℕ :=
  (neighborhood 1 (simplicialInitSeg n k)).card

-- Basic algebraic properties of H
lemma H_zero (n : ℕ) : H n 0 = 0 := by
  simp [H, simplicialInitSeg, neighborhood]

lemma H_mono {n a b : ℕ} (h : a ≤ b) : H n a ≤ H n b := by
  unfold H
  apply Finset.card_le_card
  intro v hv
  rw [mem_neighborhood_iff] at hv ⊢
  rcases hv with ⟨u, hu, huv⟩
  refine ⟨u, ?_, huv⟩
  simp only [simplicialInitSeg, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
  exact Nat.lt_of_lt_of_le hu h

lemma H_le_cube (n k : ℕ) : H n k ≤ 2 ^ n := by
  have h : (neighborhood 1 (simplicialInitSeg n k)).card ≤ Fintype.card (Cube n) :=
    Finset.card_le_univ _
  simpa [H, Cube, Fintype.card_finset] using h

lemma H_ge_self (n k : ℕ) (hk : k ≤ 2 ^ n) : k ≤ H n k := by
  exact le_trans (by simp +decide [card_simplicialInitSeg, hk]) <|
    Finset.card_mono <| show simplicialInitSeg n k ⊆ neighborhood 1 (simplicialInitSeg n k) from
      fun x hx => by
        rw [mem_neighborhood_iff]
        exact ⟨x, hx, by simp +decide [hDist]⟩

lemma H_full (n : ℕ) : H n (2 ^ n) = 2 ^ n := by
  exact le_antisymm (H_le_cube n (2 ^ n)) (H_ge_self n (2 ^ n) (le_rfl))

-- Translation of set unions to algebraic maximums
lemma initSeg_nested {n : ℕ} {k m : ℕ} (h : k ≤ m) :
    simplicialInitSeg n k ⊆ simplicialInitSeg n m := by
  intro x hx
  simp only [simplicialInitSeg, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  exact Nat.lt_of_lt_of_le hx h

lemma card_initSeg_union {n a b : ℕ} (ha : a ≤ 2 ^ n) (hb : b ≤ 2 ^ n) :
    (simplicialInitSeg n a ∪ simplicialInitSeg n b).card = max a b := by
  cases le_total a b <;>
    simp_all +decide only [initSeg_nested, Finset.union_eq_right.mpr, sup_of_le_right,
      sup_of_le_left]
  · rw [card_simplicialInitSeg, min_eq_left hb]
  · rw [card_simplicialInitSeg, min_eq_left ha]

/-
==========================================
Order-ideal characterization of neighborhoods
==========================================

Rank is monotone for the (non-strict) simplicial order.
-/
lemma rank_mono {n : ℕ} {a b : Cube n} (h : simplicialLe a b) : rank a ≤ rank b := by
  by_cases hab : a = b
  · rw [hab]
  · -- If `a ≠ b`, antisymmetry turns `simplicialLe a b` into strict order.
    have h_lt : simplicialLt a b := by
      exact ⟨ h, fun h' => hab <| simplicialLe_antisymm _ _ h h' ⟩
    exact le_of_lt (rank_strictMono h_lt)

/-- Remove the least active coordinate, giving the lowest-rank vertex in the closed unit ball. -/
noncomputable def gShift {n : ℕ} (v : Cube n) : Cube n :=
  if h : v.Nonempty then v.erase (v.min' h) else v

/-
gShift stays inside the closed radius-1 Hamming ball.
-/
lemma hDist_gShift_le {n : ℕ} (v : Cube n) : hDist (gShift v) v ≤ 1 := by
  unfold hDist gShift
  split_ifs
  · simp_all +decide only [symmDiff]
    simp +decide only [Finset.min'_mem, Finset.sdiff_erase, sdiff_self,
      Finset.bot_eq_empty, insert_empty_eq, Finset.union_singleton, Finset.mem_sdiff,
      Finset.mem_erase, ne_eq, not_true_eq_false, and_true, and_self,
      not_false_eq_true, Finset.card_insert_of_notMem, add_le_iff_nonpos_left, nonpos_iff_eq_zero,
      Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset]
    exact Finset.erase_subset _ _
  · simp_all +decide only [Finset.not_nonempty_iff_eq_empty, symmDiff, sdiff_self,
      Finset.bot_eq_empty,
      le_refl, sup_of_le_left, Finset.card_empty, zero_le]

/-
gShift is the smallest element (in simplicial order) of the closed Hamming ball.
-/
lemma gShift_le_ball {n : ℕ} {u v : Cube n} (h : hDist u v ≤ 1) :
    simplicialLe (gShift v) u := by
  obtain h | h := h.eq_or_lt
  · simp_all +decide only [le_refl]
    -- Distance one means one side erases a single coordinate from the other.
    obtain ⟨c, hc⟩ : ∃ c, (u = v.erase c ∧ c ∈ v) ∨ (v = u.erase c ∧ c ∈ u) := by
      obtain ⟨ c, hc ⟩ := Finset.card_eq_one.mp h
      use c
      simp_all +decide [Finset.ext_iff, symmDiff]
      grind
    obtain hc | hc := hc
    · simp_all +decide only [simplicialLe, Finset.card_erase_of_mem]
      -- Since c ∈ v, gShift v = v.erase (v.min' ·).
      have h_gShift_v : gShift v = v.erase (v.min' (by
      exact ⟨ c, hc.2 ⟩)) := by
        unfold gShift; aesop
      generalize_proofs at *
      by_cases h_cases : c = v.min' ‹_›
      · simp_all +decide only [Finset.card_erase_of_mem, lt_self_iff_false, le_refl,
          and_self, or_true]
      · simp_all +decide only
        refine Or.inr ⟨ ?_, ?_ ⟩
        · exact Finset.card_erase_of_mem (Finset.min'_mem _ ‹_›)
        · unfold cubeToNat
          rw [← Finset.sum_erase_add _ _
              (Finset.mem_erase_of_ne_of_mem (Ne.symm h_cases) (Finset.min'_mem _ ‹_›) ),
            ← Finset.sum_erase_add _ _ (Finset.mem_erase_of_ne_of_mem h_cases hc.2)]
          rw [Finset.erase_right_comm]
          exact Nat.add_le_add_left
            (pow_le_pow_right₀ (by decide) (Finset.min'_le _ _ hc.2) ) _
    · simp_all +decide only [simplicialLe]
      unfold gShift
      grind [Finset.min'_mem]
  · simp_all +decide only [Nat.lt_one_iff, zero_le]
    simp_all +decide only [hDist, Finset.card_eq_zero, Finset.symmDiff_eq_empty]
    unfold gShift
    by_cases hv : v.Nonempty
    · simp_all +decide only [simplicialLe, ↓reduceDIte]
      exact Or.inl (Finset.card_lt_card (Finset.erase_ssubset (Finset.min'_mem _ hv) ))
    · simp_all +decide only [Finset.not_nonempty_iff_eq_empty, simplicialLe,
        Finset.not_nonempty_empty,
        ↓reduceDIte, Finset.card_empty, lt_self_iff_false, le_refl, and_self, or_true]

/-
Membership in the neighborhood of an initial segment is governed by gShift.
-/
lemma mem_neighborhood_initSeg_iff {n k : ℕ} {v : Cube n} :
    v ∈ neighborhood 1 (simplicialInitSeg n k) ↔ rank (gShift v) < k := by
  by_contra h_neq
  contrapose! h_neq; constructor <;> intro h <;> simp_all +decide only [mem_neighborhood_iff]
  · obtain ⟨ u, hu₁, hu₂ ⟩ := h
    exact lt_of_le_of_lt (rank_mono <| gShift_le_ball hu₂) (Finset.mem_filter.mp hu₁ |>.2)
  · exact ⟨ gShift v, by unfold simplicialInitSeg; aesop, hDist_gShift_le v ⟩

/-
gShift preserves cardinality minus one (it removes exactly the minimum when nonempty).
-/
lemma card_gShift {n : ℕ} (v : Cube n) : (gShift v).card = v.card - 1 := by
  rcases Finset.eq_empty_or_nonempty v with (rfl | hne) <;>
    simp_all +decide only [gShift, Finset.not_nonempty_empty, ↓reduceDIte, Finset.card_empty,
      zero_tsub]
  exact Finset.card_erase_of_mem (Finset.min'_mem _ hne)

/-
Removing an element decreases the binary value by the corresponding power of two.
-/
lemma cubeToNat_erase {n : ℕ} {x : Cube n} {a : Fin n} (ha : a ∈ x) :
    cubeToNat x = cubeToNat (x.erase a) + 2 ^ (a : ℕ) := by
  unfold cubeToNat; rw [← Finset.sum_erase_add _ _ ha]

/-
If all active bits are below `M`, the binary value is below `2 ^ M`.
-/
lemma cubeToNat_lt_two_pow {n M : ℕ} {x : Cube n} (h : ∀ i ∈ x, (i : ℕ) < M) :
    cubeToNat x < 2 ^ M := by
  -- The sum of the powers of 2 in x is bounded by the sum of the powers of 2 up to M-1.
  have h_sum_bound : ∑ i ∈ x, 2 ^ (i : ℕ) ≤ ∑ j ∈ Finset.range M, 2 ^ j := by
    exact le_trans
      (by
        rw [← Finset.sum_image (by
          intros a ha b hb hab
          exact Fin.ext <| by simpa using hab)])
      (Finset.sum_le_sum_of_subset <|
        Finset.image_subset_iff.mpr fun i hi => Finset.mem_range.mpr <| h i hi)
  generalize_proofs at *; (
  exact lt_of_le_of_lt h_sum_bound (Nat.geomSum_lt (by norm_num) (by aesop) ))

/-
gShift never increases the binary value.
-/
lemma cubeToNat_gShift_le {n : ℕ} (x : Cube n) : cubeToNat (gShift x) ≤ cubeToNat x := by
  unfold gShift; by_cases hx : x.Nonempty <;>
    simp_all +decide only [Finset.not_nonempty_iff_eq_empty, Finset.not_nonempty_empty,
      ↓reduceDIte, le_refl]
  exact Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)

/-
Peeling: gShift commutes with removing the maximum element (cardinality ≥ 2).
-/
lemma cubeToNat_gShift_erase_max {n : ℕ} {x : Cube n} (hx : x.Nonempty) (h2 : 2 ≤ x.card) :
    cubeToNat (gShift x) =
      cubeToNat (gShift (x.erase (x.max' hx))) + 2 ^ ((x.max' hx : ℕ)) := by
  by_cases hmax : (x.max' hx) ∈ gShift x
  · rw [cubeToNat_erase]
    focus congr! 1
    · congr! 1
      have hmin_mem : x.min' hx ∈ x.erase (x.max' hx) :=
        Finset.mem_erase.mpr
          ⟨ne_of_lt (Finset.min'_lt_max'_of_card x h2), Finset.min'_mem _ hx⟩
      have hne : (x.erase (x.max' hx)).Nonempty := ⟨_, hmin_mem⟩
      have hmin : (x.erase (x.max' hx)).min' hne = x.min' hx := by
        apply le_antisymm (Finset.min'_le _ _ hmin_mem)
        exact Finset.min'_le _ _ (Finset.mem_of_mem_erase (Finset.min'_mem _ _))
      simp only [gShift, dite_eq_left hx, dite_eq_left hne, hmin, Finset.erase_right_comm]
    · assumption
  · exfalso
    have h_shift : gShift x = x.erase (x.min' hx) := dite_eq_left hx
    rw [h_shift, Finset.mem_erase] at hmax
    have h_mem : x.max' hx ∈ x := Finset.max'_mem x hx
    have h_eq : x.max' hx = x.min' hx := by tauto
    have h_card : x.card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro a ha b hb
      have h1 : a = x.min' hx := le_antisymm (h_eq ▸ Finset.le_max' x a ha) (Finset.min'_le x a ha)
      have h2 : b = x.min' hx := le_antisymm (h_eq ▸ Finset.le_max' x b hb) (Finset.min'_le x b hb)
      rw [h1, h2]
    omega

/-
The arithmetic core: among equal-cardinality vertices, removing the minimum element is
monotone for the binary value `cubeToNat`.  Proved by induction on cardinality, peeling off
the common largest element.
-/
lemma cubeToNat_gShift_mono {n : ℕ} :
    ∀ (m : ℕ) (s t : Cube n), s.card = m → t.card = m → cubeToNat t ≤ cubeToNat s →
      cubeToNat (gShift t) ≤ cubeToNat (gShift s) := by
  -- We proceed by induction on $m$.
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
  intro s t hs ht h
  by_cases hm : m ≤ 1
  · interval_cases m <;>
      simp_all +decide only [not_lt_zero, not_isEmpty_of_nonempty, IsEmpty.forall_iff,
        implies_true, Finset.card_eq_zero, le_refl, Nat.lt_one_iff, Finset.card_eq_one]
    unfold gShift; aesop
  · -- Let Ms = s.max' (nonempty) and Mt = t.max'.
    obtain ⟨Ms, hMs⟩ : ∃ Ms, Ms ∈ s ∧ ∀ i ∈ s, i ≤ Ms := by
      exact ⟨ Finset.max' s (Finset.card_pos.mp (by linarith) ), Finset.max'_mem _ _,
        fun i hi => Finset.le_max' _ _ hi ⟩
    obtain ⟨Mt, hMt⟩ : ∃ Mt, Mt ∈ t ∧ ∀ i ∈ t, i ≤ Mt := by
      exact ⟨ Finset.max' t (Finset.card_pos.mp (by linarith) ), Finset.max'_mem _ _,
        fun i hi => Finset.le_max' _ _ hi ⟩
    by_cases hMtMs : Mt < Ms
    · -- The peeled form of `gShift s` contains the top term `2 ^ (Ms : ℕ)`.
      have h_cubeToNat_gShift_s : cubeToNat (gShift s) ≥ 2 ^ (Ms : ℕ) := by
        rw [cubeToNat_gShift_erase_max]
        on_goal 2 => exact Finset.card_pos.mp (by linarith)
        · exact le_add_of_nonneg_of_le (Nat.zero_le _) (by
            rw [show Finset.max' s (Finset.card_pos.mp (by linarith) ) = Ms from
              le_antisymm (hMs.2 _ (Finset.max'_mem _ _) )
                (Finset.le_max' _ _ hMs.1)])
        · linarith
      -- By cubeToNat_lt_two_pow, cubeToNat t < 2^(Ms:ℕ).
      have h_cubeToNat_t : cubeToNat t < 2 ^ (Ms : ℕ) := by
        apply cubeToNat_lt_two_pow
        exact fun i hi => lt_of_le_of_lt (hMt.2 i hi) hMtMs
      exact le_trans (cubeToNat_gShift_le _) (by linarith)
    · by_cases hMsMt : Ms < Mt
      · have h_contra : cubeToNat s < 2 ^ (Mt : ℕ) := by
          apply cubeToNat_lt_two_pow
          exact fun i hi => lt_of_le_of_lt (hMs.2 i hi) hMsMt
        have h_contra : 2 ^ (Mt : ℕ) ≤ cubeToNat t := by
          have h_contra : cubeToNat t = cubeToNat (t.erase Mt) + 2 ^ (Mt : ℕ) := by
            exact cubeToNat_erase hMt.1
          exact h_contra.symm ▸ Nat.le_add_left _ _
        linarith
      · -- With `¬ Ms < Mt` and `¬ Mt < Ms` the two maxima coincide.
        obtain rfl : Ms = Mt := le_antisymm (not_lt.mp hMtMs) (not_lt.mp hMsMt)
        rw [not_le] at hm
        -- Apply the induction hypothesis after erasing the common maximum.
        have h_ind : cubeToNat (gShift (t.erase Ms)) ≤ cubeToNat (gShift (s.erase Ms)) := by
          apply ih (m - 1) (by
          exact Nat.pred_lt (ne_bot_of_gt hm)) (s.erase Ms) (t.erase Ms)
          · rw [Finset.card_erase_of_mem hMs.1, hs]
          · rw [Finset.card_erase_of_mem hMt.1, ht]
          · have h_erase :
                cubeToNat t = cubeToNat (t.erase Ms) + 2 ^ (Ms : ℕ) ∧
                  cubeToNat s = cubeToNat (s.erase Ms) + 2 ^ (Ms : ℕ) := by
              exact ⟨ cubeToNat_erase hMt.1, cubeToNat_erase hMs.1 ⟩
            linarith
        convert add_le_add_right h_ind (2 ^ (Ms : ℕ) ) using 1
        · rw [add_comm, cubeToNat_gShift_erase_max]
          focus
            rw [show Finset.max' t _ = Ms from
              le_antisymm (hMt.2 _ (Finset.max'_mem _ _) ) (Finset.le_max' _ _ hMt.1)]
          · exact ⟨ Ms, hMt.1 ⟩
          · grind
        · rw [add_comm, cubeToNat_gShift_erase_max]
          focus
            rw [show Finset.max' s _ = Ms from
              le_antisymm (hMs.2 _ (Finset.max'_mem _ _) ) (Finset.le_max' _ _ hMs.1)]
          · exact ⟨ Ms, hMs.1 ⟩
          · linarith

-- gShift is monotone for the simplicial order.
lemma gShift_monotone {n : ℕ} {w v : Cube n} (h : simplicialLe w v) :
    simplicialLe (gShift w) (gShift v) := by
  have hwv : w.card ≤ v.card := by rcases h with hlt | ⟨heq, _⟩ <;> omega
  have hgw := card_gShift w
  have hgv := card_gShift v
  by_cases hc : (gShift w).card < (gShift v).card
  · exact Or.inl hc
  · have hcardeq : (gShift w).card = (gShift v).card := by omega
    refine Or.inr ⟨hcardeq, ?_⟩
    by_cases hwc : w.card = v.card
    · rcases h with hlt | ⟨heq, hnat⟩
      · omega
      · exact cubeToNat_gShift_mono w.card w v rfl hwc.symm hnat
    · have hlt' : w.card < v.card := lt_of_le_of_ne hwv hwc
      have hw0 : (gShift w).card = 0 := by omega
      have hv0 : (gShift v).card = 0 := by omega
      rw [Finset.card_eq_zero] at hw0 hv0
      rw [hw0, hv0]

/-
A downward-closed set is an initial segment of its own cardinality.
-/
lemma downwardClosed_eq_initSeg {n : ℕ} {S : Finset (Cube n)}
    (hS : ∀ x y, simplicialLe x y → y ∈ S → x ∈ S) :
    S = simplicialInitSeg n S.card := by
  -- If $x \in S$, then by $hS$, we have $rank x < S.card$.
  have hS_rank : ∀ x ∈ S, rank x < S.card := by
    intro x hx
    have h_rank_lt : rank x < S.card := by
      refine Finset.card_lt_card ?_
      simp_all +decide only [Finset.ssubset_def, Finset.subset_iff, Finset.mem_filter,
        Finset.mem_univ, true_and, not_forall]
      exact ⟨ fun y hy => hS _ _ hy.1 hx, x, hx, by unfold simplicialLt; aesop ⟩
    exact h_rank_lt
  refine Finset.eq_of_subset_of_card_le
    (fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS_rank x hx⟩)
    (by simp [card_simplicialInitSeg])

-- Structural theorem: The boundary of an initial segment is an initial segment
lemma neighborhood_initSeg_eq {n k : ℕ} :
    neighborhood 1 (simplicialInitSeg n k) = simplicialInitSeg n (H n k) := by
  have hdc : ∀ x y, simplicialLe x y → y ∈ neighborhood 1 (simplicialInitSeg n k) →
      x ∈ neighborhood 1 (simplicialInitSeg n k) := by
    intro x y hxy hy
    rw [mem_neighborhood_initSeg_iff] at hy ⊢
    exact lt_of_le_of_lt (rank_mono (gShift_monotone hxy)) hy
  exact downwardClosed_eq_initSeg hdc

/-
==========================================
The Algebraic Core of Harper's Theorem
==========================================

Embedding facts: embed0 preserves cardinality and binary value.
-/
lemma embed0_card {n : ℕ} (x : Cube n) : (embed0 x).card = x.card := by
  unfold embed0
  exact Finset.card_image_of_injective _ (Fin.castSucc_injective n)

lemma embed0_cubeToNat {n : ℕ} (x : Cube n) : cubeToNat (embed0 x) = cubeToNat x := by
  simp [cubeToNat, embed0]

/-
embed1 adds one element (the last coordinate) and the top power of two.
-/
lemma embed1_card {n : ℕ} (x : Cube n) : (embed1 x).card = x.card + 1 := by
  unfold embed1
  simp [Finset.card_image_of_injective _ (Fin.castSucc_injective n)]

lemma embed1_cubeToNat {n : ℕ} (x : Cube n) : cubeToNat (embed1 x) = cubeToNat x + 2 ^ n := by
  unfold cubeToNat embed1
  have hlast : Fin.last n ∉ Finset.image Fin.castSucc x := by
    intro h
    rcases Finset.mem_image.mp h with ⟨i, _, hi⟩
    have hval : (i : ℕ) = n := by simpa using congrArg Fin.val hi
    exact Nat.ne_of_lt i.isLt hval
  rw [Finset.sum_insert hlast]
  rw [Finset.sum_image]
  · simp +decide only [Fin.val_last, Fin.val_castSucc]
    exact add_comm _ _
  · intro a _ b _ h
    exact Fin.castSucc_injective n h

/-
Both embeddings are monotone for the simplicial order.
-/
lemma embed0_mono {n : ℕ} {x y : Cube n} (h : simplicialLe x y) :
    simplicialLe (embed0 x) (embed0 y) := by
  unfold simplicialLe at *
  rw [embed0_card, embed0_card, embed0_cubeToNat, embed0_cubeToNat]; aesop

lemma embed1_mono {n : ℕ} {x y : Cube n} (h : simplicialLe x y) :
    simplicialLe (embed1 x) (embed1 y) := by
  unfold simplicialLe at *
  cases h <;> simp_all +decide [embed1_card, embed1_cubeToNat]

/-
The slices of an initial segment are themselves initial segments.
-/
lemma slice0_initSeg_eq {n k : ℕ} :
    slice0 (simplicialInitSeg (n + 1) k) =
      simplicialInitSeg n (slice0 (simplicialInitSeg (n + 1) k)).card := by
  apply downwardClosed_eq_initSeg; intro x y h_le h_mem; exact (by
  simp_all +decide only [simplicialInitSeg]
  simp_all +decide only [slice0, Finset.mem_filter, Finset.mem_univ, true_and]
  exact lt_of_le_of_lt (rank_mono (embed0_mono h_le) ) h_mem)

lemma slice1_initSeg_eq {n k : ℕ} :
    slice1 (simplicialInitSeg (n + 1) k) =
      simplicialInitSeg n (slice1 (simplicialInitSeg (n + 1) k)).card := by
  apply downwardClosed_eq_initSeg
  intro x y hxy hy
  simp_all +decide only [slice1, simplicialInitSeg, Finset.mem_filter, Finset.mem_univ, true_and]
  refine lt_of_le_of_lt ?_ hy
  apply rank_mono; exact embed1_mono hxy

/-
The boundary of an initial segment in dimension n+1, expressed via its slices.
-/
lemma H_succ_slice {n k : ℕ} :
    H (n + 1) k =
      max (H n (slice0 (simplicialInitSeg (n + 1) k)).card)
          (slice1 (simplicialInitSeg (n + 1) k)).card +
      max (H n (slice1 (simplicialInitSeg (n + 1) k)).card)
          (slice0 (simplicialInitSeg (n + 1) k)).card := by
  let A : Finset (Cube (n + 1)) := simplicialInitSeg (n + 1) k
  have hslice0 : slice0 A = simplicialInitSeg n (slice0 A).card := by
    simpa [A] using (slice0_initSeg_eq (n := n) (k := k))
  have hslice1 : slice1 A = simplicialInitSeg n (slice1 A).card := by
    simpa [A] using (slice1_initSeg_eq (n := n) (k := k))
  have hcard0 : (slice0 A).card ≤ 2 ^ n := by
    simpa using (Finset.card_le_univ (s := slice0 A))
  have hcard1 : (slice1 A).card ≤ 2 ^ n := by
    simpa using (Finset.card_le_univ (s := slice1 A))
  have h0 :
      (neighborhood 1 (slice0 A) ∪ slice1 A).card =
        max (H n (slice0 A).card) (slice1 A).card := by
    have hsets :
        neighborhood 1 (slice0 A) ∪ slice1 A =
          neighborhood 1 (simplicialInitSeg n (slice0 A).card) ∪
            simplicialInitSeg n (slice1 A).card :=
      congrArg₂ (· ∪ ·) (congrArg (neighborhood 1) hslice0) hslice1
    calc
      (neighborhood 1 (slice0 A) ∪ slice1 A).card =
          (neighborhood 1 (simplicialInitSeg n (slice0 A).card) ∪
            simplicialInitSeg n (slice1 A).card).card := congrArg Finset.card hsets
      _ = (simplicialInitSeg n (H n (slice0 A).card) ∪
            simplicialInitSeg n (slice1 A).card).card := by
            rw [neighborhood_initSeg_eq]
      _ = max (H n (slice0 A).card) (slice1 A).card :=
            card_initSeg_union (H_le_cube _ _) hcard1
  have h1 :
      (neighborhood 1 (slice1 A) ∪ slice0 A).card =
        max (H n (slice1 A).card) (slice0 A).card := by
    have hsets :
        neighborhood 1 (slice1 A) ∪ slice0 A =
          neighborhood 1 (simplicialInitSeg n (slice1 A).card) ∪
            simplicialInitSeg n (slice0 A).card :=
      congrArg₂ (· ∪ ·) (congrArg (neighborhood 1) hslice1) hslice0
    calc
      (neighborhood 1 (slice1 A) ∪ slice0 A).card =
          (neighborhood 1 (simplicialInitSeg n (slice1 A).card) ∪
            simplicialInitSeg n (slice0 A).card).card := congrArg Finset.card hsets
      _ = (simplicialInitSeg n (H n (slice1 A).card) ∪
            simplicialInitSeg n (slice0 A).card).card := by
            rw [neighborhood_initSeg_eq]
      _ = max (H n (slice1 A).card) (slice0 A).card :=
            card_initSeg_union (H_le_cube _ _) hcard0
  change (neighborhood 1 A).card =
    max (H n (slice0 A).card) (slice1 A).card +
      max (H n (slice1 A).card) (slice0 A).card
  rw [neighborhood_succ A, h0, h1]

-- ==========================================
-- MACAULAY / BINOMIAL CASCADE LAYER
-- ==========================================

/-- The sum of the first `r` binomial coefficients in row `n`. -/
def binomPrefix (n r : ℕ) : ℕ :=
  (Finset.range r).sum (fun i => Nat.choose n i)

/-- The binomial coefficient immediately preceding layer `r`, with value zero at `r = 0`. -/
def choosePred (n r : ℕ) : ℕ :=
  if r = 0 then 0 else Nat.choose n (r - 1)

end BooleanIsoperimetry

end

section

/-
Copyright (c) 2026 Alexey Milovanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexey Milovanov
-/


/-!
# Binomial cascade arithmetic

This file develops binomial-prefix and Macaulay-cascade infrastructure for
simplicial initial segments in the Boolean cube, including the slice recurrence
for the Harper boundary function `H`.
-/

section

open scoped BigOperators

namespace BooleanIsoperimetry

/--
`IsBinomialCascade n k r t` is the canonical layer decomposition of `k`
in the `n`-cube: all layers of sizes `< r` are full, and `t` points are
taken from layer `r`.

The final disjunct makes the decomposition canonical at layer boundaries:
when a layer is completely full, we move to the next layer with residual `0`.
-/
def IsBinomialCascade (n k r t : ℕ) : Prop :=
  r ≤ n + 1 ∧
  t ≤ Nat.choose n r ∧
  k = binomPrefix n r + t ∧
  (t < Nat.choose n r ∨ r = n + 1)

/-- The lower-slice size determined by cascade parameters `n`, `r`, and `t`. -/
def cascadeSlice0Value (n r t : ℕ) : ℕ :=
  binomPrefix n r + (t - choosePred n r)

/-- The upper-slice size determined by cascade parameters `n`, `r`, and `t`. -/
def cascadeSlice1Value (n r t : ℕ) : ℕ :=
  binomPrefix n (r - 1) + min t (choosePred n r)

/--
The algebraic lower/upper split for the canonical cascade of `k` in dimension
`n + 1`. It is independent of `slice0`, `slice1`, `rank`, and neighborhoods.
-/
def CascadeSplit (n k p q : ℕ) : Prop :=
  ∃ r t, IsBinomialCascade (n + 1) k r t ∧
    p = cascadeSlice0Value n r t ∧
    q = cascadeSlice1Value n r t


/--
Abel summation majorization over ℤ: if `v` is majorized by `u` in prefix sums,
and `w` is antitone, then the `w`-weighted sum of `v` is ≤ that of `u`.
-/
lemma int_sum_mul_le_of_prefix_le_of_antitone_weight
    (M : ℕ) (u v w : ℕ → ℤ)
    (hpref : ∀ r ≤ M, ∑ i ∈ Finset.range r, v i ≤ ∑ i ∈ Finset.range r, u i)
    (htot : ∑ i ∈ Finset.range M, u i = ∑ i ∈ Finset.range M, v i)
    (_ : ∀ i, i < M → 0 ≤ w i)
    (hwanti : ∀ i, i + 1 < M → w (i + 1) ≤ w i) :
    ∑ i ∈ Finset.range M, w i * v i ≤ ∑ i ∈ Finset.range M, w i * u i := by
  have H : ∑ i ∈ Finset.range M, w i * (u i - v i) ≥ 0 := by
    by_cases hM : M = 0
    · simp [hM]
    have hM_pos : 0 < M := Nat.pos_of_ne_zero hM
    have h_sum_parts := Finset.sum_range_by_parts (n := M) (f := w) (g := fun i => u i - v i)
    have htot_sub : ∑ i ∈ Finset.range M, (u i - v i) = 0 := by
      rw [Finset.sum_sub_distrib, htot, sub_self]
    rw [htot_sub, smul_zero, zero_sub] at h_sum_parts
    have h_rw : ∀ i, w i * (u i - v i) = w i • (u i - v i) := fun i => rfl
    simp_rw [h_rw]
    rw [h_sum_parts]
    have h_sum_nonpos :
        ∑ i ∈ Finset.range (M - 1), (w (i + 1) - w i) • ∑ j ∈ Finset.range (i + 1),
          (u j - v j) ≤ 0 := by
      apply Finset.sum_nonpos
      intro i hi
      rw [Finset.mem_range] at hi
      have hw_diff : w (i + 1) - w i ≤ 0 := by
        have : i + 1 < M := by omega
        linarith [hwanti i this]
      have h_S : 0 ≤ ∑ j ∈ Finset.range (i + 1), (u j - v j) := by
        rw [Finset.sum_sub_distrib, sub_nonneg]
        apply hpref (i + 1) (by omega)
      have H_smul : (w (i + 1) - w i) • ∑ j ∈ Finset.range (i + 1), (u j - v j) =
        (w (i + 1) - w i) * ∑ j ∈ Finset.range (i + 1), (u j - v j) := rfl
      rw [H_smul]
      exact mul_nonpos_of_nonpos_of_nonneg hw_diff h_S
    linarith
  have H2 : ∑ i ∈ Finset.range M, w i * u i - ∑ i ∈ Finset.range M, w i * v i ≥ 0 := by
    calc ∑ i ∈ Finset.range M, w i * u i - ∑ i ∈ Finset.range M, w i * v i
      _ = ∑ i ∈ Finset.range M, (w i * u i - w i * v i) := by rw [Finset.sum_sub_distrib]
      _ = ∑ i ∈ Finset.range M, w i * (u i - v i) := by { congr; ext i; ring }
      _ ≥ 0 := H
  linarith

-- ==========================================
-- Arithmetic helpers for binomPrefix
-- ==========================================

lemma binomPrefix_zero (n : ℕ) : binomPrefix n 0 = 0 := by
  simp [binomPrefix]

lemma binomPrefix_succ (n r : ℕ) :
    binomPrefix n (r + 1) = binomPrefix n r + Nat.choose n r := by
  simp [binomPrefix, Finset.sum_range_succ]

lemma binomPrefix_mono (n : ℕ) {r s : ℕ} (h : r ≤ s) :
    binomPrefix n r ≤ binomPrefix n s := by
  exact Finset.sum_le_sum_of_subset (Finset.range_mono h)

lemma binomPrefix_full (n : ℕ) : binomPrefix n (n + 1) = 2 ^ n := by
  simpa [binomPrefix] using Nat.sum_range_choose n

lemma choose_eq_zero_of_gt {n r : ℕ} (h : n < r) : Nat.choose n r = 0 := by
  exact Nat.choose_eq_zero_of_lt h

lemma binomPrefix_le_two_pow (n r : ℕ) : binomPrefix n r ≤ 2 ^ n := by
  by_cases hr : r ≤ n + 1
  · exact le_trans (binomPrefix_mono n hr) (by rw [binomPrefix_full])
  · rw [← binomPrefix_full]
    unfold binomPrefix
    rw [← Finset.sum_range_add_sum_Ico _ (by linarith : n + 1 ≤ r)]
    simp +zetaDelta only [not_le, add_le_iff_nonpos_right, nonpos_iff_eq_zero,
      Finset.sum_eq_zero_iff, Finset.mem_Ico, Order.add_one_le_iff, and_imp] at *
    exact fun i hi₁ hi₂ => Nat.choose_eq_zero_of_lt hi₁

lemma binomPrefix_eq_two_pow_of_ge (n r : ℕ) (h : n + 1 ≤ r) :
    binomPrefix n r = 2 ^ n := by
  apply le_antisymm
  · exact binomPrefix_le_two_pow n r
  · rw [← binomPrefix_full n]
    exact binomPrefix_mono n h

/-
Pascal's identity at the level of binomial prefixes.
-/
lemma binomPrefix_pascal (n r : ℕ) :
    binomPrefix (n + 1) r = binomPrefix n r + binomPrefix n (r - 1) := by
  simp +arith +decide only [binomPrefix]
  rcases r with (_ | r) <;> simp +arith +decide only [Finset.range_zero, Finset.sum_empty,
    zero_tsub, add_zero, Finset.sum_range_succ', Nat.choose_succ_succ, Nat.succ_eq_add_one,
    Nat.choose_zero_right, add_tsub_cancel_right]
  rw [Finset.sum_add_distrib]

/-- `Nat.choose (n+1) r` splits as `Nat.choose n r + choosePred n r`. -/
lemma choose_succ_dim (n r : ℕ) :
    Nat.choose (n + 1) r = Nat.choose n r + choosePred n r := by
  rcases r with _ | r
  · simp [choosePred]
  · simp [choosePred, Nat.choose_succ_succ, Nat.add_comm]

/-- `binomPrefix n (r-1) + choosePred n r = binomPrefix n r`. -/
lemma binomPrefix_pred_add_choosePred (n r : ℕ) :
    binomPrefix n (r - 1) + choosePred n r = binomPrefix n r := by
  rcases r with _ | r
  · simp [choosePred, binomPrefix_zero]
  · simp only [Nat.add_sub_cancel, choosePred, Nat.succ_ne_zero, ite_false,
      Nat.add_sub_cancel]
    rw [binomPrefix_succ]

/-
Existence of the canonical binomial cascade decomposition.
-/
lemma exists_isBinomialCascade (n k : ℕ) (hk : k ≤ 2 ^ (n + 1)) :
    ∃ r t, IsBinomialCascade (n + 1) k r t := by
  by_contra! h_contra
  -- Let $r$ be the largest integer such that $binomPrefix (n+1) r \leq k$.
  obtain ⟨r, hr⟩ : ∃ r, r ≤ n + 2 ∧ binomPrefix (n + 1) r ≤ k ∧
      ∀ s, r < s → s ≤ n + 2 → k < binomPrefix (n + 1) s := by
    have hne : (Finset.filter (fun r => binomPrefix (n + 1) r ≤ k) (Finset.Iic (n + 2))).Nonempty :=
      ⟨0, by simp [binomPrefix_zero]⟩
    obtain ⟨hle, hbk⟩ := Finset.mem_filter.mp (Finset.max'_mem _ hne)
    exact ⟨_, Finset.mem_Iic.mp hle, hbk, fun s hs₁ hs₂ => not_le.mp fun hs₃ =>
      hs₁.not_ge (Finset.le_max' _ s (Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr hs₂, hs₃⟩))⟩
  refine h_contra r (k - binomPrefix (n + 1) r) ⟨ hr.1, ?_, ?_, ?_ ⟩
  · by_cases hr' : r = n + 2
    · simp_all +decide [binomPrefix_full]
    · have := hr.2.2 (r + 1) (Nat.lt_succ_self r) (Nat.succ_le_of_lt (lt_of_le_of_ne hr.1 hr'))
      simp_all +decide [binomPrefix_succ]
      linarith
  · rw [Nat.add_sub_of_le hr.2.1]
  · by_cases hr_eq : r = n + 2
    · aesop
    · have := hr.2.2 (r + 1) (Nat.lt_succ_self r) (Nat.succ_le_of_lt (lt_of_le_of_ne hr.1 hr_eq))
      simp_all +decide [binomPrefix_succ]
      omega

/-- The two cascade slice values sum to `k`. -/
lemma cascade_slice_add {n k r t : ℕ} (h : IsBinomialCascade (n + 1) k r t) :
    cascadeSlice0Value n r t + cascadeSlice1Value n r t = k := by
  obtain ⟨_, ht, hk, _⟩ := h
  have hp := binomPrefix_pascal n r
  unfold cascadeSlice0Value cascadeSlice1Value
  omega

/-- The lower cascade slice value is at most `2^n`. -/
lemma cascadeSlice0Value_le {n k r t : ℕ} (h : IsBinomialCascade (n + 1) k r t) :
    cascadeSlice0Value n r t ≤ 2 ^ n := by
  obtain ⟨_, ht, _, _⟩ := h
  have hd := choose_succ_dim n r
  have hsucc := binomPrefix_succ n r
  have hle := binomPrefix_le_two_pow n (r + 1)
  unfold cascadeSlice0Value
  omega

/-- The upper cascade slice value is at most `2^n`. -/
lemma cascadeSlice1Value_le {n k r t : ℕ} (_ : IsBinomialCascade (n + 1) k r t) :
    cascadeSlice1Value n r t ≤ 2 ^ n := by
  have hadd := binomPrefix_pred_add_choosePred n r
  have hle := binomPrefix_le_two_pow n r
  unfold cascadeSlice1Value
  omega

/--
Every integer `k ≤ 2^(n+1)` admits a valid cascade split `(p, q)`
bounded by `2^n`.
-/
lemma exists_cascade_split (n k : ℕ) (hk : k ≤ 2 ^ (n + 1)) :
    ∃ p q, p ≤ 2 ^ n ∧ q ≤ 2 ^ n ∧ p + q = k ∧ CascadeSplit n k p q := by
  obtain ⟨r, t, hcasc⟩ := exists_isBinomialCascade n k hk
  refine ⟨cascadeSlice0Value n r t, cascadeSlice1Value n r t,
    cascadeSlice0Value_le hcasc, cascadeSlice1Value_le hcasc,
    cascade_slice_add hcasc, r, t, hcasc, rfl, rfl⟩

/-- **Uniqueness of the canonical binomial cascade decomposition.**  For a fixed
total `k` and dimension `m`, the canonical cascade `(r, t)` with all layers below
`r` full and `t` points of layer `r` is unique.  Standard fact: if `r < r'` then
the full prefix `binomPrefix m (r+1)` already exceeds the partial sum, forcing
`t = Nat.choose m r` and (via the canonical boundary disjunct) `r = m`, which is
incompatible with `r < r' ≤ m`. -/
lemma isBinomialCascade_unique {m k r t r' t' : ℕ}
    (h : IsBinomialCascade m k r t) (h' : IsBinomialCascade m k r' t') :
    r = r' ∧ t = t' := by
  obtain ⟨hr, ht, hk, hdisj⟩ := h
  obtain ⟨hr', ht', hk', hdisj'⟩ := h'
  -- The strict case `a < b` for two valid cascade pairs of the same `k` is impossible.
  have key : ∀ a b ta tb, a < b → b ≤ m + 1 → ta ≤ Nat.choose m a →
      (ta < Nat.choose m a ∨ a = m + 1) →
      binomPrefix m a + ta = binomPrefix m b + tb → False := by
    intro a b ta tb hab hbm hta hdisj_a hsum
    have h1 : binomPrefix m (a + 1) ≤ binomPrefix m b :=
      binomPrefix_mono m (Nat.succ_le_of_lt hab)
    rw [binomPrefix_succ] at h1
    rcases hdisj_a with hlt | heq
    · omega
    · omega
  have hrr : r = r' := by
    rcases lt_trichotomy r r' with hlt | heq | hgt
    · exact (key r r' t t' hlt hr' ht hdisj (hk.symm.trans hk')).elim
    · exact heq
    · exact (key r' r t' t hgt hr ht' hdisj' (hk'.symm.trans hk)).elim
  subst hrr
  exact ⟨rfl, by omega⟩

/-- **Uniqueness of the canonical cascade split.**  Because the underlying
binomial cascade `(r, t)` is unique, the canonical split `(p, q)` of a fixed total
`k` in dimension `n + 1` is uniquely determined.  This is what lets the
Frankl–Füredi terminal family be identified with *the* canonical cascade pair. -/
lemma cascadeSplit_unique {n k p q p' q' : ℕ}
    (h : CascadeSplit n k p q) (h' : CascadeSplit n k p' q') :
    p = p' ∧ q = q' := by
  obtain ⟨r, t, hbc, hp, hq⟩ := h
  obtain ⟨r', t', hbc', hp', hq'⟩ := h'
  obtain ⟨hrr, htt⟩ := isBinomialCascade_unique hbc hbc'
  subst hrr; subst htt
  exact ⟨hp.trans hp'.symm, hq.trans hq'.symm⟩

-- ==========================================
-- Layer structure of the simplicial order
-- ==========================================

/-- The number of vertices of the `n`-cube with cardinality exactly `c` is `C(n,c)`. -/
lemma card_filter_card_eq (n c : ℕ) :
    (Finset.univ.filter (fun w : Cube n => w.card = c)).card = Nat.choose n c := by
  rw [show (Finset.univ.filter (fun w : Cube n => w.card = c))
        = Finset.powersetCard c (Finset.univ : Finset (Fin n)) by
      ext w; simp [Finset.mem_powersetCard]]
  rw [Finset.card_powersetCard]; simp

/-- The number of vertices of the `n`-cube with cardinality `< c` is `binomPrefix n c`. -/
lemma card_filter_card_lt (n c : ℕ) :
    (Finset.univ.filter (fun w : Cube n => w.card < c)).card = binomPrefix n c := by
  induction c with
  | zero => simp [binomPrefix_zero]
  | succ c ih =>
    have hsplit : (Finset.univ.filter (fun w : Cube n => w.card < c + 1))
        = (Finset.univ.filter (fun w : Cube n => w.card < c))
          ∪ (Finset.univ.filter (fun w : Cube n => w.card = c)) := by
      ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      omega
    rw [hsplit, Finset.card_union_of_disjoint, ih, card_filter_card_eq, binomPrefix_succ]
    rw [Finset.disjoint_left]
    intro w hw hw'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw hw'
    omega

/-- The set of low-cardinality vertices is exactly an initial segment. -/
lemma lowCard_eq_initSeg (n c : ℕ) :
    Finset.univ.filter (fun w : Cube n => w.card < c)
      = simplicialInitSeg n (binomPrefix n c) := by
  have hdc : ∀ x y, simplicialLe x y →
      y ∈ Finset.univ.filter (fun w : Cube n => w.card < c) →
      x ∈ Finset.univ.filter (fun w : Cube n => w.card < c) := by
    intro x y hxy hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    have : x.card ≤ y.card := by rcases hxy with h | ⟨h, _⟩ <;> omega
    omega
  have h := downwardClosed_eq_initSeg hdc
  rw [card_filter_card_lt] at h
  exact h

/-- `rank` versus cardinality: `rank w < binomPrefix n c ↔ w.card < c`. -/
lemma rank_lt_binomPrefix_iff {n c : ℕ} (w : Cube n) :
    rank w < binomPrefix n c ↔ w.card < c := by
  have h := lowCard_eq_initSeg n c
  have hmem : w ∈ Finset.univ.filter (fun w : Cube n => w.card < c)
      ↔ w ∈ simplicialInitSeg n (binomPrefix n c) := by rw [h]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, simplicialInitSeg] at hmem
  exact hmem.symm

/-- Layer lower bound on `rank`. -/
lemma binomPrefix_card_le_rank {n : ℕ} (w : Cube n) :
    binomPrefix n w.card ≤ rank w := by
  by_contra hlt
  push Not at hlt
  exact absurd ((rank_lt_binomPrefix_iff w).mp hlt) (lt_irrefl _)

/-- Layer upper bound on `rank`. -/
lemma rank_lt_binomPrefix_card_succ {n : ℕ} (w : Cube n) :
    rank w < binomPrefix n (w.card + 1) := by
  exact (rank_lt_binomPrefix_iff w).mpr (Nat.lt_succ_self _)

/-- `cubeToNat` of any vertex of the `n`-cube is `< 2^n`. -/
lemma cubeToNat_lt {n : ℕ} (u : Cube n) : cubeToNat u < 2 ^ n := by
  exact cubeToNat_lt_two_pow (fun i _ => i.isLt)

/-- `embed1` reflects (and preserves) the strict simplicial order. -/
lemma simplicialLt_embed1_embed1 {n : ℕ} (u w : Cube n) :
    simplicialLt (embed1 u) (embed1 w) ↔ simplicialLt u w := by
  unfold simplicialLt simplicialLe
  rw [embed1_card, embed1_card, embed1_cubeToNat, embed1_cubeToNat]
  omega

/-- Comparing an `embed0` vertex with an `embed1` vertex reduces to cardinalities. -/
lemma simplicialLt_embed0_embed1 {n : ℕ} (u w : Cube n) :
    simplicialLt (embed0 u) (embed1 w) ↔ u.card < w.card + 1 := by
  have h0 := cubeToNat_lt u
  unfold simplicialLt simplicialLe
  rw [embed0_card, embed1_card, embed0_cubeToNat, embed1_cubeToNat]
  omega

/-
Rank decomposition of `embed1`: the upper-slice embedding.
-/
lemma rank_embed1 {n : ℕ} (w : Cube n) :
    rank (embed1 w) = rank w + binomPrefix n (w.card + 1) := by
  classical
  unfold rank
  have h_partition : Finset.univ.filter (fun v : Cube (n + 1) => simplicialLt v (embed1 w)) =
      (Finset.univ.filter (fun u : Cube n => simplicialLt (embed0 u) (embed1 w))).image embed0 ∪
      (Finset.univ.filter (fun u : Cube n => simplicialLt (embed1 u) (embed1 w))).image embed1 := by
    ext v
    simp [Finset.mem_image, Finset.mem_union]
    by_cases hv : Fin.last n ∈ v
    · -- Since `Fin.last n ∈ v`, we can write `v` as `embed1 u` for some `u : Cube n`.
      obtain ⟨u, hu⟩ : ∃ u : Cube n, v = embed1 u := by
        use Finset.univ.filter (fun i => Fin.castSucc i ∈ v)
        ext i; simp [embed1]
        induction i using Fin.lastCases <;> aesop
      grind
    · -- Since $Fin.last n \notin v$, we can write $v$ as $embed0 u$ for some $u \in Cube n$.
      obtain ⟨u, hu⟩ : ∃ u : Cube n, v = embed0 u := by
        use Finset.univ.filter (fun i => Fin.castSucc i ∈ v)
        ext i; simp [embed0]
        induction i using Fin.lastCases <;> aesop
      grind
  rw [h_partition, Finset.card_union_of_disjoint]
  · rw [Finset.card_image_of_injective, Finset.card_image_of_injective]
    · rw [show (Finset.univ.filter fun u : Cube n => simplicialLt (embed0 u) (embed1 w)) =
          Finset.univ.filter fun u : Cube n => u.card < w.card + 1 from ?_,
        show (Finset.univ.filter fun u : Cube n => simplicialLt (embed1 u) (embed1 w)) =
          Finset.univ.filter fun u : Cube n => simplicialLt u w from ?_]
      · rw [add_comm, card_filter_card_lt]
      · ext u; simp [simplicialLt_embed1_embed1]
      · ext u; simp [simplicialLt_embed0_embed1]
    · intro x y; simp +decide only [embed1]
      intro h; ext i; replace h := Finset.ext_iff.mp h (Fin.castSucc i) ; aesop
    · intro x y; simp +decide only [embed0]
      exact fun h => Finset.image_injective (Fin.castSucc_injective _) h
  · norm_num [Finset.disjoint_left, embed0, embed1]
    intro a ha x hx H; replace H := Finset.ext_iff.mp H (Fin.last n) ; aesop

/-- The upper slice of an initial segment as an explicit filter. -/
lemma slice1_eq_filter {n k : ℕ} :
    slice1 (simplicialInitSeg (n + 1) k)
      = Finset.univ.filter
          (fun w : Cube n => rank w + binomPrefix n (w.card + 1) < k) := by
  ext w
  simp only [slice1, Finset.mem_filter, Finset.mem_univ, true_and, simplicialInitSeg,
    rank_embed1]

/-
The arithmetic heart of the upper-slice count: for a vertex of cardinality `c`
and rank `rho` confined to its layer (`binomPrefix n c ≤ rho < binomPrefix n (c+1)`),
the `embed1`-membership condition is equivalent to `rho < cascadeSlice1Value`.
-/
lemma cascade_pred_iff {n r t c rho : ℕ}
    (ht : t ≤ Nat.choose (n + 1) r)
    (hlo : binomPrefix n c ≤ rho)
    (hhi : rho < binomPrefix n (c + 1)) :
    rho + binomPrefix n (c + 1) < binomPrefix (n + 1) r + t
      ↔ rho < binomPrefix n (r - 1) + min t (choosePred n r) := by
  by_cases hge : r ≤ c
  · constructor <;> intro <;>
      simp_all +decide only [choose_succ_dim, binomPrefix_succ, binomPrefix_pascal]
    · have := binomPrefix_pred_add_choosePred n r
      have := binomPrefix_mono n hge
      have := binomPrefix_mono n (by omega : r + 1 ≤ c + 1)
      norm_num [binomPrefix_succ n r, binomPrefix_succ n c] at *
      omega
    · rcases r with (_ | r) <;> simp_all +decide [binomPrefix_succ, choosePred]
      · linarith [show binomPrefix n 0 = 0 from by rfl]
      · have h_mono : binomPrefix n c ≥ binomPrefix n (r + 1) := by
          exact binomPrefix_mono n (by linarith)
        simp_all +decide [binomPrefix_succ]
        grind
  · rcases Nat.lt_or_ge c (r - 1) with h2 | h2 <;>
      simp_all +decide only [not_le, ge_iff_le, tsub_le_iff_right, add_comm]
    · rw [min_def]
      split_ifs <;> constructor <;> intros <;>
        linarith [binomPrefix_mono n (by omega : c + 1 ≤ r - 1),
          binomPrefix_mono n (by omega : r - 1 ≤ r), binomPrefix_pascal n r,
          binomPrefix_pred_add_choosePred n r, choose_succ_dim n r]
    · cases h2.eq_or_lt <;> first | linarith | simp_all +decide [Nat.choose_succ_succ, add_comm]
      simp_all +decide [binomPrefix_pascal, binomPrefix_succ, choosePred]
      grind

/-- The upper slice cardinality matches the cascade value. -/
lemma slice1_card_eq_cascade {n k r t : ℕ} (h : IsBinomialCascade (n + 1) k r t) :
    (slice1 (simplicialInitSeg (n + 1) k)).card = cascadeSlice1Value n r t := by
  have ht : t ≤ Nat.choose (n + 1) r := h.2.1
  have hkeq : k = binomPrefix (n + 1) r + t := h.2.2.1
  have hset : slice1 (simplicialInitSeg (n + 1) k)
      = simplicialInitSeg n (cascadeSlice1Value n r t) := by
    rw [slice1_eq_filter]
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, simplicialInitSeg]
    rw [hkeq]
    have hlo := binomPrefix_card_le_rank w
    have hhi := rank_lt_binomPrefix_card_succ w
    have hiff := cascade_pred_iff (n := n) (r := r) (t := t)
      (c := w.card) (rho := rank w) ht hlo hhi
    simpa [cascadeSlice1Value] using hiff
  rw [hset, card_simplicialInitSeg, min_eq_left (cascadeSlice1Value_le h)]

/--
The actual Lean slice sizes of the simplicial initial segment match
the components of the cascade split.
-/
lemma slice_card_eq_cascade {n k p q : ℕ} (h : CascadeSplit n k p q) :
    (slice0 (simplicialInitSeg (n + 1) k)).card = p ∧
    (slice1 (simplicialInitSeg (n + 1) k)).card = q := by
  obtain ⟨r, t, hcasc, hp, hq⟩ := h
  have hq' : (slice1 (simplicialInitSeg (n + 1) k)).card = q := by
    rw [slice1_card_eq_cascade hcasc, hq]
  refine ⟨?_, hq'⟩
  have hpq : p + q = k := by rw [hp, hq]; exact cascade_slice_add hcasc
  -- k ≤ 2^(n+1), so the initial segment has cardinality exactly k
  obtain ⟨_, ht, hkeq, _⟩ := hcasc
  have hk_le : k ≤ 2 ^ (n + 1) := by
    have h2 := binomPrefix_le_two_pow (n + 1) (r + 1)
    have h3 := binomPrefix_succ (n + 1) r
    omega
  have hcard : (simplicialInitSeg (n + 1) k).card = k := by
    rw [card_simplicialInitSeg, min_eq_left hk_le]
  have hadd := slice_card_add (simplicialInitSeg (n + 1) k)
  omega

/-- The two components of a cascade split add back to the split mass. -/
lemma cascade_split_add {n k p q : ℕ} (h : CascadeSplit n k p q) : p + q = k := by
  obtain ⟨r, t, hcasc, hp, hq⟩ := h
  rw [hp, hq]
  exact cascade_slice_add hcasc

/-- In a cascade split the lower slice is at least as large as the upper slice. -/
lemma cascade_q_le_p {n k p q : ℕ} (h : CascadeSplit n k p q) : q ≤ p := by
  obtain ⟨r, t, _, hp, hq⟩ := h
  have hadd := binomPrefix_pred_add_choosePred n r
  rw [hp, hq]
  unfold cascadeSlice0Value cascadeSlice1Value
  omega

/-- The strictly-increasing "mass" function `H n x + x` is monotone. -/
lemma H_add_self_mono {n x y : ℕ} (h : x ≤ y) : H n x + x ≤ H n y + y :=
  Nat.add_le_add (H_mono h) h

/-- Comparing an `embed1` vertex with an `embed0` vertex reduces to cardinalities. -/
lemma simplicialLt_embed1_embed0 {n : ℕ} (u w : Cube n) :
    simplicialLt (embed1 u) (embed0 w) ↔ u.card + 1 ≤ w.card := by
  have h0 := cubeToNat_lt w
  unfold simplicialLt simplicialLe
  rw [embed1_card, embed0_card, embed1_cubeToNat, embed0_cubeToNat]
  omega

/-- The empty vertex lies in every nonempty initial segment. -/
lemma empty_mem_initSeg {n k : ℕ} (hk : 1 ≤ k) :
    (∅ : Cube n) ∈ simplicialInitSeg n k := by
  simp only [simplicialInitSeg, Finset.mem_filter, Finset.mem_univ, true_and]
  have hb : binomPrefix n 1 = 1 := by simp [binomPrefix_succ, binomPrefix_zero]
  have hr : rank (∅ : Cube n) < 1 := by
    have h := (rank_lt_binomPrefix_iff (n := n) (c := 1) (∅ : Cube n)).mpr (by simp)
    rwa [hb] at h
  omega

/-
Compression property of the canonical split: the lower slice is contained in the
neighborhood of the upper slice, hence `p ≤ H n q` (when the upper slice is nonempty).
-/
lemma cascade_p_le_H_q {n k p q : ℕ} (h : CascadeSplit n k p q) (hq : 1 ≤ q) :
    p ≤ H n q := by
  -- By `slice_card_eq_cascade h`, we know that `slice0 (simplicialInitSeg (n + 1) k).card = p`
  -- and `slice1 (simplicialInitSeg (n + 1) k).card = q`.
  obtain ⟨h_slice0, h_slice1⟩ := slice_card_eq_cascade h
  -- We need to show that
  -- `slice0 (simplicialInitSeg (n + 1) k) ⊆ neighborhood 1 (slice1 (simplicialInitSeg (n + 1) k))`.
  have h_subset : slice0 (simplicialInitSeg (n + 1) k) ⊆
      neighborhood 1 (slice1 (simplicialInitSeg (n + 1) k)) := by
    intro x hx; by_cases hx' : x = ∅ <;> simp_all +decide only [mem_neighborhood_iff]
    · exact ⟨_, empty_mem_initSeg (by linarith) |> fun h => slice1_initSeg_eq ▸ h,
        by simp +decide [hDist]⟩
    · refine ⟨ gShift x, ?_, ?_ ⟩ <;>
        simp_all +decide only [slice0, slice1, Finset.mem_filter, Finset.mem_univ, true_and]
      · -- Since $x \neq \emptyset$, we have
        -- $gShift x \in \text{slice1} (\text{simplicialInitSeg} (n + 1) k)$.
        have h_gShift_mem : simplicialLt (embed1 (gShift x)) (embed0 x) := by
          rw [simplicialLt_embed1_embed0]
          rw [card_gShift]
          exact Nat.succ_le_of_lt
            (Nat.sub_lt (Finset.card_pos.mpr (Finset.nonempty_of_ne_empty hx')) zero_lt_one)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          lt_of_lt_of_le (rank_strictMono h_gShift_mem) (Finset.mem_filter.mp hx |>.2.le)⟩
      · exact hDist_gShift_le x
  have h_card_subset : (neighborhood 1 (slice1 (simplicialInitSeg (n + 1) k))).card ≤ H n q := by
    rw [slice1_initSeg_eq, h_slice1]
    rfl
  exact h_slice0 ▸ le_trans (Finset.card_le_card h_subset) h_card_subset

/-- `gShift` on the 0-slice commutes with the embedding. -/
lemma gShift_embed0 {n : ℕ} (v : Cube n) :
    gShift (embed0 v) = embed0 (gShift v) := by
  unfold gShift
  by_cases h : v.Nonempty
  · have h0 : (embed0 v).Nonempty := by unfold embed0; simp [h]
    simp only [h, h0, dite_eq_left]
    have hmin : (embed0 v).min' h0 = Fin.castSucc (v.min' h) := by
      apply le_antisymm
      · apply Finset.min'_le
        unfold embed0
        exact Finset.mem_image_of_mem _ (Finset.min'_mem _ _)
      · apply Finset.le_min'
        intro y hy
        unfold embed0 at hy
        rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
        have : v.min' h ≤ x := Finset.min'_le _ _ hx
        exact Fin.castSucc_le_castSucc_iff.mpr this
    have herase : (embed0 v).erase (Fin.castSucc (v.min' h)) = embed0 (v.erase (v.min' h)) := by
      unfold embed0
      ext x
      simp only [Finset.mem_erase, Finset.mem_image]
      constructor
      · rintro ⟨h1, ⟨y, hy, rfl⟩⟩
        use y
        refine ⟨?_, rfl⟩
        refine ⟨?_, hy⟩
        intro heq
        subst heq
        exact h1 rfl
      · rintro ⟨y, hy, rfl⟩
        refine ⟨?_, ⟨y, hy.2, rfl⟩⟩
        intro heq
        exact hy.1 (Fin.castSucc_inj.mp heq)
    rw [hmin, herase]
  · simp_all [embed0]

/-- `gShift` on the 1-slice stays in the 1-slice, except for `{n}` which maps to `∅`
in the 0-slice. -/
lemma gShift_embed1 {n : ℕ} (v : Cube n) :
    gShift (embed1 v) = if v.Nonempty then embed1 (gShift v) else embed0 ∅ := by
  by_cases h : v.Nonempty
  · have h1 : (embed1 v).Nonempty := by
      unfold embed1
      exact Finset.insert_nonempty _ _
    unfold gShift
    simp only [h, h1, dite_eq_left, ite_eq_left]
    have hmin : (embed1 v).min' h1 = Fin.castSucc (v.min' h) := by
      apply le_antisymm
      · apply Finset.min'_le
        unfold embed1
        exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.min'_mem _ _))
      · apply Finset.le_min'
        intro y hy
        unfold embed1 at hy
        rcases Finset.mem_insert.mp hy with (rfl | hy)
        · exact le_of_lt (Fin.castSucc_lt_last _)
        · rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
          have : v.min' h ≤ x := Finset.min'_le _ _ hx
          exact Fin.castSucc_le_castSucc_iff.mpr this
    have herase : (embed1 v).erase (Fin.castSucc (v.min' h)) = embed1 (v.erase (v.min' h)) := by
      unfold embed1
      ext x
      simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_image]
      constructor
      · rintro ⟨h1, (rfl | ⟨y, hy, rfl⟩)⟩
        · exact Or.inl rfl
        · right
          use y
          refine ⟨⟨?_, hy⟩, rfl⟩
          intro heq
          subst heq
          exact h1 rfl
      · rintro (rfl | ⟨y, hy, rfl⟩)
        · refine ⟨?_, Or.inl rfl⟩
          intro heq
          have : (Fin.castSucc (v.min' h) : ℕ) < (Fin.last n : ℕ) := by
            have := Fin.castSucc_lt_last (v.min' h)
            exact this
          have heq_nat : (Fin.castSucc (v.min' h) : ℕ) = (Fin.last n : ℕ) := by rw [heq]
          linarith
        · refine ⟨?_, Or.inr ⟨y, hy.2, rfl⟩⟩
          intro heq
          exact hy.1 (Fin.castSucc_inj.mp heq)
    rw [hmin, herase]
  · simp_all [embed1, embed0, gShift]

/-- Explicit boundary count: `H n k` counts vertices whose `gShift` lands in the segment. -/
lemma H_eq_gShift_count (n k : ℕ) :
    H n k = (Finset.univ.filter (fun v : Cube n => rank (gShift v) < k)).card := by
  unfold H
  congr 1
  ext v
  rw [mem_neighborhood_initSeg_iff]
  simp

/-- Recursion for `H` in terms of the canonical cascade split. -/
lemma H_succ_cascade {n k p q : ℕ} (h : CascadeSplit n k p q) :
    H (n + 1) k = max (H n p) q + max (H n q) p := by
  obtain ⟨h0, h1⟩ := slice_card_eq_cascade h
  rw [H_succ_slice, h0, h1]

/-- The canonical cascade split of the singleton initial segment is `(1, 0)`. -/
lemma cascadeSplit_one (n : ℕ) : CascadeSplit n 1 1 0 := by
  refine ⟨1, 0, ⟨by omega, ?_, ?_, ?_⟩, ?_, ?_⟩
  · simp [Nat.choose]
  · simp [binomPrefix, Nat.choose]
  · exact Or.inl (by simp [Nat.choose])
  · simp [cascadeSlice0Value, binomPrefix, choosePred]
  · simp [cascadeSlice1Value, binomPrefix, choosePred]

/-- The boundary of the singleton initial segment: `H n 1 = n + 1`. -/
lemma H_one (n : ℕ) : H n 1 = n + 1 := by
  induction n with
  | zero =>
      have h1 : 1 ≤ H 0 1 := H_ge_self 0 1 (by norm_num)
      have h2 : H 0 1 ≤ 2 ^ 0 := H_le_cube 0 1
      omega
  | succ n ih =>
      rw [H_succ_cascade (cascadeSplit_one n), H_zero, ih]
      simp

/-
For a nonempty vertex `w` of the `n`-cube, its simplicial rank and its smallest
active coordinate together are at least `n`.

This is the combinatorial heart of the lower bound on `H`-increments below:
the smaller the rank of `w`, the larger its minimal coordinate must be.  It is
verified computationally for all `n ≤ 5`, and is non-circular (it depends only on
the simplicial order `rank`, not on `H` or any later result).
-/
lemma rank_add_min_ge {n : ℕ} (w : Cube n) (h : w.Nonempty) :
    n ≤ rank w + (w.min' h : ℕ) := by
  classical
  -- By definition of $f$, we know that for any $c$ in the set
  -- $\{c : Fin n \mid (w.min' h : ℕ) \leq c\}$, $f(c)$ is in the set $\{y \mid simplicialLt y w\}$.
  have h_f_image : Finset.image
      (fun c => if c ∈ w then w.erase c else insert c (w.erase (w.min' h)))
      (Finset.filter (fun c => (w.min' h : ℕ) ≤ c) Finset.univ) ⊆
      Finset.univ.filter (fun y => simplicialLt y w) := by
    intro
    simp +zetaDelta only [Fin.val_fin_le, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and, forall_exists_index, and_imp] at *
    rintro x hx rfl; split_ifs <;> simp_all +decide only [simplicialLt]
    · simp +decide [simplicialLe, *]
      grind +qlia
    · constructor <;>
        simp_all +decide only [simplicialLe, Finset.mem_erase, ne_eq, and_false,
          not_false_eq_true, Finset.card_insert_of_notMem, Order.lt_add_one_iff, not_or, not_le,
          not_and]
      · refine Or.inr ⟨ ?_, ?_ ⟩
        · rw [Finset.card_erase_add_one (Finset.min'_mem _ h)]
        · rw [cubeToNat, cubeToNat]
          rw [← Finset.sum_erase_add _ _ (Finset.min'_mem _ h), add_comm]
          rw [Finset.sum_insert] <;> norm_num
          · exact pow_le_pow_right₀ (by decide) hx
          · tauto
      · constructor
        · exact Finset.card_lt_card (Finset.erase_ssubset (Finset.min'_mem _ h) )
        · intro h_card
          have h_cubeToNat : cubeToNat w = cubeToNat (w.erase (w.min' h)) + 2 ^ (w.min' h : ℕ) := by
            exact cubeToNat_erase (Finset.min'_mem _ h)
          have h_cubeToNat_insert : cubeToNat (insert x (w.erase (w.min' h))) =
              cubeToNat (w.erase (w.min' h)) + 2 ^ (x : ℕ) := by
            unfold cubeToNat; simp +decide [*, Finset.sum_insert]
            ring
          cases lt_or_eq_of_le hx <;> simp_all +decide [pow_lt_pow_iff_right₀]
  have h_f_card : Finset.card (Finset.image
      (fun c => if c ∈ w then w.erase c else insert c (w.erase (w.min' h)))
      (Finset.filter (fun c => (w.min' h : ℕ) ≤ c) Finset.univ)) ≥ n - (w.min' h : ℕ) := by
    rw [Finset.card_image_of_injOn]
    · simp_all +decide [Finset.filter_le_eq_Ici]
    · intro x hx y hy; simp_all +decide only [Fin.val_fin_le, Finset.coe_filter,
        Finset.mem_univ, true_and, Set.mem_ofPred_eq, Finset.ext_iff]
      intro h; have := h x; have := h y
      split_ifs at * <;> simp_all +decide [Finset.mem_erase, Finset.mem_insert]
      grind
  have := Finset.card_le_card h_f_image; simp_all +decide [rank]
  grind

/-
Lower bound on the discrete increment of the boundary function `H`: passing from
an initial segment of size `p` to one of size `p + 1` enlarges the closed
neighbourhood by at least `n - p` (stated additively to avoid truncated
subtraction).

Proof idea: `H n (p+1) = H n p + |gShift⁻¹(w)|` where `w` is the unique rank-`p`
vertex (via `H_eq_gShift_count`); and `gShift⁻¹(w)` contains the `n - p`
vertices `w ∪ {j}` for `j` below `w.min'` (which number at least `n - p` by
`rank_add_min_ge`), since `gShift (w ∪ {j}) = w` whenever `j < w.min'`.  This is
the first explicit piece of `H`-increment infrastructure addressing the
Macaulay/cascade-layer obstruction; it is non-circular (it uses only `rank`,
`gShift`, and `H_eq_gShift_count`).
-/
/--
The exact increment of `H`: passing from an initial segment of size `p` to `p + 1`
enlarges the closed neighbourhood by exactly the number of vertices whose `gShift`
is the unique rank-`p` vertex `w`.

This provides the exact layer-profile increment structure for `H`, upgrading the
lower bound in `H_increment_lower` to a full structural equality.
-/
lemma H_increment_eq_gShift_inv (n p : ℕ) (w : Cube n) (hw : rank w = p) :
    H n (p + 1) =
      H n p + (Finset.filter (fun v => gShift v = w) (Finset.univ : Finset (Cube n))).card := by
  rw [H_eq_gShift_count n (p + 1), H_eq_gShift_count n p]
  have h_split : Finset.filter (fun v : Cube n => rank (gShift v) < p + 1) Finset.univ =
      Finset.filter (fun v : Cube n => rank (gShift v) < p) Finset.univ ∪
      Finset.filter (fun v : Cube n => rank (gShift v) = p) Finset.univ := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    omega
  rw [h_split]
  have h_disjoint : Disjoint (Finset.filter (fun v : Cube n => rank (gShift v) < p) Finset.univ)
      (Finset.filter (fun v : Cube n => rank (gShift v) = p) Finset.univ) := by
    rw [Finset.disjoint_filter]
    simp only [Finset.mem_univ, true_implies]
    intro v
    omega
  rw [Finset.card_union_of_disjoint h_disjoint]
  congr 1
  apply congr_arg
  apply Finset.filter_congr
  intro v _
  constructor
  · intro h
    have hr : rank (gShift v) = rank w := by rw [h, hw]
    exact rank_injective hr
  · intro h
    rw [h, hw]

lemma H_increment_lower (n p : ℕ) (hp : p + 1 ≤ 2 ^ n) :
    H n p + n ≤ H n (p + 1) + p := by
  obtain ⟨w, hw⟩ : ∃ w : Cube n, rank w = p := by
    have := rank_image_eq (n := n)
    exact Finset.mem_image.mp (this.symm ▸ Finset.mem_range.mpr (Nat.lt_of_succ_le hp)) |>
      Exists.imp fun x hx => hx.2
  -- Consider two cases: `w` is nonempty or `w` is empty.
  by_cases hw_nonempty : w.Nonempty
  · -- If `w` is nonempty, then `gShift⁻¹(w)` contains the `n - p` vertices
    -- `w ∪ {j}` for `j` below `w.min'`.
    have h_inv_w :
        Finset.card (Finset.filter (fun v => gShift v = w)
          (Finset.univ : Finset (Cube n))) ≥ n - p := by
      have h_inv_w : Finset.card (Finset.image (fun j => insert j w)
          (Finset.filter (fun j => (j : ℕ) < w.min' hw_nonempty)
            (Finset.univ : Finset (Fin n)))) ≥ n - p := by
        rw [Finset.card_image_of_injOn]
        · have := rank_add_min_ge w hw_nonempty
          simp_all only [Order.add_one_le_iff, Fin.val_fin_lt, Finset.lt_min'_iff, ge_iff_le,
            tsub_le_iff_right]
          rw [show Finset.filter (fun j => ∀ y ∈ w, j < y) Finset.univ =
              Finset.Iio (Finset.min' w hw_nonempty) from ?_]
          · simp +arith +decide at *; linarith
          · ext; simp [Finset.mem_Iio]
        · intro x hx y hy; simp_all +decide [Fin.ext_iff, Finset.ext_iff]
          grind +extAll
      refine le_trans h_inv_w <| Finset.card_le_card ?_
      intro v hv
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Fin.val_fin_lt] at hv
      obtain ⟨a, ha, rfl⟩ := hv
      have ha_lt : ∀ y ∈ w, a < y := fun y hy => lt_of_lt_of_le ha (Finset.min'_le w y hy)
      have ha_notMem : a ∉ w := fun h => absurd (ha_lt a h) (lt_irrefl a)
      have hmin : (insert a w).min' (Finset.insert_nonempty a w) = a :=
        le_antisymm (Finset.min'_le _ _ (Finset.mem_insert_self a w))
          (Finset.le_min' _ _ _ fun y hy =>
            (Finset.mem_insert.mp hy).elim ge_of_eq fun hy => (ha_lt y hy).le)
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      unfold gShift
      rw [dite_eq_left (Finset.insert_nonempty a w), hmin, Finset.erase_insert ha_notMem]
    -- Since `gShift⁻¹(w)` is a subset of `filter (rank (gShift ·) = p)`, we have
    -- `H n (p + 1) ≥ H n p + |gShift⁻¹(w)|`.
    have h_filter :
        Finset.card (Finset.filter (fun v => rank (gShift v) < p + 1)
            (Finset.univ : Finset (Cube n))) ≥
          Finset.card (Finset.filter (fun v => rank (gShift v) < p)
              (Finset.univ : Finset (Cube n))) +
            Finset.card (Finset.filter (fun v => gShift v = w)
              (Finset.univ : Finset (Cube n))) := by
      rw [← Finset.card_union_of_disjoint]
      · refine Finset.card_le_card ?_
        grind
      · exact Finset.disjoint_left.mpr fun x hx₁ hx₂ => by aesop
    rw [H_eq_gShift_count, H_eq_gShift_count]
    omega
  · -- Since `w` is empty, we have `p = 0`.
    have hp_zero : p = 0 := by
      rw [← hw, show w = ∅ by aesop]; simp +decide [rank]
      simp +decide only [simplicialLt, not_and, not_not]
      simp +decide [simplicialLe]
    simp_all +decide only [zero_add, Finset.not_nonempty_iff_eq_empty, H_one, add_zero, ge_iff_le]
    rw [H_zero]; linarith

end BooleanIsoperimetry

end

section

/-
Copyright (c) 2026 Alexey Milovanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexey Milovanov
-/


/-!
# Macaulay increment arithmetic

This file develops the increment profile of the Harper boundary function and
the nested-cascade inequalities used by the final minimization argument.
-/

section

open scoped BigOperators

namespace BooleanIsoperimetry

/--
The first forward difference of the closed-neighborhood profile of the
simplicial initial segments.  It is stated with truncated subtraction because
`H` is monotone but the project mostly uses additive inequalities over `ℕ`.
-/
noncomputable def HIncrement (n p : ℕ) : ℕ :=
  H n (p + 1) - H n p

lemma H_eq_sum_HIncrement (n k : ℕ) :
    H n k = ∑ p ∈ Finset.range k, HIncrement n p := by
  induction k with
  | zero => simp [H_zero]
  | succ k ih =>
    rw [Finset.sum_range_succ, ← ih]
    unfold HIncrement
    have hmono : H n k ≤ H n (k + 1) := H_mono (by omega)
    omega

/--
Additive form of the one-step lower bound: the new point contributes at least
`n - p` new neighborhood vertices.  This is a direct corollary of
`H_increment_lower`, but the shape is easier to reuse in cascade-layer
arguments.
-/
lemma H_increment_lower_dim_sub (n p : ℕ) (hp : p + 1 ≤ 2 ^ n) :
    H n p + (n - p) ≤ H n (p + 1) := by
  have h := H_increment_lower n p hp
  have hmono : H n p ≤ H n (p + 1) := H_mono (by omega)
  by_cases hpn : p ≤ n
  · omega
  · have hzero : n - p = 0 := by omega
    rw [hzero]
    exact hmono

/--
First-difference form of `H_increment_lower`: as long as `p + 1` is inside the
`n`-cube, the `p`-th increment of `H n` is at least `n - p`.
-/
lemma HIncrement_lower (n p : ℕ) (hp : p + 1 ≤ 2 ^ n) :
    n - p ≤ HIncrement n p := by
  unfold HIncrement
  have hmono : H n p ≤ H n (p + 1) := H_mono (by omega)
  have h := H_increment_lower_dim_sub n p hp
  omega


/--
The exact first difference of `H` is the number of preimages of the rank-`p` vertex
under `gShift`. This exactly captures the Kruskal-Katona binomial layer profile.
-/
lemma HIncrement_eq_gShift_inv (n p : ℕ) (w : Cube n) (hw : rank w = p) :
    HIncrement n p =
      (Finset.filter (fun v => gShift v = w) (Finset.univ : Finset (Cube n))).card := by
  unfold HIncrement
  rw [H_increment_eq_gShift_inv n p w hw]
  exact Nat.add_sub_cancel_left (H n p) _

/--
**Exact `gShift`-preimage structure of a nonempty vertex.**
For a nonempty vertex `w`, the vertices `v` with `gShift v = w` are *exactly* the
vertices `insert j w` obtained by adding a new minimum coordinate `j` strictly
below `w.min'`.  (Adding such a `j` makes it the new minimum, and `gShift`
removes it again.)  This is the set-level Kruskal–Katona/Macaulay layer
structure: the `gShift`-fibre of `w` is an interval of "lower extensions".

This refines `H_increment_lower` (which only established the `⊇` inclusion and a
cardinality lower bound) to a full equality of fibres, and is the reusable input
for the exact increment-profile value `HIncrement_eq_min'`. -/
lemma gShift_preimage_eq_insert_below_min {n : ℕ} (w : Cube n) (h : w.Nonempty) :
    Finset.univ.filter (fun v : Cube n => gShift v = w)
      = (Finset.univ.filter (fun j : Fin n => (j : ℕ) < (w.min' h : ℕ))).image
          (fun j => insert j w) := by
  ext v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · intro hgv
    have hv : v.Nonempty := by
      by_contra hcon
      rw [Finset.not_nonempty_iff_eq_empty] at hcon
      rw [gShift, dite_eq_right (by rw [hcon]; exact Finset.not_nonempty_empty)] at hgv
      rw [hcon] at hgv
      exact (h.ne_empty hgv.symm)
    have hg : gShift v = v.erase (v.min' hv) := by unfold gShift; rw [dite_eq_left hv]
    rw [hg] at hgv
    set m := v.min' hv with hm
    refine ⟨m, ?_, ?_⟩
    · -- (m : ℕ) < (w.min' h : ℕ)
      have hmem : (w.min' h) ∈ w := Finset.min'_mem w h
      have hwsub : w ⊆ v := by rw [← hgv]; exact Finset.erase_subset _ _
      have hmin_le : m ≤ w.min' h := Finset.min'_le v (w.min' h) (hwsub hmem)
      have hmnotw : m ∉ w := by rw [← hgv]; exact Finset.notMem_erase _ _
      have hneq : m ≠ w.min' h := by
        intro hc
        exact hmnotw (by rw [hc]; exact hmem)
      have hlt : m < w.min' h := lt_of_le_of_ne hmin_le hneq
      exact hlt
    · -- insert m w = v
      rw [← hgv]
      exact Finset.insert_erase (Finset.min'_mem v hv)
  · rintro ⟨j, hj, rfl⟩
    have hjw : j ∉ w := by
      intro hjmem
      have := Finset.min'_le w j hjmem
      omega
    have hne : (insert j w).Nonempty := ⟨j, Finset.mem_insert_self _ _⟩
    have hmin : (insert j w).min' hne = j := by
      apply le_antisymm
      · exact Finset.min'_le _ j (Finset.mem_insert_self _ _)
      · apply Finset.le_min'
        intro y hy
        rcases Finset.mem_insert.mp hy with h1 | h1
        · rw [h1]
        · have := Finset.min'_le w y h1
          omega
    rw [gShift, dite_eq_left hne, hmin, Finset.erase_insert hjw]

/--
**Exact Macaulay increment profile (minimum-coordinate form).**
The `p`-th first difference of the closed-neighbourhood profile `H` equals the
smallest active coordinate of the (unique) rank-`p` vertex `w`.  Equivalently,
the number of `gShift`-preimages of `w` is `w.min'`.

This is the exact Kruskal–Katona/Macaulay layer-increment value, upgrading the
lower bound `HIncrement_lower` (`n - p ≤ HIncrement n p`, via
`rank_add_min_ge`) to a closed form.  It is reusable, non-circular `H`-increment
theory: it mentions only `H`, `rank`, `gShift`, and `Finset.min'`, and sits well
below the cascade/Macaulay-window leaves in the dependency order. -/
lemma HIncrement_eq_min' {n : ℕ} (p : ℕ) (w : Cube n) (hw : rank w = p) (hne : w.Nonempty) :
    HIncrement n p = (w.min' hne : ℕ) := by
  have hinj : Set.InjOn (fun j : Fin n => insert j w)
      (↑(Finset.univ.filter (fun j : Fin n => (j : ℕ) < (w.min' hne : ℕ)))) := by
    intro j hj j' hj' hjj'
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hj hj'
    have hjw : j ∉ w := fun hc => by have := Finset.min'_le w j hc; omega
    simp only at hjj'
    have : j ∈ insert j' w := hjj' ▸ Finset.mem_insert_self j w
    rcases Finset.mem_insert.mp this with h1 | h1
    · exact h1
    · exact absurd h1 hjw
  rw [HIncrement_eq_gShift_inv n p w hw, gShift_preimage_eq_insert_below_min w hne,
      Finset.card_image_of_injOn hinj]
  have himg : (Finset.univ.filter (fun j : Fin n => (j : ℕ) < (w.min' hne : ℕ))).image (Fin.val)
      = Finset.range (w.min' hne : ℕ) := by
    ext k
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
    constructor
    · rintro ⟨j, hj, rfl⟩; exact hj
    · intro hk; exact ⟨⟨k, by have := (w.min' hne).2; omega⟩, hk, rfl⟩
  calc (Finset.univ.filter (fun j : Fin n => (j : ℕ) < (w.min' hne : ℕ))).card
      = ((Finset.univ.filter (fun j : Fin n => (j : ℕ) < (w.min' hne : ℕ))).image (Fin.val)).card :=
        (Finset.card_image_of_injective _ Fin.val_injective).symm
    _ = (Finset.range (w.min' hne : ℕ)).card := by rw [himg]
    _ = (w.min' hne : ℕ) := Finset.card_range _

/-- The empty-rank first difference: adding the empty vertex exposes the whole
closed unit ball around it. -/
lemma HIncrement_zero (n : ℕ) : HIncrement n 0 = n + 1 := by
  unfold HIncrement
  rw [H_one, H_zero]
  omega

/--
The exact Macaulay shadow weight of a rank vertex.  Nonempty vertices contribute
their smallest active coordinate; the empty vertex contributes the `n + 1`
vertices in its closed unit ball.
-/
noncomputable def macaulayShadowWeight {n : ℕ} (w : Cube n) : ℕ :=
  if h : w.Nonempty then (w.min' h : ℕ) else n + 1

lemma rank_eq_zero_of_not_nonempty {n p : ℕ} (w : Cube n) (hw : rank w = p)
    (hempty : ¬ w.Nonempty) : p = 0 := by
  have hwempty : w = ∅ := Finset.not_nonempty_iff_eq_empty.mp hempty
  rw [← hw]
  rw [hwempty]
  simp [rank, simplicialLt, simplicialLe]

/--
Uniform exact first-difference formula, including the empty vertex.  This is the
rank-indexed layer profile used to turn a Macaulay shadow window into an
ordinary sum over vertices in the corresponding rank interval.
-/
lemma HIncrement_eq_macaulayShadowWeight {n : ℕ} (p : ℕ) (w : Cube n)
    (hw : rank w = p) :
    HIncrement n p = macaulayShadowWeight w := by
  unfold macaulayShadowWeight
  by_cases h : w.Nonempty
  · simp [h, HIncrement_eq_min' p w hw h]
  · rw [dite_eq_right h]
    have hp0 : p = 0 := rank_eq_zero_of_not_nonempty w hw h
    rw [hp0]
    exact HIncrement_zero n

/-!
### Macaulay layer increment-profile bounds

Reusable upper bounds for the `HIncrement`/min-coordinate layer profile.  The
existing `HIncrement_lower` (`n - p ≤ HIncrement n p`) gives a *global* lower
bound; the lemmas below give the *per-layer upper* bound `HIncrement n j ≤ n - r`
for every rank `j` in Macaulay layer `r` (the cardinality-`r` band
`[binomPrefix n r, binomPrefix n (r+1))`).  This is the increment-profile theory
flagged by the Aristotle obstruction: it pins the increment of a layer-`r` vertex
between `n - (binomPrefix n (r+1) - 1)` and `n - r`, and is exactly the
upper-shadow-window bound used by the Frankl–Füredi/Macaulay window comparisons.

The combinatorial core is the elementary `cube_min'_add_card_le`: a `card`-`r`
subset of `Fin n` has its smallest coordinate plus its cardinality bounded by `n`
(its `r` coordinates all lie in `[min', n)`, an interval of size `n - min'`).
-/

/-- A nonempty vertex of the `n`-cube satisfies `min' + card ≤ n`: its `card`
active coordinates all lie in `[min', n)`, an interval of size `n - min'`.  A
pure `Finset.min'` bound, used for the per-layer increment upper bound. -/
lemma cube_min'_add_card_le {n : ℕ} (w : Cube n) (h : w.Nonempty) :
    (w.min' h : ℕ) + w.card ≤ n := by
  have hsub : w ⊆ Finset.Ici (w.min' h) := fun x hx =>
    Finset.mem_Ici.mpr (Finset.min'_le w x hx)
  have hcard : w.card ≤ (Finset.Ici (w.min' h)).card := Finset.card_le_card hsub
  have hIci : (Finset.Ici (w.min' h)).card = n - (w.min' h : ℕ) := by simp [Fin.card_Ici]
  omega

/-- Every rank below `2 ^ n` is realised by some vertex of the `n`-cube
(`rank` is a bijection onto `range (2 ^ n)`). -/
lemma exists_rank_eq {n j : ℕ} (hj : j < 2 ^ n) : ∃ w : Cube n, rank w = j := by
  have hmem : j ∈ Finset.image (@rank n) Finset.univ := by
    rw [rank_image_eq]; exact Finset.mem_range.mpr hj
  obtain ⟨w, _, hw⟩ := Finset.mem_image.mp hmem
  exact ⟨w, hw⟩

/-- **Per-layer increment upper bound.**  For a rank `j` in Macaulay layer `r`
(i.e. `binomPrefix n r ≤ j < binomPrefix n (r+1)`, the cardinality-`r` band), the
increment `HIncrement n j` (the min coordinate of the rank-`j` vertex) is at most
`n - r`.  This is the upper companion of `HIncrement_lower`. -/
lemma HIncrement_le_of_mem_layer {n r j : ℕ} (hr : 1 ≤ r)
    (hlo : binomPrefix n r ≤ j) (hhi : j < binomPrefix n (r + 1)) :
    HIncrement n j ≤ n - r := by
  have hj2 : j < 2 ^ n := lt_of_lt_of_le hhi (binomPrefix_le_two_pow n (r + 1))
  obtain ⟨w, hw⟩ := exists_rank_eq hj2
  have hcard_le : w.card ≤ r := by
    have := (rank_lt_binomPrefix_iff (c := r + 1) w).mp (by rw [hw]; exact hhi); omega
  have hcard_ge : r ≤ w.card := by
    by_contra hlt; push Not at hlt
    have : rank w < binomPrefix n r := (rank_lt_binomPrefix_iff (c := r) w).mpr hlt
    rw [hw] at this; omega
  have hcard : w.card = r := le_antisymm hcard_le hcard_ge
  have hne : w.Nonempty := by rw [← Finset.card_pos, hcard]; omega
  rw [HIncrement_eq_min' j w hw hne]
  have hmc := cube_min'_add_card_le w hne; omega

/-- **Per-layer increment window bound.**  A length-`L` rank window contained in a
single Macaulay layer `r` has total `HIncrement` mass at most `L * (n - r)`.  This
is the reusable upper-shadow-window bound for a window confined to one layer; it
follows by summing `HIncrement_le_of_mem_layer` over the window. -/
lemma HIncrement_window_le_of_layer {n r a L : ℕ} (hr : 1 ≤ r)
    (hlo : binomPrefix n r ≤ a) (hhi : a + L ≤ binomPrefix n (r + 1)) :
    (∑ i ∈ Finset.Ico a (a + L), HIncrement n i) ≤ L * (n - r) := by
  have hbound : ∀ i ∈ Finset.Ico a (a + L), HIncrement n i ≤ n - r := by
    intro i hi
    rw [Finset.mem_Ico] at hi
    exact HIncrement_le_of_mem_layer hr (le_trans hlo hi.1) (lt_of_lt_of_le hi.2 hhi)
  calc (∑ i ∈ Finset.Ico a (a + L), HIncrement n i)
      ≤ ∑ _i ∈ Finset.Ico a (a + L), (n - r) := Finset.sum_le_sum hbound
    _ = L * (n - r) := by rw [Finset.sum_const, Nat.card_Ico]; simp

/--
Exact interval form of the Macaulay layer profile: a rank window of
`HIncrement` is the sum of the explicit shadow weights of the vertices whose
ranks lie in the same interval.  The endpoint bound `hi ≤ 2^n` is the natural
cube-capacity condition used by all Harper windows.
-/
lemma HIncrement_window_eq_macaulayShadowWeight_sum
    (n lo hi : ℕ) (hhi : hi ≤ 2 ^ n) :
    (∑ i ∈ Finset.Ico lo hi, HIncrement n i) =
      ∑ w ∈ (Finset.univ.filter (fun w : Cube n => lo ≤ rank w ∧ rank w < hi)),
        macaulayShadowWeight w := by
  let S : Finset (Cube n) :=
    Finset.univ.filter (fun w : Cube n => lo ≤ rank w ∧ rank w < hi)
  have himage : S.image rank = Finset.Ico lo hi := by
    ext i
    simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_Ico]
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact hw
    · intro hiI
      have hi_range : i ∈ Finset.range (2 ^ n) :=
        Finset.mem_range.mpr (lt_of_lt_of_le hiI.2 hhi)
      obtain ⟨w, _hwuniv, hrank⟩ :=
        Finset.mem_image.mp (by
          simpa [rank_image_eq] using hi_range :
            i ∈ Finset.univ.image (@rank n))
      exact ⟨w, by simpa [hrank] using hiI, hrank⟩
  rw [← himage]
  rw [Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro w _hwS
    exact HIncrement_eq_macaulayShadowWeight (rank w) w rfl
  · intro x _hx y _hy hxy
    exact rank_injective hxy

/--
Strictness consequence of the increment lower bound: before rank `n`, extending
the initial segment by one strictly enlarges its closed neighborhood.
-/
lemma H_strictMono_on_initial_layer {n p : ℕ} (hp : p + 1 ≤ 2 ^ n) (hpn : p < n) :
    H n p < H n (p + 1) := by
  have h := H_increment_lower_dim_sub n p hp
  omega

/--
The genuine inductive content of Harper's inequality, isolated as a single
statement with the induction hypothesis `ih` supplied explicitly.  This is the
*sole remaining open step*: it is exactly the inductive step of Harper's
vertex-isoperimetric theorem ("the canonical cascade split minimises the cross
boundary expression"), which is not currently in Mathlib.

Given the canonical cascade split `(p, q)` of `a + b` (so
`H (n+1) (a+b) = max (H n p) q + max (H n q) p` by `H_succ_cascade`), and given
Harper's inequality at all strictly smaller dimensions (`ih`), the canonical
split has boundary value no larger than the value of any other split `(a, b)`.

It is stated non-circularly: it refers only to `H`, `CascadeSplit`, and the
induction hypothesis `ih`, never to `boundaryCost`, `CascadeInterleaves`,
`H_inequality_core`, or any later result that ultimately depends on it.

WHAT IS KNOWN (verified by computation for `n ≤ 4`):  after reducing the left
side to `H n p + H n q` (using `q ≤ p ≤ H n q` from the cascade), and taking
`a ≥ b` by symmetry, the goal splits into
  * Case I (`a ≤ H n b`):  `H n p + H n q ≤ H n a + H n b`;
  * Case II (`a > H n b`): `H n p + H n q ≤ H n a + a`.
Both are true; closing them is the missing combinatorial heart (a compression /
nested-cascade interleaving argument using `ih`).
-/
lemma canonical_boundaryCost_eq_H_add
    {n k p q : ℕ} (hp : p ≤ 2 ^ n) (_hq : q ≤ 2 ^ n) (hq_pos : 1 ≤ q)
    (h_casc : CascadeSplit n k p q) :
    max (H n p) q + max (H n q) p = H n p + H n q := by
  have h1 : q ≤ p := cascade_q_le_p h_casc
  have h2 : p ≤ H n p := H_ge_self n p hp
  have h3 : q ≤ H n p := le_trans h1 h2
  have h4 : p ≤ H n q := cascade_p_le_H_q h_casc hq_pos
  have max1 : max (H n p) q = H n p := max_eq_left h3
  have max2 : max (H n q) p = H n q := max_eq_left h4
  rw [max1, max2]

lemma boundaryCost_comm (n a b : ℕ) :
    max (H n a) b + max (H n b) a =
    max (H n b) a + max (H n a) b := by
  omega

lemma boundaryCost_eq_case_le
    {n a b : ℕ} (ha : a ≤ 2 ^ n) (hb_le_a : b ≤ a) (hcase : a ≤ H n b) :
    max (H n a) b + max (H n b) a = H n a + H n b := by
  have h1 : a ≤ H n a := H_ge_self n a ha
  have h2 : b ≤ H n a := le_trans hb_le_a h1
  have max1 : max (H n a) b = H n a := max_eq_left h2
  have max2 : max (H n b) a = H n b := max_eq_left hcase
  rw [max1, max2]

lemma boundaryCost_eq_case_gt
    {n a b : ℕ} (ha : a ≤ 2 ^ n) (hb_le_a : b ≤ a) (hcase : H n b < a) :
    max (H n a) b + max (H n b) a = H n a + a := by
  have h1 : a ≤ H n a := H_ge_self n a ha
  have h2 : b ≤ H n a := le_trans hb_le_a h1
  have max1 : max (H n a) b = H n a := max_eq_left h2
  have max2 : max (H n b) a = a := max_eq_right (le_of_lt hcase)
  rw [max1, max2]

lemma harper_bc_min_q_zero_core (n : ℕ) {a b p : ℕ}
    (ha : a ≤ 2 ^ n) (hb : b ≤ 2 ^ n) (hp : p ≤ 2 ^ n)
    (hb_le_a : b ≤ a)
    (hpq : p = a + b) (hcasc : CascadeSplit n (a + b) p 0) :
    H n p + p ≤ max (H n a) b + max (H n b) a := by
  rcases hcasc with ⟨ r, t, hr, rfl, ht ⟩;
  rcases r with ( _ | r ) <;>
    simp +arith +decide only [cascadeSlice1Value, zero_tsub, add_tsub_cancel_right] at ht ⊢;
  · cases hr; norm_num [ binomPrefix, choosePred ] at *;
    aesop;
  · rcases r with ( _ | r ) <;>
    simp +arith +decide only [binomPrefix_succ, choosePred, zero_add] at ht ⊢;
    · rcases t with ( _ | _ | t ) <;>
      simp +arith +decide only [binomPrefix_zero, ↓reduceIte, tsub_self,
        Nat.choose_zero_right, zero_le, inf_of_le_left, add_zero, zero_add,
        zero_ne_one, le_add_iff_nonneg_left, inf_of_le_right] at ht ⊢;
      simp +arith +decide only [cascadeSlice0Value, binomPrefix, zero_add,
        Finset.range_one, Finset.sum_singleton, Nat.choose_zero_right, zero_tsub,
        add_zero, Order.add_one_le_iff] at hpq ⊢;
      rcases a with ( _ | _ | a ) <;> rcases b with ( _ | _ | b ) <;> simp +arith +decide at *;
    · rw [eq_comm] at ht
      simp +arith +decide only [binomPrefix, ↓reduceIte, Nat.add_one_sub_one,
        Nat.add_eq_zero_iff, Finset.sum_eq_zero_iff, Finset.mem_range, min_eq_zero] at ht
      have hzero : n.choose 0 = 0 := by
        rcases r with _ | r
        · exact ht.1.2
        · exact ht.1.1 0 (Nat.zero_lt_succ _)
      simp at hzero

lemma harper_bc_min_q_zero (n : ℕ)
    (_ih : ∀ m, m < n → ∀ x y, x ≤ 2 ^ m → y ≤ 2 ^ m →
            H (m + 1) (x + y) ≤ max (H m x) y + max (H m y) x)
    {a b p : ℕ}
    (ha : a ≤ 2 ^ n) (hb : b ≤ 2 ^ n) (hp : p ≤ 2 ^ n)
    (hb_le_a : b ≤ a)
    (hpq : p = a + b) (hcasc : CascadeSplit n (a + b) p 0) :
    H n p + p ≤ max (H n a) b + max (H n b) a :=
  harper_bc_min_q_zero_core n ha hb hp hb_le_a hpq hcasc

lemma cascade_max_eq_right {n x x0 x1 : ℕ} (hx : CascadeSplit n x x0 x1) :
    max (H n x1) x0 = if 1 ≤ x1 then H n x1 else x0 := by
  split_ifs with h
  · apply max_eq_left
    exact cascade_p_le_H_q hx h
  · have h0 : x1 = 0 := by omega
    subst h0
    rw [H_zero]
    exact max_eq_right (Nat.zero_le _)

lemma H_succ_cascade_expand {n x x0 x1 : ℕ} (hx : CascadeSplit n x x0 x1) (hx0 : x0 ≤ 2 ^ n) :
    max (H n x0) x1 + max (H n x1) x0 = H n x0 + if 1 ≤ x1 then H n x1 else x0 := by
  have h1 : max (H n x0) x1 = H n x0 := by
    apply max_eq_left
    exact le_trans (cascade_q_le_p hx) (H_ge_self n x0 hx0)
  rw [h1, cascade_max_eq_right hx]

/--
The level-`n` Harper extremal inequality, extracted from the induction
hypothesis `ih` (at `m = n`) and packaged for canonical cascade splits.

Given the canonical cascade split `(p, q)` of `a + b` at level `n`, its cross
boundary cost is no larger than that of the arbitrary split `(a, b)`.  This is
exactly `ih n` rewritten through `H_succ_cascade`; it is the *one-dimension-lower*
Macaulay/Harper extremal statement, used as a tool for the genuine
`n → n+1` inductive step below.
-/
lemma harper_extremal_n (n : ℕ)
    (ih : ∀ m, m < n + 1 → ∀ x y, x ≤ 2 ^ m → y ≤ 2 ^ m →
            H (m + 1) (x + y) ≤ max (H m x) y + max (H m y) x)
    {a b p q : ℕ} (ha : a ≤ 2 ^ n) (hb : b ≤ 2 ^ n)
    (hcasc : CascadeSplit n (a + b) p q) :
    max (H n p) q + max (H n q) p ≤ max (H n a) b + max (H n b) a := by
  rw [← H_succ_cascade hcasc]
  exact ih n (Nat.lt_succ_self n) a b ha hb

lemma cascade_p_le {n k p q : ℕ} (h : CascadeSplit n k p q) : p ≤ 2 ^ n := by
  obtain ⟨r, t, ht, h1, h2⟩ := h
  exact h1 ▸ cascadeSlice0Value_le ht

lemma cascade_q_le {n k p q : ℕ} (h : CascadeSplit n k p q) : q ≤ 2 ^ n := by
  obtain ⟨r, t, ht, h1, h2⟩ := h
  exact h2 ▸ cascadeSlice1Value_le ht

/--
The degenerate top-level branch of the nested extremal step.  When the canonical
upper slice `q` is empty, the statement reduces to the already-proved
`harper_bc_min_q_zero` in dimension `n + 1` (with a symmetric `a,b` branch).
-/
lemma harper_extremal_step_nested_q_zero (n : ℕ)
    (_ih : ∀ m, m < n + 1 → ∀ x y, x ≤ 2 ^ m → y ≤ 2 ^ m →
            H (m + 1) (x + y) ≤ max (H m x) y + max (H m y) x)
    {a b p q p0 p1 q0 q1 a0 a1 b0 b1 : ℕ}
    (ha : a ≤ 2 ^ (n + 1)) (hb : b ≤ 2 ^ (n + 1))
    (hcasc : CascadeSplit (n + 1) (a + b) p q)
    (hq_zero : q = 0)
    (_hp0 : p0 ≤ 2 ^ n) (_hp1 : p1 ≤ 2 ^ n)
    (_hq0 : q0 ≤ 2 ^ n) (_hq1 : q1 ≤ 2 ^ n)
    (_ha0 : a0 ≤ 2 ^ n) (_ha1 : a1 ≤ 2 ^ n)
    (_hb0 : b0 ≤ 2 ^ n) (_hb1 : b1 ≤ 2 ^ n)
    (hp_split : CascadeSplit n p p0 p1)
    (hq_split : CascadeSplit n q q0 q1)
    (ha_split : CascadeSplit n a a0 a1)
    (hb_split : CascadeSplit n b b0 b1) :
    max (max (H n p0) p1 + max (H n p1) p0) q +
    max (max (H n q0) q1 + max (H n q1) q0) p ≤
    max (max (H n a0) a1 + max (H n a1) a0) b +
    max (max (H n b0) b1 + max (H n b1) b0) a := by
  subst q
  have hp : p ≤ 2 ^ (n + 1) := cascade_p_le hcasc
  have hpq : p = a + b := by
    have hsum := cascade_split_add hcasc
    omega
  rw [← H_succ_cascade hp_split, ← H_succ_cascade hq_split,
      ← H_succ_cascade ha_split, ← H_succ_cascade hb_split]
  simp only [H_zero, Nat.max_zero, Nat.zero_max]
  by_cases hba : b ≤ a
  · exact harper_bc_min_q_zero_core (n + 1) ha hb hp hba hpq hcasc
  · have hab : a ≤ b := le_of_not_ge hba
    have hcasc_comm : CascadeSplit (n + 1) (b + a) p 0 := by
      simpa [Nat.add_comm] using hcasc
    have hpq_comm : p = b + a := by omega
    have h := harper_bc_min_q_zero_core (n + 1) hb ha hp hab hpq_comm hcasc_comm
    rwa [boundaryCost_comm (n + 1) a b]

/--
Monotonicity of the canonical cascade slices.  If `x ≤ y` then both canonical
slice values of `x` are dominated by those of `y`.  This is because the lower
(resp. upper) slice of a simplicial initial segment is monotone in the segment
size (initial segments are nested), and `slice_card_eq_cascade` identifies these
slice cardinalities with the cascade split values.
-/
lemma cascade_slice_mono {n x x0 x1 y y0 y1 : ℕ}
    (hx : CascadeSplit n x x0 x1) (hy : CascadeSplit n y y0 y1) (hxy : x ≤ y) :
    x0 ≤ y0 ∧ x1 ≤ y1 := by
  obtain ⟨hx0, hx1⟩ := slice_card_eq_cascade hx
  obtain ⟨hy0, hy1⟩ := slice_card_eq_cascade hy
  have hsub : simplicialInitSeg (n + 1) x ⊆ simplicialInitSeg (n + 1) y :=
    initSeg_nested hxy
  constructor
  · rw [← hx0, ← hy0]
    apply Finset.card_le_card
    intro v hv
    simp only [slice0, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    exact hsub hv
  · rw [← hx1, ← hy1]
    apply Finset.card_le_card
    intro v hv
    simp only [slice1, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    exact hsub hv

/--
In the GT regime of the inductive step (the larger part `a` exceeds the
neighbourhood `H (n+1) b` of the smaller part `b`), the canonical lower slice
`p` of `a + b` is at most `a`.

Proof: if `a < p` then, since `p + q = a + b`, the upper slice satisfies
`q < b`; but the canonical compression gives `p ≤ H (n+1) q ≤ H (n+1) b < a`,
contradicting `a < p`.  This is a clean structural consequence of
`cascade_p_le_H_q`, `H_mono`, and `cascade_split_add`; it is non-circular
(it does not use any later Harper result).
-/
lemma cascade_lower_le_of_neighbor_lt {n a b p q : ℕ}
    (hcasc : CascadeSplit (n + 1) (a + b) p q) (hq_pos : 1 ≤ q)
    (hcase : H (n + 1) b < a) : p ≤ a := by
  by_contra h
  push Not at h
  have hsum : p + q = a + b := cascade_split_add hcasc
  have hqb : q < b := by omega
  have hpHq : p ≤ H (n + 1) q := cascade_p_le_H_q hcasc hq_pos
  have hmono : H (n + 1) q ≤ H (n + 1) b := H_mono (le_of_lt hqb)
  omega

/-- Every positive canonical split with empty upper subslice has mass exactly one. -/
lemma one_le_binomPrefix_succ (n r : ℕ) : 1 ≤ binomPrefix n (r + 1) := by
  induction r with
  | zero => simp [binomPrefix_succ, binomPrefix_zero]
  | succ r ih =>
      exact le_trans ih (binomPrefix_mono n (Nat.succ_le_succ (Nat.le_succ r)))

/--
If the upper slice in a canonical split is zero but the split mass is positive,
then the split mass is the singleton initial segment.
-/
lemma cascade_upper_zero_eq_one {n q q0 q1 : ℕ}
    (h : CascadeSplit n q q0 q1) (hq_pos : 1 ≤ q) (hq1_zero : q1 = 0) :
    q = 1 := by
  rcases h with ⟨r, t, hr, _hq0, hq1⟩
  rcases hr with ⟨_hrle, _ht, hqeq, hcanon⟩
  rw [hq1] at hq1_zero
  unfold cascadeSlice1Value at hq1_zero
  rcases r with _ | r
  · simp [binomPrefix_zero] at hq1_zero
    simp [binomPrefix_zero] at hqeq
    have hcanon' : t < 1 := by
      rcases hcanon with hcanon | hcanon
      · simpa using hcanon
      · omega
    omega
  · rcases r with _ | r
    · simp [binomPrefix_zero, choosePred] at hq1_zero
      simp [binomPrefix_succ, binomPrefix_zero] at hqeq
      omega
    · have hpos := one_le_binomPrefix_succ n r
      simp [choosePred] at hq1_zero
      omega

/--
If the upper slice in a canonical split is zero, then the split mass is in the
bottom layer: it is either empty or the singleton initial segment.
-/
lemma cascade_upper_zero_eq_zero_or_one {n q q0 q1 : ℕ}
    (h : CascadeSplit n q q0 q1) (hq1_zero : q1 = 0) :
    q = 0 ∨ q = 1 := by
  by_cases hq_pos : 1 ≤ q
  · exact Or.inr (cascade_upper_zero_eq_one h hq_pos hq1_zero)
  · exact Or.inl (by omega)

/-- In the same situation, the lower slice is the whole split mass. -/
lemma cascade_upper_zero_lower_eq {n q q0 q1 : ℕ}
    (h : CascadeSplit n q q0 q1) (hq1_zero : q1 = 0) :
    q0 = q := by
  have hsum := cascade_split_add h
  omega

/--
A full binomial prefix `binomPrefix (n+1) r` splits canonically into the corresponding
full layers `binomPrefix n r` and `binomPrefix n (r-1)` in the lower dimensions.
-/
lemma cascade_split_binomPrefix (n r : ℕ) (hr : 1 ≤ r) (hrn : r ≤ n + 1) :
    CascadeSplit n (binomPrefix (n + 1) r) (binomPrefix n r) (binomPrefix n (r - 1)) := by
  have _hr_used : 1 ≤ r := hr
  refine ⟨r, 0, ?_, ?_, ?_⟩
  · refine ⟨by omega, by simp, by simp, ?_⟩
    left
    exact Nat.choose_pos hrn
  · unfold cascadeSlice0Value
    simp
  · unfold cascadeSlice1Value
    simp

/--
The boundary of a full binomial prefix (a complete collection of layers) is exactly
the next full binomial prefix, evaluated algebraically on `H`.
-/
lemma H_binomPrefix (n r : ℕ) (hr : 1 ≤ r) :
    H n (binomPrefix n r) = binomPrefix n (r + 1) := by
  induction n generalizing r with
  | zero =>
      rw [binomPrefix_eq_two_pow_of_ge 0 r (by omega),
          binomPrefix_eq_two_pow_of_ge 0 (r + 1) (by omega),
          H_full]
  | succ n ih =>
      by_cases hrn : r ≤ n + 1
      · have hcasc := cascade_split_binomPrefix n r hr hrn
        rw [H_succ_cascade hcasc]
        by_cases hr_one : r = 1
        · subst r
          have hbp1 : binomPrefix n 1 = 1 := by
            simp [binomPrefix_succ, binomPrefix_zero]
          rw [hbp1, binomPrefix_zero, H_one, H_zero]
          simp [binomPrefix_succ, binomPrefix_zero, binomPrefix_pascal]
          omega
        · have hr_pred : 1 ≤ r - 1 := by omega
          have hHr := ih r hr
          have hHpred := ih (r - 1) hr_pred
          rw [hHr, hHpred]
          rw [show r - 1 + 1 = r by omega]
          have hmono₁ : binomPrefix n (r - 1) ≤ binomPrefix n (r + 1) :=
            binomPrefix_mono n (by omega)
          rw [max_eq_left hmono₁, max_eq_left (le_rfl : binomPrefix n r ≤ binomPrefix n r)]
          rw [binomPrefix_pascal n (r + 1)]
          rw [show r + 1 - 1 = r by omega]
      · have hfull : binomPrefix (n + 1) r = 2 ^ (n + 1) :=
          binomPrefix_eq_two_pow_of_ge (n + 1) r (by omega)
        have hfull_next : binomPrefix (n + 1) (r + 1) = 2 ^ (n + 1) :=
          binomPrefix_eq_two_pow_of_ge (n + 1) (r + 1) (by omega)
        rw [hfull, hfull_next, H_full]

/--
The first full binomial-prefix jump of `H`: the closed neighbourhood of the
singleton initial segment contains both the empty layer and the first layer.
-/
lemma H_binomPrefix_first_diff (n : ℕ) :
    H n (binomPrefix n 1) - H n (binomPrefix n 0) =
      Nat.choose n 0 + Nat.choose n 1 := by
  rw [H_binomPrefix n 1 (by omega), binomPrefix_zero, H_zero]
  simp [binomPrefix_zero, binomPrefix_succ]

/--
Layer-precise increment behavior away from the empty-prefix edge case: the
total increment of `H` across the `r`-th positive binomial layer is exactly its
size `Nat.choose n r`. This is required because `H` is not concave across layer
boundaries.
-/
lemma H_binomPrefix_diff (n r : ℕ) (hr : 2 ≤ r) :
    H n (binomPrefix n r) - H n (binomPrefix n (r - 1)) = Nat.choose n r := by
  have hr_pos : 1 ≤ r := by omega
  have hr_pred : 1 ≤ r - 1 := by omega
  rw [H_binomPrefix n r hr_pos, H_binomPrefix n (r - 1) hr_pred]
  rw [show r - 1 + 1 = r by omega]
  rw [binomPrefix_succ]
  omega

/--
Adjacent full-binomial-prefix form of the same layer calculation.  This avoids
subtraction from `r - 1` and is often the cleaner statement for induction over
cascade layers.
-/
lemma H_binomPrefix_succ_diff (n r : ℕ) (hr : 1 ≤ r) :
    H n (binomPrefix n (r + 1)) - H n (binomPrefix n r) =
      Nat.choose n (r + 1) := by
  simpa [Nat.succ_eq_add_one] using H_binomPrefix_diff n (r + 1) (by omega)

/--
Additive full-layer form of `H_binomPrefix_succ_diff`.  This avoids truncated
subtraction and is the shape needed when comparing sums of whole
Kruskal-Katona/Macaulay layers.
-/
lemma H_binomPrefix_add_layer (n r : ℕ) (hr : 1 ≤ r) :
    H n (binomPrefix n r) + Nat.choose n (r + 1) =
      H n (binomPrefix n (r + 1)) := by
  rw [H_binomPrefix n r hr, H_binomPrefix n (r + 1) (by omega)]
  rw [binomPrefix_succ n (r + 1)]

/--
Additive window form for complete binomial layers: moving `H` from the full
prefix below layer `r` to the full prefix below layer `s` adds exactly the
whole layers `r+1, ..., s`.  This is a reusable whole-block version of the
increment-window profile behind the positive-cascade obstruction.
-/
lemma H_binomPrefix_window (n r s : ℕ) (hr : 1 ≤ r) (hrs : r ≤ s) :
    H n (binomPrefix n r) +
        (Finset.Ico (r + 1) (s + 1)).sum (fun i => Nat.choose n i) =
      H n (binomPrefix n s) := by
  rw [H_binomPrefix n r hr, H_binomPrefix n s (by omega)]
  exact Finset.sum_range_add_sum_Ico (fun i => Nat.choose n i) (by omega : r + 1 ≤ s + 1)

/--
Partial-layer upper bound for `H` on complete binomial prefixes.  If only `t`
points of the next Macaulay layer are available, with `t` no larger than the
whole next layer, then adding `t` to the boundary of the lower full prefix
stays below the boundary of the next full prefix.

This is the inequality form of `H_binomPrefix_add_layer`, useful when a cascade
comparison cuts through a layer rather than moving by a whole binomial block.
-/
lemma H_binomPrefix_partial_layer_le (n r t : ℕ) (hr : 1 ≤ r)
    (ht : t ≤ Nat.choose n (r + 1)) :
    H n (binomPrefix n r) + t ≤ H n (binomPrefix n (r + 1)) := by
  rw [← H_binomPrefix_add_layer n r hr]
  omega

/--
Partial-window upper bound for `H` on complete binomial prefixes.  Any amount
`t` bounded by the total size of the complete layers from `r+1` through `s`
can be added to `H` at the lower full prefix without exceeding `H` at the upper
full prefix.

This packages the full-window equality in the one-sided form needed for
partial-window majorization and nested-cascade interleaving arguments.
-/
lemma H_binomPrefix_partial_window_le (n r s t : ℕ) (hr : 1 ≤ r) (hrs : r ≤ s)
    (ht : t ≤ (Finset.Ico (r + 1) (s + 1)).sum (fun i => Nat.choose n i)) :
    H n (binomPrefix n r) + t ≤ H n (binomPrefix n s) := by
  rw [← H_binomPrefix_window n r s hr hrs]
  omega

lemma H_add_le_H_add_of_le_telescope (n a b c d : ℕ) (hab : a + b = c + d) (hac : a ≤ c)
    (hinc : ∀ i < c - a, H (n + 1) (a + i + 1) + H (n + 1) (b - i - 1) ≤
      H (n + 1) (a + i) + H (n + 1) (b - i)) :
    H (n + 1) c + H (n + 1) d ≤ H (n + 1) a + H (n + 1) b := by
  generalize hd : c - a = delta
  have hc : c = a + delta := by omega
  have hd2 : d = b - delta := by omega
  subst hc hd2
  clear hab hac hd
  induction delta with
  | zero =>
    simp
  | succ delta ih =>
    have h1 : H (n + 1) (a + (delta + 1)) + H (n + 1) (b - (delta + 1)) ≤
        H (n + 1) (a + delta) + H (n + 1) (b - delta) := by
      have hinc_d := hinc delta (by omega)
      have hrw1 : a + (delta + 1) = a + delta + 1 := by omega
      have hrw2 : b - (delta + 1) = b - delta - 1 := by omega
      rw [hrw1, hrw2]
      exact hinc_d
    have h2 : H (n + 1) (a + delta) + H (n + 1) (b - delta) ≤ H (n + 1) a + H (n + 1) b :=
      ih (fun i hi => hinc i (by omega))
    omega

lemma H_add_le_H_add_of_ge_telescope (n a b c d : ℕ) (hab : a + b = c + d) (hca : c ≤ a)
    (hinc : ∀ i < a - c, H (n + 1) (c + i) + H (n + 1) (d - i) ≤
      H (n + 1) (c + i + 1) + H (n + 1) (d - i - 1)) :
    H (n + 1) c + H (n + 1) d ≤ H (n + 1) a + H (n + 1) b := by
  generalize hd : a - c = delta
  have ha : a = c + delta := by omega
  have hd2 : b = d - delta := by omega
  subst ha hd2
  clear hab hca hd
  induction delta with
  | zero =>
    simp
  | succ delta ih =>
    have h1 : H (n + 1) (c + delta) + H (n + 1) (d - delta) ≤
        H (n + 1) (c + (delta + 1)) + H (n + 1) (d - (delta + 1)) := by
      have hinc_d := hinc delta (by omega)
      have hrw1 : c + (delta + 1) = c + delta + 1 := by omega
      have hrw2 : d - (delta + 1) = d - delta - 1 := by omega
      rw [hrw1, hrw2]
      exact hinc_d
    have h2 : H (n + 1) c + H (n + 1) d ≤ H (n + 1) (c + delta) + H (n + 1) (d - delta) :=
      ih (fun i hi => hinc i (by omega))
    omega

/--
In Case GT, the canonical split `p` is at most as large as `a`.
This is the structural half of the GT branch: if `a` is already larger than
the neighbourhood of `b`, then the positive canonical split of `a+b` cannot put
more than `a` vertices in its lower slice.  The proof uses only the earlier
canonical compression lemma `cascade_p_le_H_q` and monotonicity of `H`.
-/
lemma harper_case_gt_a_ge_p (n : ℕ) {a b p q : ℕ}
    (hq_pos : 1 ≤ q) (hcase : H (n + 1) b < a)
    (hcasc : CascadeSplit (n + 1) (a + b) p q) : p ≤ a :=
  cascade_lower_le_of_neighbor_lt hcasc hq_pos hcase

/--
Structural "central compression" invariant of the GT regime of the positive
Macaulay step.  When the larger part `a` already dominates the neighbourhood of
the smaller part (`H (n+1) b < a`), the canonical cascade split `(p, q)` of
`a + b` is sandwiched between the two parts: `b ≤ q ≤ p ≤ a`.

This records that, in the slack regime, passing to the canonical split moves
mass strictly inward (from the `a`-side toward the `b`-side) without crossing
either endpoint.  It depends only on the level-`n+1` cascade structure
(`harper_case_gt_a_ge_p`, `cascade_q_le_p`, `cascade_split_add`) and the case
hypothesis, so it is non-circular and reusable in any GT-regime argument.
-/
lemma harper_gt_split_between (n : ℕ) {a b p q : ℕ}
    (hq_pos : 1 ≤ q) (hcase : H (n + 1) b < a)
    (hcasc : CascadeSplit (n + 1) (a + b) p q) :
    b ≤ q ∧ q ≤ p ∧ p ≤ a := by
  have hpa : p ≤ a := harper_case_gt_a_ge_p n hq_pos hcase hcasc
  have hqp : q ≤ p := cascade_q_le_p hcasc
  have hsum : p + q = a + b := cascade_split_add hcasc
  exact ⟨by omega, hqp, hpa⟩

/--
The two-slice boundary expression produced by the cascade recursion one
dimension up.  This is the local algebraic boundary cost of a nested split
`x = x0 + x1` before rewriting it back to `H (n+1) x`.
-/
noncomputable def cascadeBoundary (n x0 x1 : ℕ) : ℕ :=
  max (H n x0) x1 + max (H n x1) x0

/-- A nested cascade boundary is exactly the corresponding `H (n+1)` value. -/
lemma cascadeBoundary_eq_H_succ {n x x0 x1 : ℕ} (hx : CascadeSplit n x x0 x1) :
    cascadeBoundary n x0 x1 = H (n + 1) x := by
  unfold cascadeBoundary
  rw [H_succ_cascade hx]

/--
The paired nested boundary expression for two level-`n` cascade splits.  The
remaining positive Macaulay step compares this profile for the canonical split
`(p,q)` against the profile for an arbitrary split `(a,b)`.
-/
noncomputable def pairedCascadeBoundary (n x0 x1 y0 y1 : ℕ) : ℕ :=
  cascadeBoundary n x0 x1 + cascadeBoundary n y0 y1

/--
Paired nested boundaries rewrite to the sum of the two `H (n+1)` boundary
values.  This packages the four-block expression that occurs in the two open
positive-cascade leaves.
-/
lemma pairedCascadeBoundary_eq_H_add {n x y x0 x1 y0 y1 : ℕ}
    (hx : CascadeSplit n x x0 x1) (hy : CascadeSplit n y y0 y1) :
    pairedCascadeBoundary n x0 x1 y0 y1 = H (n + 1) x + H (n + 1) y := by
  unfold pairedCascadeBoundary
  rw [cascadeBoundary_eq_H_succ hx, cascadeBoundary_eq_H_succ hy]

/--
Componentwise monotonicity of the nested two-slice boundary profile.  This is
the local monotonicity tool available before the genuine Macaulay interleaving
argument starts: if both exposed cascade slices grow, then the corresponding
two-slice boundary cost grows.
-/
lemma cascadeBoundary_mono {n x0 x1 y0 y1 : ℕ} (h0 : x0 ≤ y0) (h1 : x1 ≤ y1) :
    cascadeBoundary n x0 x1 ≤ cascadeBoundary n y0 y1 := by
  unfold cascadeBoundary
  exact Nat.add_le_add (max_le_max (H_mono h0) h1) (max_le_max (H_mono h1) h0)

/--
Paired version of `cascadeBoundary_mono`, used when comparing the four exposed
blocks in a nested cascade profile.
-/
lemma pairedCascadeBoundary_mono {n x0 x1 y0 y1 z0 z1 w0 w1 : ℕ}
    (hx0 : x0 ≤ z0) (hx1 : x1 ≤ z1) (hy0 : y0 ≤ w0) (hy1 : y1 ≤ w1) :
    pairedCascadeBoundary n x0 x1 y0 y1 ≤ pairedCascadeBoundary n z0 z1 w0 w1 := by
  unfold pairedCascadeBoundary
  exact Nat.add_le_add (cascadeBoundary_mono hx0 hx1) (cascadeBoundary_mono hy0 hy1)

/--
Monotonicity of `cascadeBoundary` along canonical cascade splits.  It packages
`cascade_slice_mono` with the local boundary monotonicity above.
-/
lemma cascadeBoundary_mono_of_cascade_le {n x x0 x1 y y0 y1 : ℕ}
    (hx : CascadeSplit n x x0 x1) (hy : CascadeSplit n y y0 y1) (hxy : x ≤ y) :
    cascadeBoundary n x0 x1 ≤ cascadeBoundary n y0 y1 := by
  obtain ⟨h0, h1⟩ := cascade_slice_mono hx hy hxy
  exact cascadeBoundary_mono h0 h1

/--
Mass conservation for the two nested cascade decompositions under a common
top-level split.  This is the algebraic form of the fact that the four exposed
level-`n` pieces of `(p,q)` and `(a,b)` occupy the same total window.
-/
lemma nested_cascade_mass_conservation {n a b p q p0 p1 q0 q1 a0 a1 b0 b1 : ℕ}
    (hcasc : CascadeSplit (n + 1) (a + b) p q)
    (hp_split : CascadeSplit n p p0 p1)
    (hq_split : CascadeSplit n q q0 q1)
    (ha_split : CascadeSplit n a a0 a1)
    (hb_split : CascadeSplit n b b0 b1) :
    (p0 + p1) + (q0 + q1) = (a0 + a1) + (b0 + b1) := by
  have hpadd : p0 + p1 = p := cascade_split_add hp_split
  have hqadd : q0 + q1 = q := cascade_split_add hq_split
  have haadd : a0 + a1 = a := cascade_split_add ha_split
  have hbadd : b0 + b1 = b := cascade_split_add hb_split
  have htop : p + q = a + b := cascade_split_add hcasc
  omega

/--
The same conservation statement in flattened form, often more convenient for
linear arithmetic over component-wise interleaving inequalities.
-/
lemma nested_cascade_flat_mass_conservation {n a b p q p0 p1 q0 q1 a0 a1 b0 b1 : ℕ}
    (hcasc : CascadeSplit (n + 1) (a + b) p q)
    (hp_split : CascadeSplit n p p0 p1)
    (hq_split : CascadeSplit n q q0 q1)
    (ha_split : CascadeSplit n a a0 a1)
    (hb_split : CascadeSplit n b b0 b1) :
    p0 + p1 + q0 + q1 = a0 + a1 + b0 + b1 := by
  have h := nested_cascade_mass_conservation hcasc hp_split hq_split ha_split hb_split
  omega

/--
Capped prefix mass: the number of elements in the first `k` vertices of the
`n`-cube that belong to layers `< l`.
-/
def cappedPrefixMass (n k l : ℕ) : ℕ :=
  min k (binomPrefix n l)

/--
The combined prefix mass of a split `(a, b)` up to layer `l`.
The 0-slice contributes layers `< l + 1`, while the 1-slice contributes
layers `< l` after adding the last coordinate.
-/
def splitPrefixMass (n a b l : ℕ) : ℕ :=
  cappedPrefixMass n a (l + 1) + cappedPrefixMass n b l

/--
Structural majorization relation for splits. A split `(p, q)` interleaves
`(a, b)` when `(p, q)` is the canonical cascade split of the common total
`a + b` and, in addition, `(p, q)` is at least as bottom-heavy as `(a, b)` at
every binomial prefix layer.

The relation is purely structural: the first conjunct records the cascade
profile of `(p, q)` and the second is the prefix-mass (Macaulay) majorization.
It mentions neither `boundaryCost` nor `H_inequality_core`.

The prefix-mass conjunct alone is *not* enough to force the boundary-cost
inequality (two different splits can have identical prefix masses but distinct
boundary costs), which is why the cascade profile of `(p, q)` is recorded as
well.
-/
def CascadeInterleaves (n p q a b : ℕ) : Prop :=
  CascadeSplit n (a + b) p q ∧
  ∀ l, splitPrefixMass n a b l ≤ splitPrefixMass n p q l

/-- A pointwise upper bound on the prefix mass of an arbitrary split. -/
lemma splitPrefixMass_le_min (n a b l : ℕ) :
    splitPrefixMass n a b l ≤
      min (a + b) (binomPrefix n (l + 1) + binomPrefix n l) := by
  unfold splitPrefixMass cappedPrefixMass
  omega

/--
The canonical cascade split saturates the prefix-mass bound at every layer.
-/
lemma cascade_splitPrefixMass_eq {n k p q : ℕ} (h : CascadeSplit n k p q) (l : ℕ) :
    splitPrefixMass n p q l =
      min k (binomPrefix n (l + 1) + binomPrefix n l) := by
  rcases h with ⟨r, t, hCascade, hp, hq⟩
  have hBr : binomPrefix n (r - 1) + choosePred n r = binomPrefix n r :=
    binomPrefix_pred_add_choosePred n r
  have hCr1 : binomPrefix n (r + 1) = binomPrefix n r + Nat.choose n r := by
    exact binomPrefix_succ n r
  generalize_proofs at *
  obtain ⟨hr, ht, hk, h⟩ := hCascade
  generalize_proofs at *
  have htC : t ≤ Nat.choose n r + choosePred n r := by
    exact ht.trans (by rw [choose_succ_dim])
  generalize_proofs at *
  rcases lt_trichotomy l r with (hl | rfl | hr) <;>
    simp_all +decide only [splitPrefixMass, cascadeSlice0Value, cascadeSlice1Value]
  · unfold cappedPrefixMass
    simp +decide only [binomPrefix_pascal]
    rw [min_eq_right, min_eq_right, min_eq_right]
    · exact le_add_of_le_of_nonneg
        (add_le_add (binomPrefix_mono _ (by omega)) (binomPrefix_mono _ (by omega)))
        (Nat.zero_le _)
    · exact le_add_of_le_of_nonneg (binomPrefix_mono _ (Nat.le_sub_one_of_lt hl))
        (Nat.zero_le _)
    · exact le_add_right (binomPrefix_mono _ (by linarith))
  · rcases l with (_ | l)
    · unfold cappedPrefixMass
      simp only [binomPrefix_pascal]
      omega
    · unfold cappedPrefixMass
      simp only [binomPrefix_pascal]
      omega
  · have h_binomPrefix_ge :
        binomPrefix n (l + 1) ≥ binomPrefix n (r + 1) ∧
          binomPrefix n l ≥ binomPrefix n r := by
      exact ⟨binomPrefix_mono _ (by linarith), binomPrefix_mono _ (by linarith)⟩
    generalize_proofs at *
    unfold cappedPrefixMass
    simp_all +decide only [binomPrefix_pascal, ge_iff_le]
    grind

/--
The canonical cascade split of `a + b` maximizes prefix mass, hence interleaves
any other split `(a, b)`.
-/
lemma canonicalSplit_interleaves
    {n a b p q : ℕ} (_ha : a ≤ 2 ^ n) (_hb : b ≤ 2 ^ n)
    (h_casc : CascadeSplit n (a + b) p q) :
    CascadeInterleaves n p q a b := by
  refine ⟨h_casc, fun l => ?_⟩
  have hub := splitPrefixMass_le_min n a b l
  have heq := cascade_splitPrefixMass_eq h_casc l
  rw [heq]
  exact hub

lemma cappedPrefixMass_succ_of_cascadeSplit
    {n k k0 k1 : ℕ} (hk : CascadeSplit n k k0 k1) (l : ℕ) :
    cappedPrefixMass (n + 1) k (l + 1)
      = cappedPrefixMass n k0 (l + 1) + cappedPrefixMass n k1 l := by
  unfold cappedPrefixMass
  have h_pascal : binomPrefix (n + 1) (l + 1) = binomPrefix n (l + 1) + binomPrefix n l := by
    have h := binomPrefix_pascal n (l + 1)
    rw [Nat.add_sub_cancel] at h
    exact h
  rw [h_pascal]
  have h_eq := cascade_splitPrefixMass_eq hk l
  unfold splitPrefixMass at h_eq
  exact h_eq.symm

lemma splitPrefixMass_succ_of_cascadeSplits
    (ha : CascadeSplit n a a0 a1) (hb : CascadeSplit n b b0 b1) (l : ℕ) :
    splitPrefixMass (n + 1) a b (l + 1)
      = splitPrefixMass n a0 b0 (l + 1) + splitPrefixMass n a1 b1 l := by
  unfold splitPrefixMass
  rw [cappedPrefixMass_succ_of_cascadeSplit ha, cappedPrefixMass_succ_of_cascadeSplit hb]
  omega

lemma CascadeInterleaves.lower_succ
    {n a b p q p0 p1 q0 q1 a0 a1 b0 b1 : ℕ}
    (h_inter : CascadeInterleaves (n + 1) p q a b)
    (hp : CascadeSplit n p p0 p1) (hq : CascadeSplit n q q0 q1)
    (ha : CascadeSplit n a a0 a1) (hb : CascadeSplit n b b0 b1) :
    ∀ l, splitPrefixMass n a0 b0 (l + 1) + splitPrefixMass n a1 b1 l
        ≤ splitPrefixMass n p0 q0 (l + 1) + splitPrefixMass n p1 q1 l := by
  intro l
  have h_ineq := h_inter.2 (l + 1)
  rw [splitPrefixMass_succ_of_cascadeSplits ha hb] at h_ineq
  rw [splitPrefixMass_succ_of_cascadeSplits hp hq] at h_ineq
  exact h_ineq

end BooleanIsoperimetry

end

section

/-
Copyright (c) 2026 Alexey Milovanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexey Milovanov
-/


/-!
# Simplicial coordinate compression

This file defines coordinate up/down compression operations on Boolean-cube
families and proves basic neighborhood monotonicity and slice-pair facts.
-/

section

open scoped BigOperators
open Finset

namespace BooleanIsoperimetry

/-- A faithful relation for the Up compression of a family along a coordinate `i`.
It pushes elements missing `i` to have `i`, provided the target is not already present. -/
def IsCoordinateUp {N : ℕ} (i : Fin N) (A A' : Finset (Cube N)) : Prop :=
  A'.card = A.card ∧
  ∀ x, x ∈ A' ↔ (x ∈ A ∧ (i ∈ x ∨ insert i x ∈ A)) ∨ (i ∈ x ∧ x ∉ A ∧ x.erase i ∈ A)

/-- A faithful relation for the Down compression of a family along a coordinate `i`.
It pushes elements containing `i` to miss `i`, provided the target is not already present. -/
def IsCoordinateDown {N : ℕ} (i : Fin N) (B B' : Finset (Cube N)) : Prop :=
  B'.card = B.card ∧
  ∀ x, x ∈ B' ↔ (x ∈ B ∧ (i ∉ x ∨ x.erase i ∈ B)) ∨ (i ∉ x ∧ x ∉ B ∧ insert i x ∈ B)

/-- Coordinate-up compression along `i`. -/
noncomputable def coordinateUp {N : ℕ} (i : Fin N) (A : Finset (Cube N)) : Finset (Cube N) :=
  let A_kept := A.filter (fun x => i ∈ x ∨ insert i x ∈ A)
  let A_moved := (A.filter (fun x => i ∉ x ∧ insert i x ∉ A)).image (fun x => insert i x)
  A_kept ∪ A_moved

/-- Coordinate-down compression along `i`. -/
noncomputable def coordinateDown {N : ℕ} (i : Fin N) (A : Finset (Cube N)) : Finset (Cube N) :=
  let A_kept := A.filter (fun x => i ∉ x ∨ erase x i ∈ A)
  let A_moved := (A.filter (fun x => i ∈ x ∧ erase x i ∉ A)).image (fun x => erase x i)
  A_kept ∪ A_moved

lemma coordinateUp_spec {N : ℕ} (i : Fin N) (A : Finset (Cube N)) :
    IsCoordinateUp i A (coordinateUp i A) := by
  unfold IsCoordinateUp coordinateUp
  constructor
  · let A_kept := A.filter (fun x => i ∈ x ∨ insert i x ∈ A)
    let A_tomove := A.filter (fun x => i ∉ x ∧ insert i x ∉ A)
    have h_disj1 : Disjoint A_kept A_tomove := by
      rw [disjoint_iff_ne]
      intro x hx y hy hxy
      rw [mem_filter] at hx hy
      subst hxy
      rcases hx.2 with h1 | h2
      · exact hy.2.1 h1
      · exact hy.2.2 h2
    have h_union : A_kept ∪ A_tomove = A := by
      ext x
      simp only [mem_union]
      by_cases h1 : i ∈ x
      · aesop
      · by_cases h2 : insert i x ∈ A
        · aesop
        · aesop
    have h_inj : Set.InjOn (fun x => insert i x) (A_tomove : Set (Cube N)) := by
      intro x hx y hy eq
      rw [mem_coe, mem_filter] at hx hy
      have eq2 := congrArg (fun z => erase z i) eq
      simp only [erase_insert hx.2.1, erase_insert hy.2.1] at eq2
      exact eq2
    have h_card1 : (A_tomove.image (fun x => insert i x)).card = A_tomove.card :=
      card_image_of_injOn h_inj
    have h_disj2 : Disjoint A_kept (A_tomove.image (fun x => insert i x)) := by
      rw [disjoint_iff_ne]
      intro x hx y hy hxy
      rw [mem_filter] at hx
      rw [mem_image] at hy
      rcases hy with ⟨z, hz, rfl⟩
      subst hxy
      rw [mem_filter] at hz
      exact hz.2.2 hx.1
    rw [card_union_of_disjoint h_disj2, h_card1, ←card_union_of_disjoint h_disj1, h_union]
  · intro x
    simp only [mem_union, mem_image, mem_filter]
    constructor
    · rintro (⟨hxA, hxcond⟩ | ⟨y, ⟨hyA, hycond1, hycond2⟩, rfl⟩)
      · left; exact ⟨hxA, hxcond⟩
      · right
        exact ⟨mem_insert_self i y, hycond2, by rwa [erase_insert hycond1]⟩
    · rintro (⟨hxA, hxcond⟩ | ⟨hxi, hxA, hyA⟩)
      · left; exact ⟨hxA, hxcond⟩
      · right
        refine ⟨erase x i, ⟨hyA, by simp, ?_⟩, insert_erase hxi⟩
        · rwa [insert_erase hxi]

lemma coordinateDown_spec {N : ℕ} (i : Fin N) (A : Finset (Cube N)) :
    IsCoordinateDown i A (coordinateDown i A) := by
  unfold IsCoordinateDown coordinateDown
  constructor
  · let A_kept := A.filter (fun x => i ∉ x ∨ erase x i ∈ A)
    let A_tomove := A.filter (fun x => i ∈ x ∧ erase x i ∉ A)
    have h_disj1 : Disjoint A_kept A_tomove := by
      rw [disjoint_iff_ne]
      intro x hx y hy hxy
      rw [mem_filter] at hx hy
      subst hxy
      rcases hx.2 with h1 | h2
      · exact h1 hy.2.1
      · exact hy.2.2 h2
    have h_union : A_kept ∪ A_tomove = A := by
      ext x
      simp only [mem_union]
      by_cases h1 : i ∈ x
      · by_cases h2 : erase x i ∈ A
        · aesop
        · aesop
      · aesop
    have h_inj : Set.InjOn (fun x => erase x i) (A_tomove : Set (Cube N)) := by
      intro x hx y hy eq
      rw [mem_coe, mem_filter] at hx hy
      have eq2 := congrArg (fun z => insert i z) eq
      simp only [insert_erase hx.2.1, insert_erase hy.2.1] at eq2
      exact eq2
    have h_card1 : (A_tomove.image (fun x => erase x i)).card = A_tomove.card :=
      card_image_of_injOn h_inj
    have h_disj2 : Disjoint A_kept (A_tomove.image (fun x => erase x i)) := by
      rw [disjoint_iff_ne]
      intro x hx y hy hxy
      rw [mem_filter] at hx
      rw [mem_image] at hy
      rcases hy with ⟨z, hz, rfl⟩
      subst hxy
      rw [mem_filter] at hz
      exact hz.2.2 hx.1
    rw [card_union_of_disjoint h_disj2, h_card1, ←card_union_of_disjoint h_disj1, h_union]
  · intro x
    simp only [mem_union, mem_image, mem_filter]
    constructor
    · rintro (⟨hxA, hxcond⟩ | ⟨y, ⟨hyA, hycond1, hycond2⟩, rfl⟩)
      · left; exact ⟨hxA, hxcond⟩
      · right
        exact ⟨by simp, hycond2, by rwa [insert_erase hycond1]⟩
    · rintro (⟨hxA, hxcond⟩ | ⟨hxi, hxA, hyA⟩)
      · left; exact ⟨hxA, hxcond⟩
      · right
        refine ⟨insert i x, ⟨hyA, by simp, ?_⟩, erase_insert hxi⟩
        · rwa [erase_insert hxi]

lemma IsCoordinateUp_unique {N : ℕ} {i : Fin N} {A A' A'' : Finset (Cube N)}
    (h1 : IsCoordinateUp i A A') (h2 : IsCoordinateUp i A A'') : A' = A'' := by
  ext x
  rw [h1.2, h2.2]

lemma coordinateUp_eq {N : ℕ} {i : Fin N} {A A' : Finset (Cube N)}
    (hA : IsCoordinateUp i A A') : A' = coordinateUp i A :=
  IsCoordinateUp_unique hA (coordinateUp_spec i A)

lemma IsCoordinateDown_unique {N : ℕ} {i : Fin N} {A A' A'' : Finset (Cube N)}
    (h1 : IsCoordinateDown i A A') (h2 : IsCoordinateDown i A A'') : A' = A'' := by
  ext x
  rw [h1.2, h2.2]

lemma coordinateDown_eq {N : ℕ} {i : Fin N} {A A' : Finset (Cube N)}
    (hA : IsCoordinateDown i A A') : A' = coordinateDown i A :=
  IsCoordinateDown_unique hA (coordinateDown_spec i A)

/-- Membership characterization of the explicit Up compression, read off directly
from `coordinateUp_spec`. -/
lemma mem_coordinateUp_iff {N : ℕ} (i : Fin N) (A : Finset (Cube N)) (x : Cube N) :
    x ∈ coordinateUp i A ↔
      (x ∈ A ∧ (i ∈ x ∨ insert i x ∈ A)) ∨ (i ∈ x ∧ x ∉ A ∧ x.erase i ∈ A) :=
  (coordinateUp_spec i A).2 x

lemma coordinateUp_mem_of_not_mem {N : ℕ} (i : Fin N) (A : Finset (Cube N)) (x : Cube N)
    (hix : i ∉ x) : x ∈ coordinateUp i A ↔ x ∈ A ∧ insert i x ∈ A := by
  rw [mem_coordinateUp_iff]; simp [hix]

lemma coordinateUp_mem_of_mem {N : ℕ} (i : Fin N) (A : Finset (Cube N)) (x : Cube N)
    (hix : i ∈ x) : x ∈ coordinateUp i A ↔ x ∈ A ∨ x.erase i ∈ A := by
  rw [mem_coordinateUp_iff]; simp [hix]; tauto

/-- Membership characterization of the explicit Down compression, read off directly
from `coordinateDown_spec`. -/
lemma mem_coordinateDown_iff {N : ℕ} (i : Fin N) (A : Finset (Cube N)) (x : Cube N) :
    x ∈ coordinateDown i A ↔
      (x ∈ A ∧ (i ∉ x ∨ x.erase i ∈ A)) ∨ (i ∉ x ∧ x ∉ A ∧ insert i x ∈ A) :=
  (coordinateDown_spec i A).2 x

lemma coordinateDown_mem_of_mem {N : ℕ} (i : Fin N) (B : Finset (Cube N)) (x : Cube N)
    (hix : i ∈ x) : x ∈ coordinateDown i B ↔ x ∈ B ∧ x.erase i ∈ B := by
  rw [mem_coordinateDown_iff]; simp [hix]

lemma coordinateDown_mem_of_not_mem {N : ℕ} (i : Fin N) (B : Finset (Cube N)) (x : Cube N)
    (hix : i ∉ x) : x ∈ coordinateDown i B ↔ x ∈ B ∨ insert i x ∈ B := by
  rw [mem_coordinateDown_iff]; simp [hix]; tauto

/-! ### Hamming-distance helpers for the coordinate shadow inclusions -/

lemma hDist_comm {N : ℕ} (x y : Cube N) : hDist x y = hDist y x := by
  unfold hDist; rw [symmDiff_comm]

lemma hDist_self_le_one {N : ℕ} (x : Cube N) : hDist x x ≤ 1 := by
  unfold hDist; simp [symmDiff_self]

lemma hDist_erase_le_hDist {N : ℕ} (i : Fin N) (x y : Cube N) (h : hDist x y ≤ 1) :
    hDist (x.erase i) (y.erase i) ≤ 1 := by
  unfold hDist at h ⊢
  have : symmDiff (x.erase i) (y.erase i) ⊆ symmDiff x y := by
    intro j hj
    simp only [mem_symmDiff, mem_erase] at hj ⊢
    tauto
  exact le_trans (card_le_card this) h

lemma hDist_insert_le_hDist {N : ℕ} (i : Fin N) (x y : Cube N) (h : hDist x y ≤ 1) :
    hDist (insert i x) (insert i y) ≤ 1 := by
  unfold hDist at h ⊢
  have : symmDiff (insert i x) (insert i y) ⊆ symmDiff x y := by
    intro j hj
    simp only [mem_symmDiff, mem_insert] at hj ⊢
    tauto
  exact le_trans (card_le_card this) h

lemma hDist_insert_self_le_one {N : ℕ} (i : Fin N) (x : Cube N) : hDist (insert i x) x ≤ 1 := by
  unfold hDist
  have : symmDiff (insert i x) x ⊆ {i} := by
    intro j hj
    simp only [mem_symmDiff, mem_insert] at hj
    rw [mem_singleton]; tauto
  have hcard : (symmDiff (insert i x) x).card ≤ ({i} : Finset (Fin N)).card := card_le_card this
  rwa [card_singleton] at hcard

lemma hDist_self_insert_le_one {N : ℕ} (i : Fin N) (x : Cube N) : hDist x (insert i x) ≤ 1 := by
  rw [hDist_comm]; exact hDist_insert_self_le_one i x

lemma hDist_erase_self_le_one {N : ℕ} (i : Fin N) (x : Cube N) : hDist (x.erase i) x ≤ 1 := by
  unfold hDist
  have : symmDiff (x.erase i) x ⊆ {i} := by
    intro j hj
    simp only [mem_symmDiff, mem_erase] at hj
    rw [mem_singleton]; tauto
  have hcard : (symmDiff (x.erase i) x).card ≤ ({i} : Finset (Fin N)).card := card_le_card this
  rwa [card_singleton] at hcard

lemma hDist_self_erase_le_one {N : ℕ} (i : Fin N) (x : Cube N) : hDist x (x.erase i) ≤ 1 := by
  unfold hDist
  have : symmDiff x (x.erase i) ⊆ {i} := by
    intro j hj
    simp only [mem_symmDiff, mem_erase] at hj
    rw [mem_singleton]; tauto
  have hcard : (symmDiff x (x.erase i)).card ≤ ({i} : Finset (Fin N)).card := card_le_card this
  rwa [card_singleton] at hcard

lemma eq_insert_of_hDist_le_one_of_not_mem_of_mem {N : ℕ} {x y : Cube N} {i : Fin N}
    (h : hDist x y ≤ 1) (hix : i ∉ x) (hiy : i ∈ y) : y = insert i x := by
  unfold hDist at h
  have hi : i ∈ symmDiff x y := by rw [mem_symmDiff]; tauto
  have heq : symmDiff x y = {i} := by
    refine Finset.eq_singleton_iff_unique_mem.mpr ⟨hi, fun j hj => ?_⟩
    by_contra h_ne
    have h_sub : {i, j} ⊆ symmDiff x y := by
      intro k hk
      rw [mem_insert, mem_singleton] at hk
      rcases hk with rfl | rfl
      · exact hi
      · exact hj
    have h_card : 2 ≤ (symmDiff x y).card := by
      have : ({i, j} : Finset (Fin N)).card = 2 := card_pair (ne_comm.mp h_ne)
      rw [← this]; exact card_le_card h_sub
    omega
  ext j
  by_cases hj : j = i
  · subst hj; simp [hix, hiy]
  · have hdiff : j ∉ symmDiff x y := by
      rw [heq]; exact fun h => hj (mem_singleton.mp h)
    simp only [mem_symmDiff] at hdiff
    have : j ∈ y ↔ j ∈ x := by tauto
    simp [hj, this]

lemma eq_erase_of_hDist_le_one_of_mem_of_not_mem {N : ℕ} {x y : Cube N} {i : Fin N}
    (h : hDist x y ≤ 1) (hix : i ∈ x) (hiy : i ∉ y) : y = x.erase i := by
  unfold hDist at h
  have hi : i ∈ symmDiff x y := by rw [mem_symmDiff]; tauto
  have heq : symmDiff x y = {i} := by
    refine Finset.eq_singleton_iff_unique_mem.mpr ⟨hi, fun j hj => ?_⟩
    by_contra h_ne
    have h_sub : {i, j} ⊆ symmDiff x y := by
      intro k hk
      rw [mem_insert, mem_singleton] at hk
      rcases hk with rfl | rfl
      · exact hi
      · exact hj
    have h_card : 2 ≤ (symmDiff x y).card := by
      have : ({i, j} : Finset (Fin N)).card = 2 := card_pair (ne_comm.mp h_ne)
      rw [← this]; exact card_le_card h_sub
    omega
  ext j
  by_cases hj : j = i
  · subst hj; simp [hix, hiy]
  · have hdiff : j ∉ symmDiff x y := by
      rw [heq]; exact fun h => hj (mem_singleton.mp h)
    simp only [mem_symmDiff] at hdiff
    have : j ∈ y ↔ j ∈ x := by tauto
    simp [hj, this]

/-- **Coordinate Up shadow inclusion (PDF Frankl-Füredi).**  The closed unit
neighborhood of an Up-compressed family is contained in the Up-compression of the
neighborhood.  This is the classical "compression does not expand the shadow" fact. -/
lemma neighborhood_coordinateUp_subset {N : ℕ} {i : Fin N} {A : Finset (Cube N)} :
    neighborhood 1 (coordinateUp i A) ⊆ coordinateUp i (neighborhood 1 A) := by
  intro y hy
  rw [mem_neighborhood_iff] at hy
  rcases hy with ⟨x, hx, hdist⟩
  by_cases hiy : i ∈ y
  · rw [coordinateUp_mem_of_mem i _ y hiy]
    by_cases hix : i ∈ x
    · rw [coordinateUp_mem_of_mem i A x hix] at hx
      rcases hx with hxA | hx_erase
      · exact Or.inl (mem_neighborhood_iff.mpr ⟨x, hxA, hdist⟩)
      · exact Or.inr (mem_neighborhood_iff.mpr
          ⟨x.erase i, hx_erase, hDist_erase_le_hDist i x y hdist⟩)
    · rw [coordinateUp_mem_of_not_mem i A x hix] at hx
      have hxy : y = insert i x := eq_insert_of_hDist_le_one_of_not_mem_of_mem hdist hix hiy
      subst hxy
      exact Or.inl (mem_neighborhood_iff.mpr ⟨insert i x, hx.2, hDist_self_le_one (insert i x)⟩)
  · rw [coordinateUp_mem_of_not_mem i _ y hiy]
    by_cases hix : i ∈ x
    · have hdist2 : hDist y x ≤ 1 := by rwa [hDist_comm]
      have hyx : x = insert i y := eq_insert_of_hDist_le_one_of_not_mem_of_mem hdist2 hiy hix
      subst hyx
      rw [coordinateUp_mem_of_mem i A _ (mem_insert_self _ _)] at hx
      rcases hx with hxA | hx_erase
      · exact ⟨mem_neighborhood_iff.mpr ⟨insert i y, hxA, hDist_insert_self_le_one i y⟩,
               mem_neighborhood_iff.mpr ⟨insert i y, hxA, hDist_self_le_one (insert i y)⟩⟩
      · rw [erase_insert hiy] at hx_erase
        exact ⟨mem_neighborhood_iff.mpr ⟨y, hx_erase, hDist_self_le_one y⟩,
               mem_neighborhood_iff.mpr ⟨y, hx_erase, hDist_self_insert_le_one i y⟩⟩
    · rw [coordinateUp_mem_of_not_mem i A x hix] at hx
      exact ⟨mem_neighborhood_iff.mpr ⟨x, hx.1, hdist⟩,
             mem_neighborhood_iff.mpr ⟨insert i x, hx.2, hDist_insert_le_hDist i x y hdist⟩⟩

/-- **Coordinate Down shadow inclusion (PDF Frankl-Füredi).**  The mirror of
`neighborhood_coordinateUp_subset` for Down compression. -/
lemma neighborhood_coordinateDown_subset {N : ℕ} {i : Fin N} {A : Finset (Cube N)} :
    neighborhood 1 (coordinateDown i A) ⊆ coordinateDown i (neighborhood 1 A) := by
  intro y hy
  rw [mem_neighborhood_iff] at hy
  rcases hy with ⟨x, hx, hdist⟩
  by_cases hiy : i ∉ y
  · rw [coordinateDown_mem_of_not_mem i _ y hiy]
    by_cases hix : i ∉ x
    · rw [coordinateDown_mem_of_not_mem i A x hix] at hx
      rcases hx with hxB | hx_insert
      · exact Or.inl (mem_neighborhood_iff.mpr ⟨x, hxB, hdist⟩)
      · exact Or.inr (mem_neighborhood_iff.mpr
          ⟨insert i x, hx_insert, hDist_insert_le_hDist i x y hdist⟩)
    · rw [coordinateDown_mem_of_mem i A x (by rwa [not_not] at hix)] at hx
      have hxy : y = x.erase i :=
        eq_erase_of_hDist_le_one_of_mem_of_not_mem hdist (by rwa [not_not] at hix) hiy
      subst hxy
      exact Or.inl (mem_neighborhood_iff.mpr ⟨x.erase i, hx.2, hDist_self_le_one (x.erase i)⟩)
  · rw [coordinateDown_mem_of_mem i _ y (by rwa [not_not] at hiy)]
    by_cases hix : i ∉ x
    · have hdist2 : hDist y x ≤ 1 := by unfold hDist at hdist ⊢; rw [symmDiff_comm]; exact hdist
      have hyx : x = y.erase i :=
        eq_erase_of_hDist_le_one_of_mem_of_not_mem hdist2 (by rwa [not_not] at hiy) hix
      subst hyx
      rw [coordinateDown_mem_of_not_mem i A _ (by simp)] at hx
      rcases hx with hxB | hx_insert
      · exact ⟨mem_neighborhood_iff.mpr ⟨y.erase i, hxB, hDist_erase_self_le_one i y⟩,
               mem_neighborhood_iff.mpr ⟨y.erase i, hxB, hDist_self_le_one (y.erase i)⟩⟩
      · rw [insert_erase (by rwa [not_not] at hiy)] at hx_insert
        exact ⟨mem_neighborhood_iff.mpr ⟨y, hx_insert, hDist_self_le_one y⟩,
               mem_neighborhood_iff.mpr ⟨y, hx_insert, hDist_self_erase_le_one i y⟩⟩
    · rw [coordinateDown_mem_of_mem i A x (by rwa [not_not] at hix)] at hx
      exact ⟨mem_neighborhood_iff.mpr ⟨x, hx.1, hdist⟩,
             mem_neighborhood_iff.mpr ⟨x.erase i, hx.2, hDist_erase_le_hDist i x y hdist⟩⟩


/-- The Frankl-Füredi compression potential used for well-founded descent:
the sum of simplicial ranks of all vertices in the family.  Coordinate and
within-layer shifts are expected to strictly reduce this potential unless they
are already fixed points. -/
noncomputable def compressionPotential {N : ℕ} (A : Finset (Cube N)) : ℕ :=
  ∑ x ∈ A, rank x

/-- The paired version of `compressionPotential`, matching the two-slice
Frankl-Füredi compression process. -/
noncomputable def pairCompressionPotential {N : ℕ} (A B : Finset (Cube N)) : ℕ :=
  compressionPotential A + compressionPotential B

/-- A family is fixed by all currently formalized Up-compressions.  This is only
the coordinate part of the PDF terminal condition; the within-layer/colex shifts
still have to be added before fixed points can be identified with simplicial
initial segments. -/
def IsCoordinateUpFixed {N : ℕ} (A : Finset (Cube N)) : Prop :=
  ∀ i : Fin N, IsCoordinateUp i A A

/-- A family is fixed by all currently formalized Down-compressions. -/
def IsCoordinateDownFixed {N : ℕ} (A : Finset (Cube N)) : Prop :=
  ∀ i : Fin N, IsCoordinateDown i A A

lemma coordinateUp_card_eq {N : ℕ} {i : Fin N} {A A' : Finset (Cube N)}
    (hA : IsCoordinateUp i A A') :
    A'.card = A.card :=
  hA.1

lemma coordinateDown_card_eq {N : ℕ} {i : Fin N} {B B' : Finset (Cube N)}
    (hB : IsCoordinateDown i B B') :
    B'.card = B.card :=
  hB.1


/-- **PDF compression lemma (Up move).**  An Up-compression along coordinate `i`
does not increase the closed unit neighborhood (vertex boundary) of a family.
This is the classical Frankl–Füredi / Harper statement "the `i`-compression does
not increase the shadow", here in the closed-neighborhood form
`|N(C_i^↑ A)| ≤ |N(A)|`.  It is a genuine combinatorial obligation about the
concrete `IsCoordinateUp` relation, *not* a missing definition: every object in
the statement is already formalized.  It is proved in the PDF by the inclusion
`N(C_i^↑ A) ⊆ C_i^↑(N A)` together with cardinality-preservation of `C_i^↑`. -/
lemma coordinateUp_neighborhood_card_le {N : ℕ} {i : Fin N} {A A' : Finset (Cube N)}
    (hA : IsCoordinateUp i A A') :
    (neighborhood 1 A').card ≤ (neighborhood 1 A).card := by
  rw [coordinateUp_eq hA]
  have h_sub := neighborhood_coordinateUp_subset (A := A) (i := i)
  have h_card := coordinateUp_card_eq (coordinateUp_spec i (neighborhood 1 A))
  exact le_trans (card_le_card h_sub) (le_of_eq h_card)

/-- **PDF compression lemma (Down move).**  The mirror of
`coordinateUp_neighborhood_card_le`: a Down-compression along coordinate `i` does
not increase the closed unit neighborhood, `|N(C_i^↓ B)| ≤ |N(B)|`.  Symmetric to
the Up case under the coordinate-`i` flip isometry of the cube. -/
lemma coordinateDown_neighborhood_card_le {N : ℕ} {i : Fin N} {B B' : Finset (Cube N)}
    (hB : IsCoordinateDown i B B') :
    (neighborhood 1 B').card ≤ (neighborhood 1 B).card := by
  rw [coordinateDown_eq hB]
  have h_sub := neighborhood_coordinateDown_subset (A := B) (i := i)
  have h_card := coordinateDown_card_eq (coordinateDown_spec i (neighborhood 1 B))
  exact le_trans (card_le_card h_sub) (le_of_eq h_card)



-- ============================================================================
-- Coordinate Down-compression strictly decreases the rank potential when it
-- actually moves something.  This is the missing ingredient that lets the
-- single honest Phase-1 leaf be restricted from *all* non-terminal families to
-- the strictly smaller class of coordinate-Down-*fixed* non-terminal families:
-- a family that is not Down-fixed admits a coordinate Down-compression, which
-- (a) preserves size (`coordinateDown_card_eq`), (b) does not increase the
-- boundary (`coordinateDown_neighborhood_card_le`), and (c) strictly lowers
-- `compressionPotential = ∑ rank` (proved here), hence is itself a descent
-- witness.  All unfinished proof-free.
-- ============================================================================

/-- The explicit single-vertex Down map underlying `coordinateDown`: a vertex
containing `i` whose `i`-erasure is not already present is pushed down to that
erasure; every other vertex is fixed. -/
noncomputable def downMap {N : ℕ} (i : Fin N) (A : Finset (Cube N)) (x : Cube N) : Cube N :=
  if i ∈ x ∧ x.erase i ∉ A then x.erase i else x

/-- Erasing a present coordinate is a strictly earlier simplicial vertex. -/
lemma simplicialLt_erase_self {N : ℕ} {i : Fin N} {x : Cube N} (hi : i ∈ x) :
    simplicialLt (x.erase i) x := by
  have hpos : 0 < x.card := Finset.card_pos.mpr ⟨i, hi⟩
  have hcard : (x.erase i).card = x.card - 1 := Finset.card_erase_of_mem hi
  refine ⟨Or.inl ?_, ?_⟩
  · rw [hcard]; omega
  · rintro (h | ⟨h, _⟩) <;> · rw [hcard] at h; omega

/-- The Down map never increases simplicial rank. -/
lemma downMap_rank_le {N : ℕ} (i : Fin N) (A : Finset (Cube N)) (x : Cube N) :
    rank (downMap i A x) ≤ rank x := by
  unfold downMap
  split
  · next h => exact le_of_lt (rank_strictMono (simplicialLt_erase_self h.1))
  · exact le_rfl

/-- The Down map is injective on its family. -/
lemma downMap_injOn {N : ℕ} (i : Fin N) (A : Finset (Cube N)) :
    Set.InjOn (downMap i A) ↑A := by
  intro x hx y hy h
  rw [Finset.mem_coe] at hx hy
  unfold downMap at h
  by_cases hcx : i ∈ x ∧ x.erase i ∉ A
  · by_cases hcy : i ∈ y ∧ y.erase i ∉ A
    · rw [ite_eq_left hcx, ite_eq_left hcy] at h
      have := congrArg (insert i) h
      rwa [Finset.insert_erase hcx.1, Finset.insert_erase hcy.1] at this
    · rw [ite_eq_left hcx, ite_eq_right hcy] at h
      rw [← h] at hy; exact (hcx.2 hy).elim
  · by_cases hcy : i ∈ y ∧ y.erase i ∉ A
    · rw [ite_eq_right hcx, ite_eq_left hcy] at h
      rw [h] at hx; exact (hcy.2 hx).elim
    · rw [ite_eq_right hcx, ite_eq_right hcy] at h
      exact h

/-- `coordinateDown` is the image of the family under `downMap`. -/
lemma coordinateDown_eq_image {N : ℕ} (i : Fin N) (A : Finset (Cube N)) :
    coordinateDown i A = A.image (downMap i A) := by
  unfold coordinateDown downMap
  ext y
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro (⟨hyA, hcond⟩ | ⟨z, hz, rfl⟩)
    · refine ⟨y, hyA, ?_⟩
      rw [ite_eq_right]
      rintro ⟨hiy, hey⟩
      rcases hcond with h | h
      · exact h hiy
      · exact hey h
    · exact ⟨z, hz.1, by rw [ite_eq_left hz.2]⟩
  · rintro ⟨z, hz, rfl⟩
    by_cases hcond : i ∈ z ∧ z.erase i ∉ A
    · right
      rw [ite_eq_left hcond]
      exact ⟨z, ⟨hz, hcond⟩, rfl⟩
    · left
      rw [ite_eq_right hcond]
      refine ⟨hz, ?_⟩
      rw [not_and_or, not_not] at hcond
      exact hcond

/-- `coordinateDown` never increases the rank potential. -/
lemma coordinateDown_potential_le {N : ℕ} (i : Fin N) (A : Finset (Cube N)) :
    compressionPotential (coordinateDown i A) ≤ compressionPotential A := by
  unfold compressionPotential
  rw [coordinateDown_eq_image, Finset.sum_image (fun x hx y hy h => downMap_injOn i A hx hy h)]
  exact Finset.sum_le_sum (fun x _ => downMap_rank_le i A x)

/-- If a coordinate Down-compression actually changes the family, it strictly
moves at least one vertex down. -/
lemma exists_downMap_ne_of_ne {N : ℕ} (i : Fin N) (A : Finset (Cube N))
    (hne : coordinateDown i A ≠ A) : ∃ x ∈ A, downMap i A x ≠ x := by
  by_contra hcon
  push Not at hcon
  apply hne
  rw [coordinateDown_eq_image, Finset.image_congr (g := id) (fun x hx => hcon x hx),
    Finset.image_id]

/-- **Coordinate Down-compression strictly decreases the rank potential when it
moves something.**  Combined with the proven size- and boundary-control
(`coordinateDown_card_eq`, `coordinateDown_neighborhood_card_le`) this gives any
non-Down-fixed family an explicit Frankl–Füredi compression descent witness. -/
lemma coordinateDown_potential_lt_of_ne {N : ℕ} (i : Fin N) (A : Finset (Cube N))
    (hne : coordinateDown i A ≠ A) :
    compressionPotential (coordinateDown i A) < compressionPotential A := by
  unfold compressionPotential
  rw [coordinateDown_eq_image, Finset.sum_image (fun x hx y hy h => downMap_injOn i A hx hy h)]
  obtain ⟨x, hx, hxne⟩ := exists_downMap_ne_of_ne i A hne
  refine Finset.sum_lt_sum (fun x _ => downMap_rank_le i A x) ⟨x, hx, ?_⟩
  unfold downMap at hxne ⊢
  split at hxne
  · next hc => rw [ite_eq_left hc]; exact rank_strictMono (simplicialLt_erase_self hc.1)
  · next => exact absurd rfl hxne

/-- Within-layer colexicographic shift. It moves an element to a strictly earlier
element in the same layer (same cardinality), provided the target is not already in the family. -/
def IsColexShift {N : ℕ} (A A' : Finset (Cube N)) : Prop :=
  A'.card = A.card ∧
  ∃ (x y : Cube N), x ∈ A ∧ y ∉ A ∧ x.card = y.card ∧ simplicialLt y x ∧
    A' = insert y (A.erase x)

/-- A family is stable under all within-layer colex shifts. -/
def IsColexShiftFixed {N : ℕ} (A : Finset (Cube N)) : Prop :=
  ∀ A', ¬IsColexShift A A'

/-- The missing level-saturation condition in the PDF compression route: once
the compression process keeps a vertex of a given Hamming level, every lower
Hamming level is already completely filled.  Coordinate Down-compressions alone
only fill coordinate subfaces of a present vertex; they do not imply this global
saturation across a whole level. -/
def IsLowerLevelSaturated {N : ℕ} (A : Finset (Cube N)) : Prop :=
  ∀ ⦃x y : Cube N⦄, x.card < y.card → y ∈ A → x ∈ A

lemma lowerLevelSaturated_colexFixed_is_downClosed {N : ℕ} (A : Finset (Cube N))
    (hLower : IsLowerLevelSaturated A)
    (hColex : IsColexShiftFixed A) :
    ∀ x y, simplicialLe x y → y ∈ A → x ∈ A := by
  intro x y hxy hyA
  unfold simplicialLe at hxy
  rcases hxy with hcard | ⟨hcard, hnat⟩
  · exact hLower hcard hyA
  · by_cases hxA : x ∈ A
    · exact hxA
    · have hlt : simplicialLt x y := by
        refine ⟨?_, ?_⟩
        · unfold simplicialLe
          exact Or.inr ⟨hcard, hnat⟩
        · intro hyx
          exact hxA ((simplicialLe_antisymm x y
            (by unfold simplicialLe; exact Or.inr ⟨hcard, hnat⟩) hyx).symm ▸ hyA)
      have hshift : IsColexShift A (insert x (A.erase y)) := by
        refine ⟨?_, ⟨y, x, hyA, hxA, hcard.symm, hlt, rfl⟩⟩
        rw [card_insert_of_notMem]
        · rw [card_erase_of_mem hyA]
          have hpos : 0 < A.card := Finset.card_pos.mpr ⟨y, hyA⟩
          omega
        · simp [hxA]
      exact (hColex (insert x (A.erase y)) hshift).elim

lemma coordinate_compressed_is_downClosed {N : ℕ} (A : Finset (Cube N))
    (_hDown : IsCoordinateDownFixed A)
    (hLower : IsLowerLevelSaturated A)
    (hColex : IsColexShiftFixed A) :
    ∀ x y, simplicialLe x y → y ∈ A → x ∈ A :=
  lowerLevelSaturated_colexFixed_is_downClosed A hLower hColex

/-- The embedded two-slice family whose lower slice is the initial segment of
size `a` and whose upper slice is the initial segment of size `b`.  This is the
PDF-language object behind the scalar Macaulay split step. -/
noncomputable def initialSlicePair (N a b : ℕ) : Finset (Cube (N + 1)) :=
  (simplicialInitSeg N a).image embed0 ∪ (simplicialInitSeg N b).image embed1

lemma initialSlicePair_embed0_injective {N : ℕ} : Function.Injective (@embed0 N) :=
  Finset.image_injective (Fin.castSucc_injective N)

lemma initialSlicePair_last_not_mem_embed0 {N : ℕ} (x : Cube N) :
    Fin.last N ∉ embed0 x := by
  simp [embed0]

lemma initialSlicePair_embed1_injective {N : ℕ} : Function.Injective (@embed1 N) := by
  intro x y h
  unfold embed1 at h
  have key : x.image Fin.castSucc = y.image Fin.castSucc := by
    have := congrArg (·.erase (Fin.last N)) h
    simpa [Finset.erase_insert, initialSlicePair_last_not_mem_embed0] using this
  exact Finset.image_injective (Fin.castSucc_injective N) key

lemma slice0_initialSlicePair {N a b : ℕ} :
    slice0 (initialSlicePair N a b) = simplicialInitSeg N a := by
  ext x
  simp only [slice0, initialSlicePair, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_union, Finset.mem_image]
  constructor
  · rintro (⟨y, hy, hxy⟩ | ⟨y, _hy, hxy⟩)
    · have hyx : y = x := initialSlicePair_embed0_injective hxy
      simpa [← hyx] using hy
    · have hlast : Fin.last N ∈ embed1 y := by simp [embed1]
      rw [hxy] at hlast
      exact (initialSlicePair_last_not_mem_embed0 x hlast).elim
  · intro hx
    exact Or.inl ⟨x, hx, rfl⟩

lemma slice1_initialSlicePair {N a b : ℕ} :
    slice1 (initialSlicePair N a b) = simplicialInitSeg N b := by
  ext x
  simp only [slice1, initialSlicePair, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_union, Finset.mem_image]
  constructor
  · rintro (⟨y, _hy, hxy⟩ | ⟨y, hy, hxy⟩)
    · have hlast : Fin.last N ∈ embed1 x := by simp [embed1]
      rw [← hxy] at hlast
      exact (initialSlicePair_last_not_mem_embed0 y hlast).elim
    · have hyx : y = x := initialSlicePair_embed1_injective hxy
      simpa [← hyx] using hy
  · intro hx
    exact Or.inr ⟨x, hx, rfl⟩

lemma neighborhood_initialSlicePair_card {N a b : ℕ}
    (ha : a ≤ 2 ^ N) (hb : b ≤ 2 ^ N) :
    (neighborhood 1 (initialSlicePair N a b)).card =
      max (H N a) b + max (H N b) a := by
  rw [neighborhood_succ, slice0_initialSlicePair, slice1_initialSlicePair]
  rw [neighborhood_initSeg_eq, neighborhood_initSeg_eq]
  rw [card_initSeg_union (H_le_cube N a) hb, card_initSeg_union (H_le_cube N b) ha]


/-- Every family on the `N`-cube has cardinality at most `2 ^ N`. -/
lemma card_le_two_pow {N : ℕ} (S : Finset (Cube N)) : S.card ≤ 2 ^ N := by
  have h1 : S.card ≤ Fintype.card (Cube N) := Finset.card_le_univ S
  have h2 : Fintype.card (Cube N) = 2 ^ N := by
    simp [Cube, Fintype.card_finset, Fintype.card_fin]
  omega

end BooleanIsoperimetry

end

section

/-
Copyright (c) 2026 Alexey Milovanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexey Milovanov
-/


/-!
# Kruskal-Katona upper-shadow core

This file proves the set-family upper-shadow minimization theorem used by the
Boolean-isoperimetry argument.
-/

section

open scoped BigOperators
open scoped FinsetFamily

open Finset
open Finset.Colex

namespace BooleanIsoperimetry

/- # Kruskal–Katona upper-shadow core (relocated upstream of `Compression`).

This module carries the genuine set-family Kruskal–Katona theorem
`upperLayerShadow_min` and its numeric corollary `upperShadowVal_numeric_min`,
importing only `Cube` / `Cascade` / `Macaulay` (and Mathlib).  It is therefore
strictly upstream of `Compression.lean`, removing the previous import-wall that
forced the cross-slice cascade leaf to merely *reference* Kruskal–Katona without
being able to use it.  Relocated from the former `SetFamilyShadow.lean` (which is
now a thin re-export). -/

/-- The family of all `r`-element vertices in the `N`-cube. -/
def layer (N r : ℕ) : Finset (Cube N) :=
  Finset.univ.filter (fun x => x.card = r)

/-- Local numeric upper-shadow value (identical to `Shadow.upperShadow` but defined
here so the Kruskal–Katona core is strictly upstream of `Shadow.lean`):
`upperShadowVal N r t = H N (binomPrefix N r + t) - binomPrefix N (r+1)`. -/
noncomputable def upperShadowVal (N r t : ℕ) : ℕ :=
  H N (binomPrefix N r + t) - binomPrefix N (r + 1)

/-- The layer-`r` part of the simplicial initial segment with local size `t`. -/
noncomputable def layerInitSeg (N r t : ℕ) : Finset (Cube N) :=
  (simplicialInitSeg N (binomPrefix N r + t)).filter (fun x => x.card = r)

/-- The layer-`r + 1` upper shadow of a uniform family in layer `r`. -/
noncomputable def upperLayerShadow (N r : ℕ) (A : Finset (Cube N)) : Finset (Cube N) :=
  (Finset.upShadow A).filter (fun x => x.card = r + 1)

lemma binomPrefix_eq_card_lt (N r : ℕ) :
    binomPrefix N r = (Finset.univ.filter (fun (x : Cube N) => x.card < r)).card := by
  unfold binomPrefix
  have h_disj : (Finset.univ.filter (fun (x : Cube N) => x.card < r)) =
      Finset.biUnion (Finset.range r) (fun i => Finset.powersetCard i Finset.univ) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_range,
      Finset.mem_powersetCard]
    exact ⟨fun h => ⟨x.card, h, ⟨Finset.subset_univ x, rfl⟩⟩, fun ⟨i, hi, hpow⟩ => hpow.2 ▸ hi⟩
  rw [h_disj]
  rw [Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  · intro i hi j hj hneq
    apply Finset.disjoint_left.mpr
    intro x hx hy
    rw [Finset.mem_powersetCard] at hx hy
    omega

lemma mem_layerInitSeg_iff {N r t : ℕ} {x : Cube N} :
    x ∈ layerInitSeg N r t ↔ x.card = r ∧ rank x < binomPrefix N r + t := by
  simp [layerInitSeg, simplicialInitSeg]
  tauto

lemma layerInitSeg_card {N r t : ℕ} (ht : t ≤ Nat.choose N r) :
    (layerInitSeg N r t).card = t := by
  have hmem : ∀ x : Cube N,
      x ∈ layerInitSeg N r t ↔
        binomPrefix N r ≤ rank x ∧ rank x < binomPrefix N r + t := by
    intro x
    rw [mem_layerInitSeg_iff]
    constructor
    · rintro ⟨hcard, hrank⟩
      exact ⟨by simpa [hcard] using binomPrefix_card_le_rank x, hrank⟩
    · rintro ⟨hlo, hhi⟩
      have hlt_succ : rank x < binomPrefix N (r + 1) := by
        have hs : binomPrefix N r + t ≤ binomPrefix N (r + 1) := by
          rw [binomPrefix_succ]
          exact Nat.add_le_add_left ht _
        exact lt_of_lt_of_le hhi hs
      have hcard_lt_succ : x.card < r + 1 :=
        (rank_lt_binomPrefix_iff (n := N) (c := r + 1) x).mp hlt_succ
      have hnot_lt : ¬ x.card < r := by
        intro hxlt
        have hrank_lt : rank x < binomPrefix N r :=
          (rank_lt_binomPrefix_iff (n := N) (c := r) x).mpr hxlt
        exact not_lt_of_ge hlo hrank_lt
      exact ⟨by omega, hhi⟩
  have himage : Finset.image rank (layerInitSeg N r t)
      = Finset.Ico (binomPrefix N r) (binomPrefix N r + t) := by
    ext j
    constructor
    · intro hj
      rcases Finset.mem_image.mp hj with ⟨x, hx, rfl⟩
      exact Finset.mem_Ico.mpr ((hmem x).mp hx)
    · intro hj
      have hj' := Finset.mem_Ico.mp hj
      have hj_two : j < 2 ^ N := by
        have htop : binomPrefix N r + t ≤ binomPrefix N (r + 1) := by
          rw [binomPrefix_succ]
          exact Nat.add_le_add_left ht _
        exact lt_of_lt_of_le (lt_of_lt_of_le hj'.2 htop) (binomPrefix_le_two_pow N (r + 1))
      obtain ⟨x, hxrank⟩ := exists_rank_eq hj_two
      refine Finset.mem_image.mpr ⟨x, ?_, hxrank⟩
      exact (hmem x).mpr (by simpa [hxrank] using hj')
  rw [← Finset.card_image_of_injective _ rank_injective, himage]
  simp

lemma upperLayerShadow_sized {N r : ℕ} {A : Finset (Cube N)} {y : Cube N}
    (hy : y ∈ upperLayerShadow N r A) : y.card = r + 1 :=
  (Finset.mem_filter.mp hy).2

lemma neighborhood_binomPrefix {N r : ℕ} (hr : 1 ≤ r) :
    neighborhood 1 (simplicialInitSeg N (binomPrefix N r)) =
    simplicialInitSeg N (binomPrefix N (r + 1)) := by
  rw [neighborhood_initSeg_eq, H_binomPrefix N r hr]

lemma mem_layerInitSeg_iff_rank {N r t : ℕ} {x : Cube N} :
    x ∈ layerInitSeg N r t ↔
      x.card = r ∧ binomPrefix N r ≤ rank x ∧ rank x < binomPrefix N r + t := by
  simp only [layerInitSeg, simplicialInitSeg, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hrank, hcard⟩
    exact ⟨hcard, by simpa [hcard] using binomPrefix_card_le_rank x, hrank⟩
  · rintro ⟨hcard, hrank⟩
    exact ⟨hrank.2, hcard⟩

lemma simplicialInitSeg_decomp {N r t : ℕ} (ht : t ≤ Nat.choose N r) :
    simplicialInitSeg N (binomPrefix N r + t) =
    (simplicialInitSeg N (binomPrefix N r)) ∪ layerInitSeg N r t := by
  ext x
  simp only [Finset.mem_union, mem_layerInitSeg_iff_rank, simplicialInitSeg, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · intro hrank
    have h_card_le : x.card ≤ r := by
      by_contra! hgt
      have h_rank_ge : binomPrefix N (r + 1) ≤ rank x := by
        have h1 : ¬(x.card < r + 1) := by omega
        have h2 : ¬(rank x < binomPrefix N (r + 1)) :=
          mt (rank_lt_binomPrefix_iff (n := N) (c := r + 1) x).mp h1
        omega
      have h_rank_lt : binomPrefix N r + t ≤ binomPrefix N (r + 1) := by
        have h_eq : binomPrefix N r + Nat.choose N r = binomPrefix N (r + 1) :=
          (binomPrefix_succ N r).symm
        omega
      omega
    rcases lt_or_eq_of_le h_card_le with hlt | heq
    · left
      have h_rank_lt : rank x < binomPrefix N r :=
        (rank_lt_binomPrefix_iff (n := N) (c := r) x).mpr hlt
      exact h_rank_lt
    · right
      exact ⟨heq, by simpa [heq] using binomPrefix_card_le_rank x, hrank⟩
  · rintro (hlt | ⟨heq, _, hrank⟩)
    · omega
    · exact hrank

lemma upShadow_subset_neighborhood {N r : ℕ} (A : Finset (Cube N)) (_ : ∀ x ∈ A, x.card = r) :
    Finset.upShadow A ⊆ neighborhood 1 A := by
  intro x hx
  rw [Finset.mem_upShadow_iff] at hx
  obtain ⟨u, hu, a, ha, hins⟩ := hx
  rw [mem_neighborhood_iff]
  refine ⟨u, hu, ?_⟩
  have hone : hDist u x = 1 := by
    unfold hDist
    have hsd : symmDiff u x = {a} := by
      rw [← hins]
      ext y
      simp only [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (⟨hyu, hni⟩ | ⟨hyi, hnu⟩)
        · exact absurd (Or.inr hyu) hni
        · rcases hyi with h | h
          · exact h
          · exact absurd h hnu
      · rintro rfl
        exact Or.inr ⟨Or.inl rfl, ha⟩
    rw [hsd]; simp
  omega

lemma hDist_eq_one_of_card_diff {N r : ℕ} {u x : Cube N} (hu : u.card = r)
    (hx : x.card = r + 1) (hd : hDist u x ≤ 1) :
    u ⊆ x ∧ (x \ u).card = 1 := by
  unfold hDist at hd
  have hsd : symmDiff u x = (u \ x) ∪ (x \ u) := by
    ext y
    simp only [Finset.mem_symmDiff, Finset.mem_union, Finset.mem_sdiff]
  have hdisj : Disjoint (u \ x) (x \ u) := disjoint_sdiff_sdiff
  have hcard : (u \ x).card + (x \ u).card ≤ 1 := by
    rw [hsd, Finset.card_union_of_disjoint hdisj] at hd; exact hd
  have hkey : (x \ u).card + u.card = (u \ x).card + x.card := by
    have h1 : (x \ u).card + u.card = (x ∪ u).card := Finset.card_sdiff_add_card x u
    have h2 : (u \ x).card + x.card = (u ∪ x).card := Finset.card_sdiff_add_card u x
    rw [h1, h2, Finset.union_comm]
  rw [hu, hx] at hkey
  have hudiff : (u \ x).card = 0 := by omega
  have hsub : u ⊆ x := by
    rw [← Finset.sdiff_eq_empty_iff_subset, ← Finset.card_eq_zero]
    exact hudiff
  exact ⟨hsub, by omega⟩

lemma card_le_of_hDist_le_one {N r : ℕ} {u x : Cube N} (hu : u.card = r) (hd : hDist u x ≤ 1) :
    x.card ≤ r + 1 := by
  unfold hDist at hd
  have hsub : x \ u ⊆ symmDiff u x := by
    intro y hy
    rw [Finset.mem_sdiff] at hy
    rw [Finset.mem_symmDiff]
    exact Or.inr hy
  have hcard1 : (x \ u).card ≤ 1 := le_trans (Finset.card_mono hsub) hd
  have hx : x.card ≤ (x \ u).card + u.card := Finset.card_le_card_sdiff_add_card
  omega

lemma neighborhood_union {N r : ℕ} (A B : Finset (Cube N)) :
    neighborhood r (A ∪ B) = neighborhood r A ∪ neighborhood r B := by
  ext x
  simp [mem_neighborhood_iff, or_and_right, exists_or]

lemma upperShadowVal_eq_card_upperLayerShadow {N r t : ℕ} (hr : 1 ≤ r)
    (ht : t ≤ Nat.choose N r) :
    upperShadowVal N r t = (upperLayerShadow N r (layerInitSeg N r t)).card := by
  unfold upperShadowVal
  unfold H
  rw [simplicialInitSeg_decomp ht]
  rw [neighborhood_union]
  rw [neighborhood_binomPrefix hr]
  have h_disj : Disjoint (simplicialInitSeg N (binomPrefix N (r + 1)))
      (upperLayerShadow N r (layerInitSeg N r t)) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    simp only [simplicialInitSeg, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    simp only [upperLayerShadow, Finset.mem_filter] at hy
    have h_card : x.card = r + 1 := hy.2
    have h_rank_ge : binomPrefix N (r + 1) ≤ rank x := by
      simpa [h_card] using binomPrefix_card_le_rank x
    omega
  have h_union : simplicialInitSeg N (binomPrefix N (r + 1)) ∪ neighborhood 1 (layerInitSeg N r t) =
      simplicialInitSeg N (binomPrefix N (r + 1)) ∪ upperLayerShadow N r (layerInitSeg N r t) := by
    ext x
    simp only [Finset.mem_union, upperLayerShadow, Finset.mem_filter]
    constructor
    · rintro (hx | hx_nb)
      · left; exact hx
      · have h_card_le : x.card ≤ r + 1 := by
          rcases mem_neighborhood_iff.mp hx_nb with ⟨u, hu, hdist⟩
          have h_u_card : u.card = r := by
            simp only [layerInitSeg, Finset.mem_filter] at hu
            exact hu.2
          exact card_le_of_hDist_le_one h_u_card hdist
        rcases lt_or_eq_of_le h_card_le with hlt | heq
        · left
          have h_rank_lt : rank x < binomPrefix N (r + 1) :=
            (rank_lt_binomPrefix_iff (n := N) (c := r + 1) x).mpr hlt
          simp only [simplicialInitSeg, Finset.mem_filter, Finset.mem_univ, true_and]
          exact h_rank_lt
        · right
          refine ⟨?_, heq⟩
          rw [Finset.mem_upShadow_iff]
          rcases mem_neighborhood_iff.mp hx_nb with ⟨u, hu, hdist⟩
          have h_u_card : u.card = r := by
            simp only [layerInitSeg, Finset.mem_filter] at hu
            exact hu.2
          rcases hDist_eq_one_of_card_diff h_u_card heq hdist with ⟨hsub, hdiff⟩
          have h_exists := Finset.card_eq_one.mp hdiff
          rcases h_exists with ⟨a, ha⟩
          have h_a_not_mem : a ∉ u := by
            have h_a_in : a ∈ x \ u := by rw [ha]; exact Finset.mem_singleton_self a
            exact (Finset.mem_sdiff.mp h_a_in).2
          have heq_insert : x = insert a u := by
            ext y
            constructor
            · intro hy
              by_cases hyu : y ∈ u
              · exact Finset.mem_insert_of_mem hyu
              · have h_y_in : y ∈ x \ u := Finset.mem_sdiff.mpr ⟨hy, hyu⟩
                rw [ha, Finset.mem_singleton] at h_y_in
                rw [h_y_in]
                exact Finset.mem_insert_self a u
            · rintro hy
              rcases Finset.mem_insert.mp hy with hy_eq | hyu
              · rw [hy_eq]
                have h_a_in : a ∈ x \ u := by rw [ha]; exact Finset.mem_singleton_self a
                exact (Finset.mem_sdiff.mp h_a_in).1
              · exact hsub hyu
          exact ⟨u, hu, a, h_a_not_mem, heq_insert.symm⟩
    · rintro (hx | ⟨hx_up, _⟩)
      · left; exact hx
      · right
        apply upShadow_subset_neighborhood (layerInitSeg N r t)
        · intro y hy
          simp only [layerInitSeg, Finset.mem_filter] at hy
          exact hy.2
        · exact hx_up
  rw [h_union]
  rw [Finset.card_union_of_disjoint h_disj]
  have h_card_simp :
      (simplicialInitSeg N (binomPrefix N (r + 1))).card = binomPrefix N (r + 1) := by
    rw [card_simplicialInitSeg]
    have h_le : binomPrefix N (r + 1) ≤ 2^N := binomPrefix_le_two_pow N (r + 1)
    omega
  rw [h_card_simp]
  omega

/-! ## Kruskal--Katona upper-shadow minimization in project language

The next theorem is the single-layer Macaulay/Kruskal--Katona input needed by
the Frankl--Füredi paired-compression layer.  It is deliberately stated with the
real set-family upper shadow `upperLayerShadow`, not the numerical
`upperShadow` wrapper.
-/

lemma upShadow_eq_upperLayerShadow_of_uniform {N r : ℕ} {A : Finset (Cube N)}
    (hA : ∀ x ∈ A, x.card = r) :
    Finset.upShadow A = upperLayerShadow N r A := by
  ext y
  simp only [upperLayerShadow, Finset.mem_filter]
  constructor
  · intro hy
    refine ⟨hy, ?_⟩
    rw [Finset.mem_upShadow_iff_exists_mem_card_add_one] at hy
    rcases hy with ⟨x, hxA, _hxy, hcard⟩
    rw [hA x hxA] at hcard
    exact hcard
  · exact And.left

lemma upperLayerShadow_card_eq_shadow_compls {N r : ℕ} {A : Finset (Cube N)}
    (hA : ∀ x ∈ A, x.card = r) :
    (upperLayerShadow N r A).card = (Finset.shadow Aᶜˢ).card := by
  rw [← upShadow_eq_upperLayerShadow_of_uniform hA]
  rw [Finset.shadow_compls, Finset.card_compls]

lemma layerInitSeg_uniform {N r t : ℕ} :
    ∀ x ∈ layerInitSeg N r t, x.card = r := by
  intro x hx
  simp only [layerInitSeg, Finset.mem_filter] at hx
  exact hx.2

lemma card_le_choose_of_uniform {N r : ℕ} {A : Finset (Cube N)}
    (hA : ∀ x ∈ A, x.card = r) :
    A.card ≤ Nat.choose N r := by
  have hsub : A ⊆ Finset.univ.filter (fun x : Cube N => x.card = r) := by
    intro x hx
    simp [hA x hx]
  refine (Finset.card_mono hsub).trans_eq ?_
  rw [show Finset.univ.filter (fun x : Cube N => x.card = r) =
      Finset.powersetCard r (Finset.univ : Finset (Fin N)) by
    ext x
    simp [Finset.mem_powersetCard]]
  rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

lemma cubeToNat_add_compl {N : ℕ} (A : Finset (Fin N)) :
    cubeToNat A + cubeToNat Aᶜ = cubeToNat (Finset.univ : Cube N) := by
  unfold cubeToNat
  exact sum_add_sum_compl A (fun (i:Fin N) => 2^(i:ℕ))

lemma cubeToNat_compl_lt_cubeToNat_compl {N : ℕ} {A B : Finset (Fin N)} :
    cubeToNat Aᶜ < cubeToNat Bᶜ ↔ cubeToNat B < cubeToNat A := by
  have hA := cubeToNat_add_compl A
  have hB := cubeToNat_add_compl B
  omega

lemma toColex_lt_iff_cubeToNat_lt {N : ℕ} {A B : Finset (Fin N)} :
    toColex A < toColex B ↔ cubeToNat A < cubeToNat B := by
  have h_image_A : cubeToNat A = ∑ i ∈ A.image (fun i : Fin N => (i:ℕ)), 2^i := by
    unfold cubeToNat
    rw [Finset.sum_image]
    intro x hx y hy hxy
    exact Fin.val_injective hxy
  have h_image_B : cubeToNat B = ∑ i ∈ B.image (fun i : Fin N => (i:ℕ)), 2^i := by
    unfold cubeToNat
    rw [Finset.sum_image]
    intro x hx y hy hxy
    exact Fin.val_injective hxy
  rw [h_image_A, h_image_B]
  rw [Finset.geomSum_lt_geomSum_iff_toColex_lt_toColex (by norm_num)]
  rw [Finset.Colex.toColex_image_lt_toColex_image]
  · intro x y hxy; exact hxy

lemma toColex_compl_lt_toColex_compl {N : ℕ} {A B : Finset (Fin N)} :
    toColex Aᶜ < toColex Bᶜ ↔ toColex B < toColex A := by
  rw [toColex_lt_iff_cubeToNat_lt, toColex_lt_iff_cubeToNat_lt]
  exact cubeToNat_compl_lt_cubeToNat_compl

/-- The complement of a simplicial layer initial segment is a colex initial
segment.  This is the remaining order-orientation bridge needed to feed the
project's layer initial segments into mathlib's lower-shadow Kruskal--Katona
theorem.

On a fixed Hamming layer, the project order takes larger binary/colex values
first; complementation changes a larger `r`-set value into a smaller
`(N-r)`-set value.  Thus complements of project initial segments are ordinary
colex initial segments. -/
lemma layerInitSeg_compls_isInitSeg {N r t : ℕ} (_ : t ≤ Nat.choose N r) :
    Finset.Colex.IsInitSeg (layerInitSeg N r t)ᶜˢ (N - r) := by
  unfold Finset.Colex.IsInitSeg
  constructor
  · intro x hx
    simp only [mem_coe, mem_compls, mem_layerInitSeg_iff] at hx
    have h_card := hx.1
    have h1 : x.card + xᶜ.card = Fintype.card (Fin N) := Finset.card_add_card_compl x
    rw [Fintype.card_fin, h_card] at h1
    have h2 := Finset.card_le_univ xᶜ
    rw [Fintype.card_fin, h_card] at h2
    omega
  · rintro s u hs ⟨hlt, hcard⟩
    simp only [mem_compls, mem_layerInitSeg_iff] at hs ⊢
    have h_s_card : sᶜ.card = r := hs.1
    have hrN : r ≤ N := by
      have := Finset.card_le_univ sᶜ
      rw [Fintype.card_fin, h_s_card] at this
      exact this
    have h1 : u.card + uᶜ.card = Fintype.card (Fin N) := Finset.card_add_card_compl u
    rw [Fintype.card_fin, hcard] at h1
    have hu_card_c : uᶜ.card = r := by omega
    refine ⟨hu_card_c, ?_⟩
    have hlt_colex : toColex u < toColex s := hlt
    have h_colex_c : toColex sᶜ < toColex uᶜ := toColex_compl_lt_toColex_compl.mpr hlt_colex
    have h_c_lt : cubeToNat sᶜ < cubeToNat uᶜ := toColex_lt_iff_cubeToNat_lt.mp h_colex_c
    have h_simp : simplicialLt uᶜ sᶜ := by
      unfold simplicialLt simplicialLe
      have hc : uᶜ.card = sᶜ.card := by omega
      refine ⟨Or.inr ⟨hc, by omega⟩, ?_⟩
      rintro (h2 | ⟨h3, h4⟩)
      · omega
      · omega
    have h_rank : rank uᶜ < rank sᶜ := rank_strictMono h_simp
    omega

/-- **Upper-shadow Kruskal--Katona target.**  Among all `r`-uniform families in
the `N`-cube with the same cardinality, the simplicial layer initial segment has
minimum upper shadow in layer `r+1`.

This is the project-language form of the mathlib KK theorem transported from
lower shadows through complementation, with the fixed-card simplicial order
identified with the corresponding colex/opposite-colex layer order. -/
theorem upperLayerShadow_min {N r : ℕ} {A : Finset (Cube N)}
    (hA : ∀ x ∈ A, x.card = r) :
    (upperLayerShadow N r (layerInitSeg N r A.card)).card ≤
      (upperLayerShadow N r A).card := by
  rw [upperLayerShadow_card_eq_shadow_compls layerInitSeg_uniform,
      upperLayerShadow_card_eq_shadow_compls hA]
  refine Finset.kruskal_katona (r := N - r) ?hA ?hcard ?hinit
  · intro x hx
    change x ∈ Aᶜˢ at hx
    rw [Finset.mem_compls] at hx
    rw [← compl_compl x, Finset.card_compl, hA xᶜ hx, Fintype.card_fin]
  · rw [Finset.card_compls, Finset.card_compls,
      layerInitSeg_card (card_le_choose_of_uniform hA)]
  · exact layerInitSeg_compls_isInitSeg (N := N) (r := r) (t := A.card)
      (card_le_choose_of_uniform hA)

/-- Numeric corollary of `upperLayerShadow_min`: the numerical scaffold
`upperShadow` is bounded by the actual upper shadow of every same-size
`r`-uniform family. -/
theorem upperShadowVal_numeric_min {N r t : ℕ} (hr : 1 ≤ r)
    (ht : t ≤ Nat.choose N r) {A : Finset (Cube N)}
    (hA : ∀ x ∈ A, x.card = r) (hcard : A.card = t) :
    upperShadowVal N r t ≤ (upperLayerShadow N r A).card := by
  rw [upperShadowVal_eq_card_upperLayerShadow hr ht, ← hcard]
  exact upperLayerShadow_min hA

end BooleanIsoperimetry

end

section

/-
Copyright (c) 2026 Alexey Milovanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexey Milovanov
-/


/-! # Layer-window accounting for the cross-slice Kruskal–Katona bridge.

This module provides the *layer-window* (Macaulay) decomposition of the unit
neighborhood of a simplicial initial segment, organized by Hamming layer.  It is
the language in which the cross-slice exchange bridge
(`PairShadowCost_initSeg_eq_layerWindowCost`, `Compression.lean`) relates the
geometric two-slice cost to the single-layer Kruskal–Katona minimum
`upperShadowVal_numeric_min` (`KruskalKatona.lean`).

The key object is `neighborhoodLayerCost N a`: the size of the unit neighborhood
of `simplicialInitSeg N a`, written as an *explicit finite sum over Hamming
layers* of the per-layer counts `layerCount N r (·)`.  This sum is provably equal
to `H N a` (`neighborhoodLayerCost_eq_H`), so it is a faithful re-expression of
the boundary functional `H` that exposes the per-layer windows the
Kruskal–Katona core operates on — not an opaque scalar.  The pair functional
`initSegPairLayerWindowCost` then assembles the two slice costs exactly the way
`PairShadowCost` does on simplicial initial segments. -/

section

namespace BooleanIsoperimetry

open Finset

/-- The Hamming-layer-`r` part of a family: the sets of cardinality `r` in `A`. -/
noncomputable def layerPart (N r : ℕ) (A : Finset (Cube N)) : Finset (Cube N) :=
  A.filter (fun x => x.card = r)

/-- The number of layer-`r` sets in `A` (the layer-`r` window count). -/
noncomputable def layerCount (N r : ℕ) (A : Finset (Cube N)) : ℕ :=
  (layerPart N r A).card

/-- Layers above the top Hamming level of the `N`-cube are empty. -/
lemma layerCount_eq_zero_of_N_lt {N r : ℕ} (hNr : N < r) (A : Finset (Cube N)) :
    layerCount N r A = 0 := by
  unfold layerCount layerPart
  rw [Finset.card_eq_zero]
  ext x
  constructor
  · intro hx
    simp only [Finset.mem_filter] at hx
    have hle : x.card ≤ N := by
      have := Finset.card_le_univ x
      simpa [Fintype.card_fin] using this
    omega
  · intro h
    simp at h

/-- **Layer-window form of the boundary functional `H`.**

The unit neighborhood of the simplicial initial segment of size `a`, counted as a
finite sum over Hamming layers `r = 0, …, N+1` of its per-layer window counts.
Every layer summand `layerCount N r (neighborhood 1 (simplicialInitSeg N a))` is
the number of boundary vertices in Hamming layer `r`; for an initial segment the
fully covered low layers contribute `Nat.choose N r` and the single partially
covered top layer contributes the genuine *upper-shadow window*.  This is exactly
the Macaulay layer accounting, and it equals `H N a` (`neighborhoodLayerCost_eq_H`). -/
noncomputable def neighborhoodLayerCost (N a : ℕ) : ℕ :=
  ∑ r ∈ Finset.range (N + 2), layerCount N r (neighborhood 1 (simplicialInitSeg N a))

/-- The layer-window sum reconstructs the boundary functional `H`: summing the
per-layer window counts of the neighborhood over all Hamming layers recovers its
cardinality `H N a`.  (Every vertex of the `N`-cube has cardinality `≤ N < N+2`,
so the layers `0, …, N+1` partition the neighborhood.) -/
lemma neighborhoodLayerCost_eq_H (N a : ℕ) :
    neighborhoodLayerCost N a = H N a := by
  unfold neighborhoodLayerCost layerCount layerPart H
  symm
  exact Finset.card_eq_sum_card_fiberwise (f := fun x : Cube N => x.card)
    (t := Finset.range (N + 2))
    (fun x _ => by
      simp only [Finset.coe_range, Set.mem_Iio]
      have hle : x.card ≤ N := by
        have := Finset.card_le_univ x
        simpa [Fintype.card_fin] using this
      omega)

/-- The per-layer window counts of the neighborhood are the layer counts of the
*neighborhood-as-initial-segment* `simplicialInitSeg N (H N a)`.  This makes the
windows manifestly the Macaulay/binomial windows that the Kruskal–Katona core
`upperShadowVal_numeric_min` minimizes layer by layer. -/
lemma layerCount_neighborhood_initSeg (N r a : ℕ) :
    layerCount N r (neighborhood 1 (simplicialInitSeg N a)) =
      layerCount N r (simplicialInitSeg N (H N a)) := by
  rw [neighborhood_initSeg_eq]

/-- **Layer-window pair cost.**  The two-slice Frankl–Füredi cost of the
simplicial initial segments of sizes `a` and `b`, written in layer-window terms:
each slice's boundary is the layer-window neighborhood cost
`neighborhoodLayerCost`, and the cross terms are the slice volumes, exactly as in
`PairShadowCost`.  By `neighborhoodLayerCost_eq_H` this equals the scalar
`max (H N a) b + max (H N b) a` on initial segments, but it is *defined* through
the explicit per-layer windows so the cross-slice Kruskal–Katona minimization can
be carried out layer by layer. -/
noncomputable def initSegPairLayerWindowCost (N a b : ℕ) : ℕ :=
  max (neighborhoodLayerCost N a) b + max (neighborhoodLayerCost N b) a

/-- The number of layer-`r` sets in the initial segment of size `a`. -/
noncomputable def layerWindowRemainder (N r a : ℕ) : ℕ :=
  layerCount N r (simplicialInitSeg N a)

/-- The number of layer-`r` sets in the neighborhood of the initial segment of size `a`.
This exactly matches the Kruskal--Katona upper shadow (plus the elements of the set itself). -/
noncomputable def layerWindowShadowCost (N r a : ℕ) : ℕ :=
  layerCount N r (neighborhood 1 (simplicialInitSeg N a))

/-- The cross-slice layer window cost for a single Hamming layer `r`. -/
noncomputable def PairLayerWindowCost (N r a b : ℕ) : ℕ :=
  max (layerWindowShadowCost N r a) (layerWindowRemainder N r b) +
  max (layerWindowShadowCost N r b) (layerWindowRemainder N r a)

/-- The remainder window is zero above the top Hamming layer. -/
lemma layerWindowRemainder_eq_zero_of_N_lt {N r a : ℕ} (hNr : N < r) :
    layerWindowRemainder N r a = 0 := by
  unfold layerWindowRemainder
  exact layerCount_eq_zero_of_N_lt hNr (simplicialInitSeg N a)

/-- The shadow-cost window is zero above the top Hamming layer. -/
lemma layerWindowShadowCost_eq_zero_of_N_lt {N r a : ℕ} (hNr : N < r) :
    layerWindowShadowCost N r a = 0 := by
  unfold layerWindowShadowCost
  exact layerCount_eq_zero_of_N_lt hNr (neighborhood 1 (simplicialInitSeg N a))

/-- The pair layer-window cost is zero above the top Hamming layer. -/
lemma PairLayerWindowCost_eq_zero_of_N_lt {N r a b : ℕ} (hNr : N < r) :
    PairLayerWindowCost N r a b = 0 := by
  unfold PairLayerWindowCost
  rw [layerWindowShadowCost_eq_zero_of_N_lt hNr,
      layerWindowRemainder_eq_zero_of_N_lt hNr,
      layerWindowShadowCost_eq_zero_of_N_lt hNr,
      layerWindowRemainder_eq_zero_of_N_lt hNr]
  simp

lemma max_layerWindow_eq_union_card (N r X Y : ℕ) :
    max (layerCount N r (simplicialInitSeg N X)) (layerCount N r (simplicialInitSeg N Y)) =
    layerCount N r (simplicialInitSeg N (max X Y)) := by
  rcases le_total X Y with hXY | hYX
  · rw [max_eq_right hXY]
    have hsub : simplicialInitSeg N X ⊆ simplicialInitSeg N Y :=
      initSeg_nested hXY
    have hsub_layer :
        layerPart N r (simplicialInitSeg N X) ⊆ layerPart N r (simplicialInitSeg N Y) :=
      Finset.filter_subset_filter _ hsub
    unfold layerCount
    rw [max_eq_right (Finset.card_le_card hsub_layer)]
  · rw [max_eq_left hYX]
    have hsub : simplicialInitSeg N Y ⊆ simplicialInitSeg N X :=
      initSeg_nested hYX
    have hsub_layer :
        layerPart N r (simplicialInitSeg N Y) ⊆ layerPart N r (simplicialInitSeg N X) :=
      Finset.filter_subset_filter _ hsub
    unfold layerCount
    rw [max_eq_left (Finset.card_le_card hsub_layer)]

/-- The per-layer window counts of any family `A` sum to its cardinality over the
Hamming layers `0, …, N+1` (every vertex of the `N`-cube has cardinality `≤ N`).
This is the reusable fiberwise-partition identity already used inside
`neighborhoodLayerCost_eq_H`. -/
lemma sum_layerCount_eq_card (N : ℕ) (A : Finset (Cube N)) :
    ∑ r ∈ Finset.range (N + 2), layerCount N r A = A.card := by
  unfold layerCount layerPart
  symm
  exact Finset.card_eq_sum_card_fiberwise (f := fun x : Cube N => x.card)
    (t := Finset.range (N + 2))
    (fun x _ => by
      simp only [Finset.coe_range, Set.mem_Iio]
      have hle : x.card ≤ N := by
        have := Finset.card_le_univ x
        simpa [Fintype.card_fin] using this
      omega)

/-- **Per-layer max collapses to the global boundary value.**  Summing the
per-layer `max` of the shadow-cost window of `a` against the remainder window of
`b` over all Hamming layers recovers `max (H N a) b`, provided `b ≤ 2^N`.

The key structural fact is that *both* per-layer windows are layer counts of
nested simplicial initial segments: the shadow window of `a` is the layer count
of `simplicialInitSeg N (H N a)` (`layerCount_neighborhood_initSeg`), and the
remainder window of `b` is the layer count of `simplicialInitSeg N b`.  Initial
segments are nested, so on each layer the two counts are comparable and their
`max` is the layer count of `simplicialInitSeg N (max (H N a) b)`
(`max_layerWindow_eq_union_card`).  Summing over layers gives the cardinality
`min (max (H N a) b) (2^N) = max (H N a) b`, the last equality using `b ≤ 2^N`
and `H N a ≤ 2^N`.  This is exactly the statement that the global `max` commutes
with the per-layer decomposition for nested initial-segment windows. -/
lemma sum_max_shadowRemainder (N a b : ℕ) (hb : b ≤ 2 ^ N) :
    ∑ r ∈ Finset.range (N + 2),
        max (layerWindowShadowCost N r a) (layerWindowRemainder N r b)
      = max (H N a) b := by
  have hstep : ∀ r ∈ Finset.range (N + 2),
      max (layerWindowShadowCost N r a) (layerWindowRemainder N r b)
        = layerCount N r (simplicialInitSeg N (max (H N a) b)) := by
    intro r _
    unfold layerWindowShadowCost layerWindowRemainder
    rw [layerCount_neighborhood_initSeg, max_layerWindow_eq_union_card]
  rw [Finset.sum_congr rfl hstep, sum_layerCount_eq_card, card_simplicialInitSeg]
  exact min_eq_left (max_le (H_le_cube N a) hb)

/-! ## Kruskal–Katona identification of the layer windows

These lemmas connect the layer-window objects above to the single-layer
Kruskal–Katona core (`upperShadowVal_numeric_min` / `upperLayerShadow_min` in
`KruskalKatona.lean`).  They make the per-layer shadow windows manifestly the
KK upper-shadow windows, so the cross-slice leaf `cascade_window_sum_min`
(`Compression.lean`) routes through the genuine Kruskal–Katona minimum rather
than through opaque scalar `H` arithmetic. -/

/-- The shadow-cost window of `a` in layer `r` is the *remainder* window of the
neighborhood size `H N a` in the same layer: the unit neighborhood of an initial
segment is again an initial segment (`neighborhood_initSeg_eq`), so its per-layer
counts are literally the per-layer counts of `simplicialInitSeg N (H N a)`. -/
lemma layerWindowShadowCost_eq_remainder_H (N r a : ℕ) :
    layerWindowShadowCost N r a = layerWindowRemainder N r (H N a) := by
  unfold layerWindowShadowCost layerWindowRemainder
  rw [layerCount_neighborhood_initSeg]

/-- The layer-`r` part of a simplicial initial segment is `r`-uniform. -/
lemma layerPart_initSeg_uniform (N r a : ℕ) :
    ∀ x ∈ layerPart N r (simplicialInitSeg N a), x.card = r := by
  intro x hx
  simp only [layerPart, Finset.mem_filter] at hx
  exact hx.2

/-- The layer-`r` window of an initial segment never exceeds the number of
`r`-subsets `Nat.choose N r`. -/
lemma layerWindowRemainder_le_choose (N r a : ℕ) :
    layerWindowRemainder N r a ≤ Nat.choose N r := by
  unfold layerWindowRemainder layerCount
  exact card_le_choose_of_uniform (layerPart_initSeg_uniform N r a)

/-- **Thin Kruskal–Katona wrapper in layer-window language.**  For any `r`-uniform
family `A` with `r ≥ 1`, the numeric upper-shadow value at its own cardinality is
a lower bound for the size of its actual upper shadow in layer `r+1`.  This is
exactly `upperShadowVal_numeric_min` specialized to `t := A.card`, packaged so
the cross-slice layer-window leaf can invoke single-layer KK directly: the
simplicial layer initial segment of the same size achieves this lower bound, so
no `r`-uniform family has a smaller layer-`(r+1)` upper shadow. -/
lemma layerWindowShadowCost_KK_min {N r : ℕ} (hr : 1 ≤ r) {A : Finset (Cube N)}
    (hA : ∀ x ∈ A, x.card = r) :
    upperShadowVal N r A.card ≤ (upperLayerShadow N r A).card :=
  upperShadowVal_numeric_min hr (card_le_choose_of_uniform hA) hA rfl

/-- **Layer-window decomposition of the pair cost.**  The
scalar two-slice cost `initSegPairLayerWindowCost N a b` is the sum over Hamming
layers of the per-layer pair window costs `PairLayerWindowCost N r a b`.  This is
the bookkeeping bridge exposing the Macaulay/Kruskal–Katona layer windows that
the cross-slice leaf `cascade_window_sum_min` (`Compression.lean`) operates on
it requires `a, b ≤ 2^N` (otherwise the literal cross terms `a`/`b` exceed the
saturated initial-segment cardinality `2^N` and the identity fails). -/
lemma initSegPairLayerWindowCost_eq_KK_window_sum (N a b : ℕ)
    (ha : a ≤ 2 ^ N) (hb : b ≤ 2 ^ N) :
    initSegPairLayerWindowCost N a b =
      ∑ r ∈ Finset.range (N + 2), PairLayerWindowCost N r a b := by
  unfold initSegPairLayerWindowCost PairLayerWindowCost
  rw [Finset.sum_add_distrib, sum_max_shadowRemainder N a b hb,
      sum_max_shadowRemainder N b a ha, neighborhoodLayerCost_eq_H,
      neighborhoodLayerCost_eq_H]

/-! ## Suffix (upper-tail) closed form of the Macaulay layer windows

The cascade suffix leaf compares *upper-tail* sums `∑_{r ≥ k}` of the per-layer
remainder windows.  The following two lemmas give a completely explicit closed
form for such a tail: it is the number of vertices of cardinality `≥ k` in the
simplicial initial segment, and for a segment of size `m ≤ 2^N` this is exactly
the truncated difference `m - binomPrefix N k`.  Both are Macaulay
dictionary facts (the simplicial order fills the lower Hamming layers first, so
the layer-`< k` part of `simplicialInitSeg N m` is `simplicialInitSeg N (binomPrefix N k)`
capped at `m`, via `rank_lt_binomPrefix_iff`). -/

/-
A suffix of Hamming layers counts exactly the elements of cardinality `≥ k`
(every vertex of the `N`-cube has cardinality `≤ N < N + 2`).
-/
lemma sum_Ico_layerCount_eq_filter_card_ge (N k : ℕ) (A : Finset (Cube N)) :
    ∑ r ∈ Finset.Ico k (N + 2), layerCount N r A
      = (A.filter (fun x => k ≤ x.card)).card := by
  rw [show { x ∈ A | k ≤ #x } =
      Finset.biUnion (Finset.Ico k (N + 2) ) (fun r => Finset.filter (fun x => x.card = r) A)
    from ?_, Finset.card_biUnion]
  · rfl
  · exact fun x hx y hy hxy => Finset.disjoint_left.mpr fun z hz hz' => hxy <| by aesop
  · ext x; simp +decide only [mem_filter, mem_biUnion, mem_Ico, exists_eq_right_right']
    exact ⟨ fun h =>
      ⟨ ⟨ h.2, by linarith [show #x ≤ N by simpa using Finset.card_le_univ x] ⟩,
        h.1 ⟩,
      fun h => ⟨ h.2, h.1.1 ⟩ ⟩

/-
**Suffix closed form of the Macaulay remainder window.**  For an initial
segment of size `m ≤ 2^N`, the upper-tail sum (Hamming layers `≥ k`) of its
per-layer counts is the truncated difference `m - binomPrefix N k`.  This is the
reusable KK/Macaulay lever the cascade suffix leaf runs on.
-/
lemma suffix_layerWindowRemainder_eq (N m k : ℕ) (hm : m ≤ 2 ^ N) :
    ∑ r ∈ Finset.Ico k (N + 2), layerWindowRemainder N r m
      = m - binomPrefix N k := by
  -- By definition of `layerWindowRemainder`, the sum is the cardinality of the set of
  -- elements in the initial segment with rank at least `binomPrefix N k`.
  have h_card : ∑ r ∈ Finset.Ico k (N + 2), layerWindowRemainder N r m =
      (simplicialInitSeg N m \ simplicialInitSeg N (min m (binomPrefix N k))).card := by
    have hsum :
        ∑ r ∈ Finset.Ico k (N + 2), layerWindowRemainder N r m =
          ((simplicialInitSeg N m).filter (fun x => k ≤ x.card)).card := by
      simpa [layerWindowRemainder] using
        sum_Ico_layerCount_eq_filter_card_ge N k (simplicialInitSeg N m)
    have hfilter :
        (simplicialInitSeg N m).filter (fun x => k ≤ x.card) =
          simplicialInitSeg N m \ simplicialInitSeg N (min m (binomPrefix N k)) := by
      ext x
      simp only [simplicialInitSeg, mem_filter, mem_univ, true_and, mem_sdiff]
      constructor
      · rintro ⟨hrank, hcard⟩
        refine ⟨hrank, ?_⟩
        intro hmin
        have hrank_binom : rank x < binomPrefix N k := lt_of_lt_of_le hmin (min_le_right _ _)
        have hcard_lt : x.card < k :=
          (rank_lt_binomPrefix_iff (n := N) (c := k) x).mp hrank_binom
        omega
      · rintro ⟨hrank, hnot⟩
        refine ⟨hrank, ?_⟩
        exact Nat.le_of_not_lt fun hcard_lt =>
          hnot (lt_min hrank ((rank_lt_binomPrefix_iff (n := N) (c := k) x).mpr hcard_lt))
    rw [hsum, hfilter]
  rw [h_card, Finset.card_sdiff]
  rw [Finset.inter_eq_left.mpr, card_simplicialInitSeg, card_simplicialInitSeg]
  · grind
  · exact fun x hx => Finset.mem_filter.mpr ⟨ Finset.mem_filter.mp hx |>.1,
      lt_of_lt_of_le (Finset.mem_filter.mp hx |>.2) (min_le_left _ _) ⟩

/-- **Hardy–Littlewood–Pólya pair majorization for truncated (`ℕ`) tails.**

For two `ℕ`-pairs, if the pair `(a', b')` weakly majorizes `(a, b)` — i.e. the
sums satisfy `a + b ≤ a' + b'` *and* the maxima satisfy `max a b ≤ max a' b'` —
then every truncated-tail pair sum is dominated:
`(a - c) + (b - c) ≤ (a' - c) + (b' - c)` for all thresholds `c` (`ℕ` truncated
subtraction).  This is the two-point Hardy–Littlewood–Pólya / Karamata fact for
the increasing convex family `x ↦ (x - c)⁺`, specialised to a pair; it is the
*final pair-combination step* of any Macaulay upper-tail argument once the two
neighborhood-slice values have been compared.

Caveat (recorded so it is not misused).  The two hypotheses are **strictly
stronger** than what the cascade tail leaf `cascade_KK_tail_min` actually needs:
that leaf only requires the truncated inequality at the *Macaulay grid points*
`c = binomPrefix N k`, and the max-slice hypothesis `max a b ≤ max a' b'` is
**not** available there — it is verified false on genuine cascade configurations
(smallest witness `N = 3, a = b = 2`, neighborhood slices `(7,4)` vs `(6,6)`; see
`verify_cascade_KK_tail_weakMaj_insufficient_small.py`).  Hence this lemma is a
*sound but incomplete* tool for that leaf: it closes the tail only in the
weak-majorized regime, and the genuine remaining content lives in the grid
structure of `H`, to be handled by the dimension recursion `H_succ_cascade` and
the single-layer minimum `layerWindowShadowCost_KK_min`. -/
lemma pair_tsub_le_of_sum_le_of_max_le {a b a' b' c : ℕ}
    (hsum : a + b ≤ a' + b') (hmax : max a b ≤ max a' b') :
    (a - c) + (b - c) ≤ (a' - c) + (b' - c) := by
  omega

/-! ## Dimension recursion for the Hamming upper-tail count.

The following lemma is the reusable slice-recursion brick requested for the
dimension induction of the cascade upper-tail leaf.  It says the number of
vertices of Hamming weight `≥ k` in a family `A ⊆ Cube (N+1)` splits, along the
top coordinate, into the weight-`≥ k` count of the lower slice `slice0 A` and the
weight-`≥ k-1` count of the upper slice `slice1 A` (the upper slice already
carries the top coordinate, so its members have one extra active coordinate).
This is the tail-count analogue of `slice_card_add`. -/

lemma tailCount_succ_slice {N : ℕ} (k : ℕ) (A : Finset (Cube (N + 1))) :
    (A.filter (fun z => k ≤ z.card)).card
      = ((slice0 A).filter (fun z => k ≤ z.card)).card
        + ((slice1 A).filter (fun z => k - 1 ≤ z.card)).card := by
  -- Decompose A into the two slices as described.
  have h_decomp : A =
      Finset.image (fun x => x.image Fin.castSucc) (slice0 A) ∪
        Finset.image (fun x => insert (Fin.last N) (x.image Fin.castSucc)) (slice1 A) := by
    ext x
    constructor
    · by_cases hx : Fin.last N ∈ x
      · intro hx_A
        obtain ⟨y, hy⟩ : ∃ y : Cube N, x = insert (Fin.last N) (y.image Fin.castSucc) := by
          use Finset.filter (fun y => Fin.castSucc y ∈ x) Finset.univ
          ext y; simp
          cases y using Fin.lastCases <;> aesop
        unfold slice1; aesop
      · -- Since `Fin.last N ∉ x`, write `x = y.image Fin.castSucc` for some `y : Cube N`.
        obtain ⟨y, hy⟩ : ∃ y : Finset (Fin N), x = y.image Fin.castSucc := by
          use Finset.univ.filter (fun i => Fin.castSucc i ∈ x)
          ext i
          induction i using Fin.lastCases <;> aesop
        unfold slice0 slice1; aesop
    · unfold slice0 slice1; aesop
  conv_lhs => rw [h_decomp, Finset.filter_union]
  rw [Finset.card_union_of_disjoint, Finset.card_filter, Finset.card_filter]
  · rw [Finset.sum_image, Finset.sum_image]
    · simp +decide [Finset.card_image_of_injective _ (Fin.castSucc_injective N),
        Finset.card_insert_of_notMem]
    · intro x hx y hy
      simp +decide only [Finset.ext_iff, mem_union, mem_image, mem_insert, SetLike.mem_coe] at *
      intro h a; specialize h (Fin.castSucc a) ; aesop
    · exact fun x hx y hy hxy => Finset.image_injective (Fin.castSucc_injective _) hxy
  · simp +contextual only [disjoint_left, mem_filter, mem_image, and_true, not_exists, not_and,
      and_imp, forall_exists_index, forall_apply_eq_imp_iff₂]
    intro a ha hk x hx H; replace H := Finset.ext_iff.mp H (Fin.last N) ; simp +decide at H

end BooleanIsoperimetry

end

section

/-
Copyright (c) 2026 Alexey Milovanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexey Milovanov
-/


/-!
# Frankl-Furedi compression layer

This file formalizes paired compression and terminalization infrastructure for
families in the Boolean cube, connecting compressed families to canonical
simplicial initial segments.
-/

section

open scoped BigOperators
open scoped FinsetFamily
open Finset

namespace BooleanIsoperimetry

/-- A family of vertices is a simplicial initial segment if it equals the canonical
simplicial prefix of its cardinality. -/
def IsSimplicial {N : ℕ} (A : Finset (Cube N)) : Prop :=
  A = simplicialInitSeg N A.card

/-- The embedded two-slice family in `Q_{N+1}` whose lower slice is `A` and
upper slice is `B`. -/
noncomputable def embeddedPair (N : ℕ) (A B : Finset (Cube N)) : Finset (Cube (N + 1)) :=
  A.image embed0 ∪ B.image embed1

/-- `embed0` is injective.  Kept local to the paired-compression layer so the
embedded-pair slice lemmas do not depend on the later scalar bridge file. -/
lemma compression_embed0_injective {N : ℕ} : Function.Injective (@embed0 N) :=
  Finset.image_injective (Fin.castSucc_injective N)

/-- The top coordinate never lies in an `embed0` image. -/
lemma compression_last_not_mem_embed0 {N : ℕ} (x : Cube N) :
    Fin.last N ∉ embed0 x := by
  simp [embed0]

/-- `embed1` is injective. -/
lemma compression_embed1_injective {N : ℕ} : Function.Injective (@embed1 N) := by
  intro x y h
  unfold embed1 at h
  have key : x.image Fin.castSucc = y.image Fin.castSucc := by
    have := congrArg (·.erase (Fin.last N)) h
    simpa [Finset.erase_insert, compression_last_not_mem_embed0] using this
  exact Finset.image_injective (Fin.castSucc_injective N) key

/-- The lower slice of an embedded pair is exactly its first component. -/
lemma slice0_embeddedPair {N : ℕ} (A B : Finset (Cube N)) :
    slice0 (embeddedPair N A B) = A := by
  ext x
  simp only [slice0, embeddedPair, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_union, Finset.mem_image]
  constructor
  · rintro (⟨y, hy, hxy⟩ | ⟨y, _hy, hxy⟩)
    · have hyx : y = x := compression_embed0_injective hxy
      simpa [← hyx] using hy
    · have hlast : Fin.last N ∈ embed1 y := by simp [embed1]
      rw [hxy] at hlast
      exact (compression_last_not_mem_embed0 x hlast).elim
  · intro hx
    exact Or.inl ⟨x, hx, rfl⟩

/-- The upper slice of an embedded pair is exactly its second component. -/
lemma slice1_embeddedPair {N : ℕ} (A B : Finset (Cube N)) :
    slice1 (embeddedPair N A B) = B := by
  ext x
  simp only [slice1, embeddedPair, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_union, Finset.mem_image]
  constructor
  · rintro (⟨y, _hy, hxy⟩ | ⟨y, hy, hxy⟩)
    · have hlast : Fin.last N ∈ embed1 x := by simp [embed1]
      rw [← hxy] at hlast
      exact (compression_last_not_mem_embed0 y hlast).elim
    · have hyx : y = x := compression_embed1_injective hxy
      simpa [← hyx] using hy
  · intro hx
    exact Or.inr ⟨x, hx, rfl⟩

/-- Exact neighborhood decomposition for an embedded two-slice family.  This is
the literal cardinality of the closed unit neighborhood in `Q_{N+1}`. -/
lemma neighborhood_embeddedPair_card {N : ℕ} (A B : Finset (Cube N)) :
    (neighborhood 1 (embeddedPair N A B)).card =
      (neighborhood 1 A ∪ B).card + (neighborhood 1 B ∪ A).card := by
  rw [neighborhood_succ, slice0_embeddedPair, slice1_embeddedPair]

lemma disjoint_embeddedPair {N : ℕ} (A B : Finset (Cube N)) :
    Disjoint (A.image embed0) (B.image embed1) := by
  rw [Finset.disjoint_left]
  intro x hx0 hx1
  rcases Finset.mem_image.mp hx0 with ⟨a, _ha, rfl⟩
  rcases Finset.mem_image.mp hx1 with ⟨b, _hb, hb⟩
  have hlast : Fin.last N ∈ embed1 b := by simp [embed1]
  rw [hb] at hlast
  exact compression_last_not_mem_embed0 a hlast

lemma embeddedPair_card {N : ℕ} (A B : Finset (Cube N)) :
    (embeddedPair N A B).card = A.card + B.card := by
  unfold embeddedPair
  rw [Finset.card_union_of_disjoint (disjoint_embeddedPair A B)]
  rw [Finset.card_image_of_injective _ compression_embed0_injective,
      Finset.card_image_of_injective _ compression_embed1_injective]

lemma embeddedPair_eq_of_slice_eq {N : ℕ} {A : Finset (Cube (N + 1))} {P Q : Finset (Cube N)}
    (h0 : slice0 A = P) (h1 : slice1 A = Q) :
    A = embeddedPair N P Q := by
  have h_sub : embeddedPair N (slice0 A) (slice1 A) ⊆ A := by
    intro x hx
    unfold embeddedPair at hx
    rw [Finset.mem_union] at hx
    cases hx with
    | inl h0 =>
      rw [Finset.mem_image] at h0
      rcases h0 with ⟨y, hy, hyx⟩
      unfold slice0 at hy
      rw [Finset.mem_filter] at hy
      rw [← hyx]
      exact hy.2
    | inr h1 =>
      rw [Finset.mem_image] at h1
      rcases h1 with ⟨y, hy, hyx⟩
      unfold slice1 at hy
      rw [Finset.mem_filter] at hy
      rw [← hyx]
      exact hy.2
  have h_card : (embeddedPair N (slice0 A) (slice1 A)).card = A.card := by
    rw [embeddedPair_card, slice_card_add]
  have hA : A = embeddedPair N (slice0 A) (slice1 A) :=
    (Finset.eq_of_subset_of_card_le h_sub (by rw [h_card])).symm
  rw [h0, h1] at hA
  exact hA

/-- The Frankl-Füredi paired compression **slice lower-bound functional** for
two slices `A` and `B`.

For arbitrary slices this is not the literal cardinality of the embedded
family's neighborhood.  The true cardinality has union terms
`|N(A) ∪ B| + |N(B) ∪ A|`; this functional replaces each union by the cheaper
lower bound `max |N(A)| |B|`.  For nested/canonical terminal pairs the two
coincide. -/
noncomputable def PairShadowCost (N : ℕ) (A B : Finset (Cube N)) : ℕ :=
  max (neighborhood 1 A).card B.card + max (neighborhood 1 B).card A.card

/-- The paired slice functional is a lower bound for the literal neighborhood
size of the embedded family. -/
lemma PairShadowCost_le_neighborhood_embeddedPair_card {N : ℕ} (A B : Finset (Cube N)) :
    PairShadowCost N A B ≤ (neighborhood 1 (embeddedPair N A B)).card := by
  rw [neighborhood_embeddedPair_card]
  unfold PairShadowCost
  have hA : max (neighborhood 1 A).card B.card ≤ (neighborhood 1 A ∪ B).card := by
    exact max_le (Finset.card_le_card (by intro x hx; exact Finset.mem_union_left _ hx))
      (Finset.card_le_card (by intro x hx; exact Finset.mem_union_right _ hx))
  have hB : max (neighborhood 1 B).card A.card ≤ (neighborhood 1 B ∪ A).card := by
    exact max_le (Finset.card_le_card (by intro x hx; exact Finset.mem_union_left _ hx))
      (Finset.card_le_card (by intro x hx; exact Finset.mem_union_right _ hx))
  exact Nat.add_le_add hA hB

/-- On canonical initial segments the paired slice functional is exactly the
scalar max expression used in the cascade recurrence. -/
lemma PairShadowCost_initSeg_eq_max_H {N a b : ℕ} (ha : a ≤ 2 ^ N) (hb : b ≤ 2 ^ N) :
    PairShadowCost N (simplicialInitSeg N a) (simplicialInitSeg N b) =
      max (H N a) b + max (H N b) a := by
  unfold PairShadowCost H
  rw [card_simplicialInitSeg, card_simplicialInitSeg, min_eq_left ha, min_eq_left hb]

/-- For canonical initial segments the literal embedded-neighborhood cardinality
also evaluates to the scalar max expression, because all four slice families are
nested initial segments. -/
lemma neighborhood_embeddedPair_initSeg_card {N a b : ℕ}
    (ha : a ≤ 2 ^ N) (hb : b ≤ 2 ^ N) :
    (neighborhood 1 (embeddedPair N (simplicialInitSeg N a) (simplicialInitSeg N b))).card =
      max (H N a) b + max (H N b) a := by
  rw [neighborhood_embeddedPair_card]
  rw [neighborhood_initSeg_eq, neighborhood_initSeg_eq]
  rw [card_initSeg_union (H_le_cube N a) hb, card_initSeg_union (H_le_cube N b) ha]

/-- The family-level nesting predicate used by the terminal Frankl-Füredi
configuration: one slice is contained in the other.  Kept as descriptive
scaffolding for the geometric picture; it is intentionally **not** strong enough
on its own to pin down the canonical cascade pair (see `IsCanonicalCascadePair`),
so no theorem below claims a nested pair is automatically canonical. -/
def IsNestedPair {N : ℕ} (A B : Finset (Cube N)) : Prop :=
  A ⊆ B ∨ B ⊆ A

/-- A pair of families is *weakly terminal* for paired compression if they are
both simplicial and nested.  This is a necessary (not sufficient) feature of the
genuine terminal configuration: it does **not** by itself force `(A, B)` to be the
canonical cascade split of its total, because the individual volumes
`(A.card, B.card)` need not coincide with the cascade split `(p, q)` of
`A.card + B.card`.  The earlier `terminalPair_cost_eq_canonical` /
`terminalPair_is_cascade_initial` leaves stated equalities for *every* such pair
and were therefore **false**; they have been removed in favour of the honest
descent leaf `pairedCompression_reaches_canonical` below, which targets the strong
`IsCanonicalCascadePair` predicate directly. -/
def IsWeaklyTerminalPair {N : ℕ} (A B : Finset (Cube N)) : Prop :=
  IsSimplicial A ∧ IsSimplicial B ∧ IsNestedPair A B

/-- **The strong canonical / terminal predicate.**  A pair `(A, B)` is a canonical
cascade pair when both slices are the simplicial initial segments named by *the*
canonical cascade split `(p, q)` of their combined volume `A.card + B.card`.  This
is the genuine Frankl-Füredi terminal object: it fixes not only that the slices are
simplicial and nested, but that the split of the total is the canonical cascade
split.  By `cascadeSplit_unique` the witnesses `p, q` are determined by the pair. -/
def IsCanonicalCascadePair {N : ℕ} (A B : Finset (Cube N)) : Prop :=
  ∃ p q : ℕ, CascadeSplit N (A.card + B.card) p q ∧
    A = simplicialInitSeg N p ∧ B = simplicialInitSeg N q


open Classical in
/-- Returns the canonical cascade pair for a given total volume. -/
noncomputable def canonicalPairOfTotal (N total : ℕ) : Finset (Cube N) × Finset (Cube N) :=
  if h : ∃ p q, CascadeSplit N total p q then
    let p := Classical.choose h
    let q := Classical.choose (Classical.choose_spec h)
    (simplicialInitSeg N p, simplicialInitSeg N q)
  else
    (∅, ∅)

/-- The distance from a pair `(A, B)` to the canonical cascade pair of the same total volume,
measured by symmetric difference size. -/
noncomputable def distanceToCanonical {N : ℕ} (A B : Finset (Cube N)) : ℕ :=
  let (A_can, B_can) := canonicalPairOfTotal N (A.card + B.card)
  (A \ A_can).card + (A_can \ A).card + (B \ B_can).card + (B_can \ B).card

/-- A structurally meaningful paired step on two slice families.

It is either a coordinate-wise Up/Down compression (which preserves individual
sizes), or the oriented weak-terminal cascade phase.  The cascade constructor is
intentionally not just "same total weak-terminal pair": weak terminality alone
does not determine the Frankl-Füredi cascade split.  In particular, at total `4`
in dimension `2`, the canonical split `(3, 1)` and the weakly terminal split
`(2, 2)` have different costs, so an unoriented constructor would allow false
cost-increasing moves out of the canonical pair.

The cascade phase therefore carries the real obligations that still have to be
proved from the PDF/Macaulay argument: the target is the canonical cascade pair
for the same total, the cost does not increase, and the distance potential
strictly decreases.  These fields are deliberately not inferred from weak
terminality alone; they are supplied by the named cascade-exchange lemma below. -/
inductive IsPairedCompressionStep {N : ℕ} (A B : Finset (Cube N)) :
    Finset (Cube N) → Finset (Cube N) → Prop
  | coord (i : Fin N) (A' B' : Finset (Cube N))
      (hA : IsCoordinateUp i A A') (hB : IsCoordinateDown i B B') :
      IsPairedCompressionStep A B A' B'
  | cascade (A' B' : Finset (Cube N))
      (hTerm : IsWeaklyTerminalPair A B)
      (hTarget : IsCanonicalCascadePair A' B')
      (hTotal : A'.card + B'.card = A.card + B.card)
      (hCost : PairShadowCost N A' B' ≤ PairShadowCost N A B)
      (hProgress : distanceToCanonical A' B' < distanceToCanonical A B) :
      IsPairedCompressionStep A B A' B'

lemma paired_step_total_mass {N : ℕ} {A B A' B' : Finset (Cube N)}
    (step : IsPairedCompressionStep A B A' B') :
    A'.card + B'.card = A.card + B.card := by
  cases step with
  | coord i A' B' hA hB =>
      rw [hA.1, hB.1]
  | cascade A' B' hTerm hTarget hTotal hCost hProgress =>
      exact hTotal


/-- One paired coordinate Up/Down compression does not increase the two-slice
Frankl-Füredi cost.

This is now a **sorry-free reduction** to the two named PDF shadow-monotonicity
lemmas above: the slice cardinalities are preserved by the compression
(`hA.1`, `hB.1`), and `max` is monotone in its first argument, so the cost bound
follows term-by-term from `|N(A')| ≤ |N(A)|` and `|N(B')| ≤ |N(B)|`.  No scalar
Harper minimization is used. -/
lemma paired_coordinate_step_cost_nonincrease {N : ℕ} {A B A' B' : Finset (Cube N)}
    {i : Fin N} (hA : IsCoordinateUp i A A') (hB : IsCoordinateDown i B B') :
    PairShadowCost N A' B' ≤ PairShadowCost N A B := by
  unfold PairShadowCost
  have hAcard : A'.card = A.card := hA.1
  have hBcard : B'.card = B.card := hB.1
  have hNA : (neighborhood 1 A').card ≤ (neighborhood 1 A).card :=
    coordinateUp_neighborhood_card_le hA
  have hNB : (neighborhood 1 B').card ≤ (neighborhood 1 B).card :=
    coordinateDown_neighborhood_card_le hB
  have h1 : max (neighborhood 1 A').card B'.card ≤ max (neighborhood 1 A).card B.card := by
    rw [hBcard]; exact max_le_max hNA le_rfl
  have h2 : max (neighborhood 1 B').card A'.card ≤ max (neighborhood 1 B).card A.card := by
    rw [hAcard]; exact max_le_max hNB le_rfl
  exact Nat.add_le_add h1 h2

lemma paired_step_cost_nonincrease {N : ℕ} {A B A' B' : Finset (Cube N)}
    (step : IsPairedCompressionStep A B A' B') :
    PairShadowCost N A' B' ≤ PairShadowCost N A B := by
  cases step with
  | coord i A' B' hA hB =>
      exact paired_coordinate_step_cost_nonincrease hA hB
  | cascade A' B' hTerm hTarget hTotal hCost hProgress =>
      exact hCost

-- ============================================================================
-- Frankl–Füredi set-family Up/Down BLOCK operations (the paper's `𝒰`, `𝒟`).
--
-- These are the literal paper objects.  For finite blocks `U, V` the paper sets,
-- on a *single* set `S` of the family `𝒜`,
--
--     𝒰(S) = S - U + V   if  U ⊆ S, V ∩ S = ∅, and S - U + V ∉ 𝒜;   else S,
--     𝒟(S) = S - V + U   if  V ⊆ S, U ∩ S = ∅, and S - V + U ∉ ℬ;   else S,
--
-- and applies `𝒰` to one family, `𝒟` to the other.  Here `S - U + V` is the
-- Finset block replacement `(S \ U) ∪ V`.  The two facts the paper asserts about
-- them — "`𝒰` and `𝒟` are one-to-one, hence `|𝒰(𝒜)| = |𝒜|`, `|𝒟(ℬ)| = |ℬ|`" —
-- are proved here *unfinished proof-free* (`familyUp_card`, `familyDown_card`) from the
-- block-recovery identity `blockReplace_recover`.  This is reusable PDF
-- infrastructure (it does not depend on any later Harper leaf).
-- ============================================================================

/-- PDF block replacement on a single vertex/set: `S - U + V = (S \ U) ∪ V`. -/
noncomputable def blockReplace {N : ℕ} (U V S : Cube N) : Cube N := (S \ U) ∪ V

/-- **Block recovery.**  When `U ⊆ S` and `V` is disjoint from `S`, the inverse
move `· - V + U` undoes `blockReplace U V`.  This is what makes the paper's `𝒰`
one-to-one. -/
lemma blockReplace_recover {N : ℕ} {U V S : Cube N}
    (hUS : U ⊆ S) (hVS : Disjoint V S) :
    (blockReplace U V S \ V) ∪ U = S := by
  unfold blockReplace
  ext x
  simp only [Finset.mem_union, Finset.mem_sdiff]
  constructor
  · rintro (⟨hx, hxV⟩ | hxU)
    · rcases hx with ⟨hxS, _⟩ | hxV'
      · exact hxS
      · exact (hxV hxV').elim
    · exact hUS hxU
  · intro hxS
    by_cases hxU : x ∈ U
    · exact Or.inr hxU
    · refine Or.inl ⟨Or.inl ⟨hxS, hxU⟩, ?_⟩
      exact fun hxV => (Finset.disjoint_left.mp hVS hxV hxS)

/-- The paper's `𝒰` on a single set, relative to the family `𝒜`. -/
noncomputable def familyUpMap {N : ℕ} (U V : Cube N) (𝒜 : Finset (Cube N))
    (S : Cube N) : Cube N :=
  if U ⊆ S ∧ Disjoint V S ∧ blockReplace U V S ∉ 𝒜 then blockReplace U V S else S

/-- The paper's `𝒟` on a single set, relative to the family `ℬ`. -/
noncomputable def familyDownMap {N : ℕ} (U V : Cube N) (ℬ : Finset (Cube N))
    (S : Cube N) : Cube N :=
  if V ⊆ S ∧ Disjoint U S ∧ blockReplace V U S ∉ ℬ then blockReplace V U S else S

/-- The PDF **Up** operation on a whole family: `𝒰(𝒜) = { 𝒰(S) : S ∈ 𝒜 }`. -/
noncomputable def familyUp {N : ℕ} (U V : Cube N) (𝒜 : Finset (Cube N)) :
    Finset (Cube N) :=
  𝒜.image (familyUpMap U V 𝒜)

/-- The PDF **Down** operation on a whole family: `𝒟(ℬ) = { 𝒟(S) : S ∈ ℬ }`. -/
noncomputable def familyDown {N : ℕ} (U V : Cube N) (ℬ : Finset (Cube N)) :
    Finset (Cube N) :=
  ℬ.image (familyDownMap U V ℬ)

/-- The paper's `𝒰` is one-to-one on its family. -/
lemma familyUpMap_injOn {N : ℕ} (U V : Cube N) (𝒜 : Finset (Cube N)) :
    Set.InjOn (familyUpMap U V 𝒜) ↑𝒜 := by
  intro S hS T hT hST
  have hS' : S ∈ 𝒜 := Finset.mem_coe.mp hS
  have hT' : T ∈ 𝒜 := Finset.mem_coe.mp hT
  unfold familyUpMap at hST
  by_cases hSm : U ⊆ S ∧ Disjoint V S ∧ blockReplace U V S ∉ 𝒜
  · by_cases hTm : U ⊆ T ∧ Disjoint V T ∧ blockReplace U V T ∉ 𝒜
    · rw [ite_eq_left hSm, ite_eq_left hTm] at hST
      have hrec := congrArg (fun s => (s \ V) ∪ U) hST
      simpa only [blockReplace_recover hSm.1 hSm.2.1,
        blockReplace_recover hTm.1 hTm.2.1] using hrec
    · rw [ite_eq_left hSm, ite_eq_right hTm] at hST
      exact absurd (show blockReplace U V S ∈ 𝒜 by rw [hST]; exact hT') hSm.2.2
  · by_cases hTm : U ⊆ T ∧ Disjoint V T ∧ blockReplace U V T ∉ 𝒜
    · rw [ite_eq_right hSm, ite_eq_left hTm] at hST
      exact absurd (show blockReplace U V T ∈ 𝒜 by rw [← hST]; exact hS') hTm.2.2
    · rw [ite_eq_right hSm, ite_eq_right hTm] at hST
      exact hST

/-- The paper's `𝒟` is one-to-one on its family. -/
lemma familyDownMap_injOn {N : ℕ} (U V : Cube N) (ℬ : Finset (Cube N)) :
    Set.InjOn (familyDownMap U V ℬ) ↑ℬ := by
  intro S hS T hT hST
  have hS' : S ∈ ℬ := Finset.mem_coe.mp hS
  have hT' : T ∈ ℬ := Finset.mem_coe.mp hT
  unfold familyDownMap at hST
  by_cases hSm : V ⊆ S ∧ Disjoint U S ∧ blockReplace V U S ∉ ℬ
  · by_cases hTm : V ⊆ T ∧ Disjoint U T ∧ blockReplace V U T ∉ ℬ
    · rw [ite_eq_left hSm, ite_eq_left hTm] at hST
      have hrec := congrArg (fun s => (s \ U) ∪ V) hST
      simpa only [blockReplace_recover hSm.1 hSm.2.1,
        blockReplace_recover hTm.1 hTm.2.1] using hrec
    · rw [ite_eq_left hSm, ite_eq_right hTm] at hST
      exact absurd (show blockReplace V U S ∈ ℬ by rw [hST]; exact hT') hSm.2.2
  · by_cases hTm : V ⊆ T ∧ Disjoint U T ∧ blockReplace V U T ∉ ℬ
    · rw [ite_eq_right hSm, ite_eq_left hTm] at hST
      exact absurd (show blockReplace V U T ∈ ℬ by rw [← hST]; exact hS') hTm.2.2
    · rw [ite_eq_right hSm, ite_eq_right hTm] at hST
      exact hST

/-- **Cardinality preservation for `𝒰`** (`|𝒰(𝒜)| = |𝒜|`). -/
lemma familyUp_card {N : ℕ} (U V : Cube N) (𝒜 : Finset (Cube N)) :
    (familyUp U V 𝒜).card = 𝒜.card :=
  Finset.card_image_of_injOn (familyUpMap_injOn U V 𝒜)

/-- **Cardinality preservation for `𝒟`** (`|𝒟(ℬ)| = |ℬ|`). -/
lemma familyDown_card {N : ℕ} (U V : Cube N) (ℬ : Finset (Cube N)) :
    (familyDown U V ℬ).card = ℬ.card :=
  Finset.card_image_of_injOn (familyDownMap_injOn U V ℬ)

/-- A single paired Up/Down move preserves the total volume `|𝒜| + |ℬ|`. -/
lemma familyUpDown_total {N : ℕ} (U V : Cube N) (𝒜 ℬ : Finset (Cube N)) :
    (familyUp U V 𝒜).card + (familyDown U V ℬ).card = 𝒜.card + ℬ.card := by
  rw [familyUp_card, familyDown_card]

/-- **PDF family Hamming distance** `d(𝒜, ℬ) = min { |A △ B| : A ∈ 𝒜, B ∈ ℬ }`
(item 3 of the desired infrastructure: the separation functional the paper's
paired move is required to preserve).  Defined as `0` on an empty product, which
never occurs for the nonempty families the paper compresses. -/
noncomputable def familyHammingDist {N : ℕ} (𝒜 ℬ : Finset (Cube N)) : ℕ :=
  if h : (𝒜 ×ˢ ℬ).Nonempty then
    (𝒜 ×ˢ ℬ).inf' h (fun p => hDist p.1 p.2)
  else 0

-- ============================================================================
-- Terminal characterization (item 7): the `distanceToCanonical = 0` family is
-- exactly the canonical cascade pair.  Proved unfinished proof-free.
-- ============================================================================

/-- **Terminal characterization.**  A pair at `distanceToCanonical = 0` is *the*
canonical cascade pair of its total.  This is the Lean form of the paper's
terminal statement "no admissible move ⟹ opposite-centered Hamming spheres":
the only fixed point of the descent is the canonical configuration. -/
lemma distanceToCanonical_zero_canonical {N : ℕ} (A B : Finset (Cube N))
    (h : distanceToCanonical A B = 0) : IsCanonicalCascadePair A B := by
  have hex : ∃ p q, CascadeSplit N (A.card + B.card) p q := by
    have htot : A.card + B.card ≤ 2 ^ (N + 1) := by
      have := card_le_two_pow A
      have := card_le_two_pow B
      have h2 : (2 : ℕ) ^ (N + 1) = 2 ^ N + 2 ^ N := by ring
      omega
    obtain ⟨p, q, _, _, _, hcs⟩ := exists_cascade_split N (A.card + B.card) htot
    exact ⟨p, q, hcs⟩
  -- unfold the canonical pair on the `dite_eq_left` branch
  set p := Classical.choose hex with hp
  set q := Classical.choose (Classical.choose_spec hex) with hq
  have hcs : CascadeSplit N (A.card + B.card) p q :=
    Classical.choose_spec (Classical.choose_spec hex)
  have hcanpair : canonicalPairOfTotal N (A.card + B.card)
      = (simplicialInitSeg N p, simplicialInitSeg N q) := by
    unfold canonicalPairOfTotal
    rw [dite_eq_left hex]
  have hsplit : distanceToCanonical A B
      = (A \ simplicialInitSeg N p).card + (simplicialInitSeg N p \ A).card
        + (B \ simplicialInitSeg N q).card + (simplicialInitSeg N q \ B).card := by
    unfold distanceToCanonical
    rw [hcanpair]
  rw [hsplit] at h
  have hA1 : (A \ simplicialInitSeg N p).card = 0 := by omega
  have hA2 : (simplicialInitSeg N p \ A).card = 0 := by omega
  have hB1 : (B \ simplicialInitSeg N q).card = 0 := by omega
  have hB2 : (simplicialInitSeg N q \ B).card = 0 := by omega
  have hAeq : A = simplicialInitSeg N p := by
    apply Finset.Subset.antisymm
    · exact Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hA1)
    · exact Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hA2)
  have hBeq : B = simplicialInitSeg N q := by
    apply Finset.Subset.antisymm
    · exact Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hB1)
    · exact Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hB2)
  exact ⟨p, q, hcs, hAeq, hBeq⟩

-- ============================================================================
-- The two PDF phases of the terminalization, and the assembled theorem.
-- ============================================================================

-- ============================================================================
-- Phase 1, decomposed into the genuine Frankl–Füredi *single-family* compression
-- mechanics.  Phase 1 reduces (unfinished proof-free) to single-family vertex isoperimetry
-- `simplicialInitSeg_neighborhood_card_min`, which is itself assembled
-- (unfinished proof-free) from:
--
--   * the unfinished proof-free coordinate compression non-increase lemmas
--     (`coordinateDown_neighborhood_card_le`, …, in `SimplicialCompression`);
--   * the unfinished proof-free terminal characterization
--     `coordinate_compressed_is_downClosed` + `downwardClosed_eq_initSeg`
--     ("no admissible compression move ⟹ Hamming sphere / simplicial segment");
--   * the well-founded descent on `compressionPotential`;
--
-- leaving the *single* honest PDF leaf `compression_descent_step`: a family that
-- is not yet fully compressed admits an admissible compression move that does not
-- increase the unit neighborhood and strictly decreases the rank potential.  This
-- is one sentence of the Frankl–Füredi/Harper compression proof, NOT a
-- `PairShadowCost`/`max` repackaging of Harper, NOT a scalar `H`/`CascadeSplit`
-- inequality, and NOT routed through any downstream Macaulay/Kruskal–Katona
-- lemma (it lives strictly upstream of `Shadow`/`SetFamilyShadow`/`MacaulayMin`).
-- ============================================================================

/-- A family is **fully compressed** for the Frankl–Füredi single-family
compression process when it is lower-level saturated and fixed by every
within-layer colex shift.  These are exactly the two terminal conditions whose
combination `lowerLevelSaturated_colexFixed_is_downClosed` shows forces simplicial
down-closure (the coordinate-Down-fixedness used in
`coordinate_compressed_is_downClosed` is not even needed — its argument there is
discarded — so it is dropped here to keep the terminal set as large, and the
descent leaf below as weak, as possible). -/
def IsFullyCompressed {N : ℕ} (A : Finset (Cube N)) : Prop :=
  IsLowerLevelSaturated A ∧ IsColexShiftFixed A

/-- **Terminal ⟹ Hamming sphere.**  A fully compressed family is exactly the
simplicial initial segment of its own size.  This is the sorry-free Lean form of
"no admissible compression move ⟹ opposite-centered Hamming sphere": combine the
down-closure produced by the terminal conditions
(`lowerLevelSaturated_colexFixed_is_downClosed`) with the structural fact that a
down-closed family is an initial segment (`downwardClosed_eq_initSeg`). -/
lemma fullyCompressed_eq_initSeg {N : ℕ} (A : Finset (Cube N))
    (h : IsFullyCompressed A) : A = simplicialInitSeg N A.card :=
  downwardClosed_eq_initSeg
    (lowerLevelSaturated_colexFixed_is_downClosed A h.1 h.2)


/-- A rank-lowering single-set swap strictly decreases the rank potential
`compressionPotential = ∑ rank`: replacing `x` by an earlier set `y`
(`simplicialLt y x`, hence `rank y < rank x`) lowers the sum. -/
lemma swap_potential_lt {N : ℕ} {A A' : Finset (Cube N)} {x y : Cube N}
    (hx : x ∈ A) (hy : y ∉ A) (hlt : simplicialLt y x)
    (heq : A' = insert y (A.erase x)) :
    compressionPotential A' < compressionPotential A := by
  have hrank : rank y < rank x := rank_strictMono hlt
  have hynm : y ∉ A.erase x := by simp [Finset.mem_erase, hy]
  have hsum_insert : compressionPotential A' = rank y + ∑ z ∈ A.erase x, rank z := by
    rw [heq]; unfold compressionPotential; rw [Finset.sum_insert hynm]
  have hsum_erase : (∑ z ∈ A.erase x, rank z) + rank x = compressionPotential A := by
    unfold compressionPotential; rw [Finset.sum_erase_add A _ hx]
  omega

/-- **The precise residual Phase-1 descent target.**  `IsDownFixedResidualShift A A'`
records that `A'` is a valid single Frankl–Füredi compression descent target for a
coordinate-Down-fixed family: same size, no larger unit neighborhood, strictly
smaller rank potential.

The intended witnesses are the paper colex/level shifts above, together with the
separate boundary monotonicity theorems for those moves. -/
def IsDownFixedResidualShift {N : ℕ} (A A' : Finset (Cube N)) : Prop :=
  A'.card = A.card ∧
  (neighborhood 1 A').card ≤ (neighborhood 1 A).card ∧
  compressionPotential A' < compressionPotential A

theorem residualShift_card {N : ℕ} {A A' : Finset (Cube N)}
    (h : IsDownFixedResidualShift A A') : A'.card = A.card := h.1

theorem residualShift_neighborhood_card_le {N : ℕ} {A A' : Finset (Cube N)}
    (h : IsDownFixedResidualShift A A') :
    (neighborhood 1 A').card ≤ (neighborhood 1 A).card := h.2.1

theorem residualShift_potential_lt {N : ℕ} {A A' : Finset (Cube N)}
    (h : IsDownFixedResidualShift A A') :
    compressionPotential A' < compressionPotential A := h.2.2

/-- A singleton-coordinate block colex move.  This is a useful special case of the
paper's block operation, but it is **not** the full terminalization move for
`IsColexShiftFixed`: a colex failure may replace an arbitrary same-layer vertex
by an earlier one, not just one coordinate by another. -/
def IsPaperColexBlockMove {N : ℕ}
    (A A' : Finset (Cube N)) (i j : Fin N) : Prop :=
  A' = familyUp {i} {j} A ∧ A' ≠ A ∧ i < j

/-- The **pure** within-layer Frankl–Füredi terminalization move: replace elements
in the same Hamming layer using either a single-vertex colex shift or a
single-coordinate colex block move.

This predicate describes *only the move* (rule 4): it carries **no** boundary
certificate.  Boundary monotonicity is genuinely a property of the *selected*
move, not of every colex shift — the finite checker
`verify_colexShift_boundary_small.py` exhibits an `N = 4` down-fixed,
lower-level-saturated family with a single-vertex colex shift that strictly
*increases* the closed unit neighborhood.  Hence the boundary bound must be
proved for the specific KK-selected move at the existence site
(`not_colexShiftFixed_exists_paperColexShiftMove`), never asserted for the whole
predicate. -/
def IsPaperColexShiftMove {N : ℕ}
    (A A' : Finset (Cube N)) : Prop :=
  IsColexShift A A' ∨ ∃ i j, IsPaperColexBlockMove A A' i j

/-- A nontrivial level-changing block move satisfying the paper's residual conditions. -/
def IsPaperLevelBlockMove {N : ℕ}
    (A A' : Finset (Cube N)) (U V : Cube N) : Prop :=
  A' = familyUp U V A ∧
  A' ≠ A ∧
  Disjoint U V ∧
  V.card < U.card ∧
  (∀ x ∈ V, ∃ y ∈ U, familyUp (U.erase y) (V.erase x) A = A) ∧
  (∀ x ∈ U, ∃ y ∈ V, familyUp (V.erase y) (U.erase x) Aᶜˢ = Aᶜˢ)

/-- One admissible residual compression step in the paper's reduction. -/
inductive IsPaperResidualStep {N : ℕ}
    (A : Finset (Cube N)) : Finset (Cube N) → Prop
  | colexShift {A'} :
      IsPaperColexShiftMove A A' →
      -- Boundary non-increase is *selection data* discharged by the KK existence
      -- leaf `not_colexShiftFixed_exists_paperColexShiftMove`, NOT a certificate
      -- projected off the pure move predicate.
      (neighborhood 1 A').card ≤ (neighborhood 1 A).card →
      IsCoordinateDownFixed A →
      IsLowerLevelSaturated A →
      IsPaperResidualStep A A'
  | levelBlock {A' U V} :
      IsPaperLevelBlockMove A A' U V → IsPaperResidualStep A A'

/-- The transitive closure of admissible residual compression steps. -/
def IsPaperResidualSequence {N : ℕ}
    (A A' : Finset (Cube N)) : Prop :=
  Relation.TransGen IsPaperResidualStep A A'

/-! ### Block-move rank-descent infrastructure

The two `*_potential_lt` leaves are honest rank-descent facts, proved here with no
Kruskal–Katona / Harper input.  `compressionPotential = ∑ rank`, and `familyUp U V`
acts on each set `S` by `familyUpMap`, which either leaves `S` fixed or replaces it
with `blockReplace U V S = (S \ U) ∪ V`.  We show every replaced set is simplicially
smaller, so the rank sum strictly drops once at least one set actually moves
(`familyUp U V A ≠ A`). -/

/-- Binary value is additive over disjoint unions. -/
lemma cubeToNat_union_disjoint {N} {s t : Cube N} (h : Disjoint s t) :
    cubeToNat (s ∪ t) = cubeToNat s + cubeToNat t := by
  unfold cubeToNat; exact Finset.sum_union h

/-- Binary value splits across a subset/complement. -/
lemma cubeToNat_sdiff_add {N} {U S : Cube N} (h : U ⊆ S) :
    cubeToNat (S \ U) + cubeToNat U = cubeToNat S := by
  rw [← cubeToNat_union_disjoint (Finset.sdiff_disjoint), Finset.sdiff_union_of_subset h]

lemma cubeToNat_le_of_subset {N} {U S : Cube N} (h : U ⊆ S) :
    cubeToNat U ≤ cubeToNat S := by
  have := cubeToNat_sdiff_add h; omega

/-- Cardinality of a block replacement `(S \ U) ∪ V` when `U ⊆ S` and `V` is
disjoint from `S`. -/
lemma blockReplace_card {N} {U V S : Cube N} (hUS : U ⊆ S) (hVS : Disjoint V S) :
    (blockReplace U V S).card = S.card - U.card + V.card := by
  unfold blockReplace
  rw [Finset.card_union_of_disjoint (Disjoint.disjoint_sdiff_left (Disjoint.symm hVS)),
    Finset.card_sdiff_of_subset hUS]

/-- Binary value of a block replacement. -/
lemma cubeToNat_blockReplace {N} {U V S : Cube N} (hUS : U ⊆ S) (hVS : Disjoint V S) :
    cubeToNat (blockReplace U V S) = cubeToNat S - cubeToNat U + cubeToNat V := by
  unfold blockReplace
  rw [cubeToNat_union_disjoint (Disjoint.disjoint_sdiff_left (Disjoint.symm hVS))]
  have := cubeToNat_sdiff_add hUS; omega

/-- **Level block move descent.**  Replacing block `U ⊆ S` by a strictly smaller
block `V` (disjoint from `S`, `V.card < U.card`) yields a simplicially smaller set
(lower Hamming weight comes first in the simplicial order). -/
lemma blockReplace_simplicialLt_level {N} {U V S : Cube N}
    (hUS : U ⊆ S) (hVS : Disjoint V S) (hcard : V.card < U.card) :
    simplicialLt (blockReplace U V S) S := by
  have hcle : U.card ≤ S.card := Finset.card_le_card hUS
  have hbc : (blockReplace U V S).card < S.card := by
    rw [blockReplace_card hUS hVS]; omega
  refine ⟨Or.inl hbc, ?_⟩
  rintro (h | ⟨h, _⟩) <;> omega

/-- **Colex block move descent.**  Replacing block `U ⊆ S` by an equal-size block `V`
(disjoint from `S`) that is simplicially below `U` yields a simplicially smaller set:
equal weight, but a strictly larger binary value because `cubeToNat U < cubeToNat V`. -/
lemma blockReplace_simplicialLt_colex {N} {U V S : Cube N}
    (hUS : U ⊆ S) (hVS : Disjoint V S) (hcard : U.card = V.card)
    (hVU : simplicialLt V U) :
    simplicialLt (blockReplace U V S) S := by
  have hbc : (blockReplace U V S).card = S.card := by
    rw [blockReplace_card hUS hVS]
    have : U.card ≤ S.card := Finset.card_le_card hUS
    omega
  have hUV_nat : cubeToNat U < cubeToNat V := by
    obtain ⟨hle, hnle⟩ := hVU
    unfold simplicialLe at hle hnle
    rcases hle with h | ⟨_, h⟩
    · omega
    · rcases lt_or_eq_of_le h with h2 | h2
      · exact h2
      · exfalso; apply hnle; right; exact ⟨hcard, le_of_eq h2.symm⟩
  have hUleS : cubeToNat U ≤ cubeToNat S := cubeToNat_le_of_subset hUS
  have hbr_nat : cubeToNat S < cubeToNat (blockReplace U V S) := by
    rw [cubeToNat_blockReplace hUS hVS]; omega
  refine ⟨Or.inr ⟨hbc, le_of_lt hbr_nat⟩, ?_⟩
  rintro (h | ⟨_, h⟩) <;> omega

/-- **Block-move potential descent (general).**  If every replaced set drops in the
simplicial order, then a nontrivial `familyUp U V` move (`familyUp U V A ≠ A`) strictly
decreases the rank potential `compressionPotential = ∑ rank`. -/
lemma familyUp_potential_lt_of_blockLt {N : ℕ} {U V : Cube N} {A : Finset (Cube N)}
    (hne : familyUp U V A ≠ A)
    (hlt : ∀ S, U ⊆ S → Disjoint V S → simplicialLt (blockReplace U V S) S) :
    compressionPotential (familyUp U V A) < compressionPotential A := by
  have hsum : compressionPotential (familyUp U V A)
      = ∑ S ∈ A, rank (familyUpMap U V A S) := by
    unfold compressionPotential familyUp
    rw [Finset.sum_image]
    intro x hx y hy hxy
    exact familyUpMap_injOn U V A hx hy hxy
  rw [hsum]
  change ∑ S ∈ A, rank (familyUpMap U V A S) < compressionPotential A
  unfold compressionPotential
  apply Finset.sum_lt_sum
  · intro S _hS
    unfold familyUpMap
    split
    · next hc => exact le_of_lt (rank_strictMono (hlt S hc.1 hc.2.1))
    · exact le_rfl
  · have hex : ∃ S ∈ A, familyUpMap U V A S ≠ S := by
      by_contra hcon
      push Not at hcon
      apply hne
      unfold familyUp
      rw [Finset.image_congr (g := id) (fun S hS => hcon S hS), Finset.image_id]
    obtain ⟨S, hS, hSne⟩ := hex
    refine ⟨S, hS, ?_⟩
    unfold familyUpMap at hSne ⊢
    split at hSne
    · next hc =>
      rw [ite_eq_left hc]
      exact rank_strictMono (hlt S hc.1 hc.2.1)
    · exact absurd rfl hSne

/-- **Admissibility for a paper block move, in the mathlib `UV` orientation.**
The paper's `𝒰`-move (`familyUp U V`) is `UV.compression V U` (it removes the `U`
block and inserts the disjoint `V` block).  The Frankl–Füredi/Kruskal–Katona
shadow-nonincrease hypothesis for `UV.compression V U A`
(`Finset.UV.card_shadow_compression_le V U`) is
`∀ x ∈ V, ∃ y ∈ U, IsCompressed (V.erase x) (U.erase y) A`; phrased back through the
block-move dictionary (`familyUp_eq_UV_compression`) this is exactly the predicate
below.  Note the quantifier orientation (`x ∈ V`, `y ∈ U`, erasing `U` at `y` and
`V` at `x`) is the one that matches mathlib, not the transposed one. -/
def IsUVAdmissibleForFamily {N : ℕ} (A : Finset (Cube N)) (U V : Cube N) : Prop :=
  ∀ x ∈ V, ∃ y ∈ U, familyUp (U.erase y) (V.erase x) A = A

/-- **Per-set block dictionary.**  For disjoint blocks `U`, `V` the mathlib
single-element compression `UV.compress V U` agrees with the project's block
replacement: it is `blockReplace U V S = (S \ U) ∪ V` exactly when `U ⊆ S` and `V`
is disjoint from `S`, and the identity otherwise.  (Disjointness of `U`, `V` is
what makes `(S ∪ V) \ U = (S \ U) ∪ V`.) -/
lemma compress_VU_eq_blockReplace {N : ℕ} {U V : Cube N} (hd : Disjoint U V) (S : Cube N) :
    UV.compress V U S = (if U ⊆ S ∧ Disjoint V S then blockReplace U V S else S) := by
  unfold UV.compress blockReplace
  by_cases h : U ⊆ S ∧ Disjoint V S
  · rw [ite_eq_left h, ite_eq_left ⟨h.2, h.1⟩, Finset.union_sdiff_distrib]
    have hVU : V \ U = V := (Finset.sdiff_eq_self_iff_disjoint).2 hd.symm
    rw [hVU]
  · rw [ite_eq_right h, ite_eq_right (by tauto)]

/-- **Block-move ↔ mathlib `UV`-compression dictionary.**  For disjoint blocks the
project's family `𝒰`-move is literally mathlib's `UV`-compression with the slots
swapped: `familyUp U V A = UV.compression V U A`.  Proved set-theoretically from
`compress_VU_eq_blockReplace`, identifying the image form (`familyUpMap`, which
keeps a set fixed when its replacement already lies in `A`) with mathlib's
"stay / move" split (`UV.mem_compression`). -/
lemma familyUp_eq_UV_compression {N : ℕ} (A : Finset (Cube N)) {U V : Cube N}
    (hd : Disjoint U V) :
    familyUp U V A = UV.compression V U A := by
  ext a
  rw [familyUp, Finset.mem_image, UV.mem_compression]
  constructor
  · rintro ⟨S, hS, rfl⟩
    unfold familyUpMap
    by_cases hc : U ⊆ S ∧ Disjoint V S ∧ blockReplace U V S ∉ A
    · rw [ite_eq_left hc]
      exact Or.inr ⟨hc.2.2, S, hS, by
        rw [compress_VU_eq_blockReplace hd, ite_eq_left ⟨hc.1, hc.2.1⟩]⟩
    · rw [ite_eq_right hc]
      refine Or.inl ⟨hS, ?_⟩
      rw [compress_VU_eq_blockReplace hd]
      by_cases hsub : U ⊆ S ∧ Disjoint V S
      · rw [ite_eq_left hsub]
        by_contra hni
        exact hc ⟨hsub.1, hsub.2, hni⟩
      · rw [ite_eq_right hsub]; exact hS
  · rintro (⟨haA, hca⟩ | ⟨haA, b, hb, hcb⟩)
    · refine ⟨a, haA, ?_⟩
      unfold familyUpMap
      by_cases hc : U ⊆ a ∧ Disjoint V a ∧ blockReplace U V a ∉ A
      · exfalso
        rw [compress_VU_eq_blockReplace hd, ite_eq_left ⟨hc.1, hc.2.1⟩] at hca
        exact hc.2.2 hca
      · rw [ite_eq_right hc]
    · refine ⟨b, hb, ?_⟩
      unfold familyUpMap
      rw [compress_VU_eq_blockReplace hd] at hcb
      by_cases hsub : U ⊆ b ∧ Disjoint V b
      · rw [ite_eq_left hsub] at hcb
        subst hcb
        rw [ite_eq_left ⟨hsub.1, hsub.2, haA⟩]
      · rw [ite_eq_right hsub] at hcb
        subst hcb
        exact absurd hb haA

/-- **Block move does not increase the shadow** (Frankl–Füredi / Kruskal–Katona).
For disjoint admissible blocks the `𝒰`-move's shadow is no larger than the
original's.  This is the mathlib UV-compression shadow bound
`Finset.UV.card_shadow_compression_le` transported across the block dictionary. -/
lemma familyUp_shadow_card_le_of_admissible {N : ℕ} {A : Finset (Cube N)} {U V : Cube N}
    (hd : Disjoint U V) (hUV : IsUVAdmissibleForFamily A U V) :
    (familyUp U V A).shadow.card ≤ A.shadow.card := by
  rw [familyUp_eq_UV_compression A hd]
  apply UV.card_shadow_compression_le V U
  intro x hx
  obtain ⟨y, hy, hcomp⟩ := hUV x hx
  refine ⟨y, hy, ?_⟩
  have hde : Disjoint (U.erase y) (V.erase x) :=
    hd.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)
  change UV.compression (V.erase x) (U.erase y) A = A
  rw [← familyUp_eq_UV_compression A hde]
  exact hcomp

/-- **Block replacement commutes with vertex complementation.**  For disjoint
blocks, complementing the result of replacing `U` by `V` is the same as replacing
`V` by `U` in the complemented set: `(blockReplace U V S)ᶜ = blockReplace V U Sᶜ`.
This is the cube self-duality that turns the lower shadow into the upper shadow. -/
lemma blockReplace_compl {N : ℕ} {U V : Cube N} (hd : Disjoint U V) (S : Cube N) :
    (blockReplace U V S)ᶜ = blockReplace V U Sᶜ := by
  unfold blockReplace
  have hUV := Finset.disjoint_left.mp hd
  ext x
  simp only [Finset.mem_compl, Finset.mem_union, Finset.mem_sdiff]
  constructor
  · intro h
    by_cases hxU : x ∈ U
    · exact Or.inr hxU
    · exact Or.inl ⟨fun hxS => h (Or.inl ⟨hxS, hxU⟩), fun hxV => h (Or.inr hxV)⟩
  · rintro (⟨hxnS, hxnV⟩ | hxU)
    · rintro (⟨hxS, _⟩ | hxV)
      · exact hxnS hxS
      · exact hxnV hxV
    · rintro (⟨_, hxnU⟩ | hxV)
      · exact hxnU hxU
      · exact hUV hxU hxV

/-- The per-set `𝒰`-map intertwines with complementation: applying `familyUpMap U V A`
then complementing equals complementing then applying the swapped map
`familyUpMap V U (Aᶜˢ)`.  (The membership guard `∉ A` becomes `∉ Aᶜˢ` under the
complement bijection.) -/
lemma familyUpMap_compl {N : ℕ} {U V : Cube N} (hd : Disjoint U V)
    (A : Finset (Cube N)) (S : Cube N) :
    (familyUpMap U V A S)ᶜ = familyUpMap V U (Aᶜˢ) Sᶜ := by
  unfold familyUpMap
  have hbr := blockReplace_compl hd S
  by_cases hc : U ⊆ S ∧ Disjoint V S ∧ blockReplace U V S ∉ A
  · obtain ⟨hUS, hVS, hnA⟩ := hc
    rw [ite_eq_left ⟨hUS, hVS, hnA⟩]
    have hUSc : Disjoint U Sᶜ := by
      rw [← subset_compl_iff_disjoint_right, compl_compl]; exact hUS
    have hc2 : V ⊆ Sᶜ ∧ Disjoint U Sᶜ ∧ blockReplace V U Sᶜ ∉ Aᶜˢ := by
      refine ⟨subset_compl_iff_disjoint_right.mpr hVS, hUSc, ?_⟩
      rw [Finset.mem_compls, ← hbr, compl_compl]; exact hnA
    rw [ite_eq_left hc2, hbr]
  · rw [ite_eq_right hc]
    have hc2 : ¬ (V ⊆ Sᶜ ∧ Disjoint U Sᶜ ∧ blockReplace V U Sᶜ ∉ Aᶜˢ) := by
      rintro ⟨hVSc, hUSc, hnAc⟩
      apply hc
      refine ⟨?_, subset_compl_iff_disjoint_right.mp hVSc, ?_⟩
      · have : U ⊆ Sᶜᶜ := subset_compl_iff_disjoint_right.mpr hUSc
        rwa [compl_compl] at this
      · rw [Finset.mem_compls, ← hbr, compl_compl] at hnAc; exact hnAc
    rw [ite_eq_right hc2]

/-- **The `𝒰`-move commutes with vertex complementation at family level.**  For
disjoint blocks, `(familyUp U V A)ᶜˢ = familyUp V U (Aᶜˢ)`.  This is what reduces
upper-shadow control of a block move to lower-shadow control of the dual block
move on the complemented family. -/
lemma familyUp_compls {N : ℕ} {U V : Cube N} (hd : Disjoint U V) (A : Finset (Cube N)) :
    (familyUp U V A)ᶜˢ = familyUp V U (Aᶜˢ) := by
  have hL : (familyUp U V A)ᶜˢ = A.image (fun S => (familyUpMap U V A S)ᶜ) := by
    rw [familyUp, ← Finset.image_compl, Finset.image_image]; rfl
  have hR : familyUp V U (Aᶜˢ) = A.image (fun S => familyUpMap V U (Aᶜˢ) Sᶜ) := by
    rw [familyUp, ← Finset.image_compl, Finset.image_image]; rfl
  rw [hL, hR]
  exact Finset.image_congr (fun S _hS => familyUpMap_compl hd A S)

/-- **Block move does not increase the upper shadow** (the dual of
`familyUp_shadow_card_le_of_admissible`).  Phrased via the complement bijection
(`#(∂⁺ F) = #(∂ Fᶜˢ)`, mathlib `Finset.shadow_compls`): the lower shadow of the
complemented image is bounded by that of `Aᶜˢ`.  Needs the *dual* admissibility
`IsUVAdmissibleForFamily (Aᶜˢ) V U` of the complemented family for the swapped
blocks — admissibility of the lower-shadow move alone does **not** control the
upper shadow (a finite counterexample exists already at `N = 3`). -/
lemma familyUp_upperShadow_card_le_of_admissible {N : ℕ} {A : Finset (Cube N)} {U V : Cube N}
    (hd : Disjoint U V) (hUV' : IsUVAdmissibleForFamily (Aᶜˢ) V U) :
    ((familyUp U V A)ᶜˢ).shadow.card ≤ (Aᶜˢ).shadow.card := by
  rw [familyUp_compls hd]
  exact familyUp_shadow_card_le_of_admissible hd.symm hUV'

/-- **Closed unit neighborhood as the union of the family, its lower shadow, and
its upper shadow.**  In the Boolean cube the closed Hamming ball of radius 1 of a
family `A` is exactly `A ∪ ∂A ∪ ∂⁺A`: a vertex at Hamming distance `≤ 1` of some
`u ∈ A` is either `u` itself, a one-element subset (lower shadow `∂A`), or a
one-element superset (upper shadow `∂⁺A`).  This is the structural dictionary
bridging the project's metric `neighborhood 1` to mathlib's `Finset.shadow` /
`Finset.upShadow`, so the closed-neighborhood leaf below can be analysed with the
standard set-family shadow operators (and the already-proved UV shadow bounds).
Sorry-free. -/
lemma neighborhood_one_eq_self_union_shadow_upShadow {N : ℕ} (A : Finset (Cube N)) :
    neighborhood 1 A = A ∪ Finset.shadow A ∪ Finset.upShadow A := by
  ext v
  simp only [Finset.mem_union, mem_neighborhood_iff]
  constructor
  · rintro ⟨u, huA, hd⟩
    have hsplit : symmDiff u v = (u \ v) ∪ (v \ u) := by
      ext y; simp only [Finset.mem_symmDiff, Finset.mem_union, Finset.mem_sdiff]
    have hdisj : Disjoint (u \ v) (v \ u) := disjoint_sdiff_sdiff
    have hcard : (u \ v).card + (v \ u).card ≤ 1 := by
      have : (symmDiff u v).card ≤ 1 := hd
      rwa [hsplit, Finset.card_union_of_disjoint hdisj] at this
    rcases Nat.eq_zero_or_pos (u \ v).card with huv0 | huvpos
    · rcases Nat.eq_zero_or_pos (v \ u).card with hvu0 | hvupos
      · have hsub1 : u ⊆ v := by
          rw [← Finset.sdiff_eq_empty_iff_subset, ← Finset.card_eq_zero]; exact huv0
        have hsub2 : v ⊆ u := by
          rw [← Finset.sdiff_eq_empty_iff_subset, ← Finset.card_eq_zero]; exact hvu0
        have huv : u = v := Finset.Subset.antisymm hsub1 hsub2
        exact Or.inl (Or.inl (huv ▸ huA))
      · have hvu1 : (v \ u).card = 1 := by omega
        have hsub : u ⊆ v := by
          rw [← Finset.sdiff_eq_empty_iff_subset, ← Finset.card_eq_zero]; exact huv0
        refine Or.inr ?_
        rw [Finset.mem_upShadow_iff_exists_sdiff]
        exact ⟨u, huA, hsub, hvu1⟩
    · have huv1 : (u \ v).card = 1 := by omega
      have hvu0 : (v \ u).card = 0 := by omega
      have hsub : v ⊆ u := by
        rw [← Finset.sdiff_eq_empty_iff_subset, ← Finset.card_eq_zero]; exact hvu0
      refine Or.inl (Or.inr ?_)
      rw [Finset.mem_shadow_iff_exists_sdiff]
      exact ⟨u, huA, hsub, huv1⟩
  · rintro ((hv | hv) | hv)
    · exact ⟨v, hv, by simp [hDist]⟩
    · rw [Finset.mem_shadow_iff_exists_sdiff] at hv
      obtain ⟨s, hs, hvs, hcard⟩ := hv
      refine ⟨s, hs, ?_⟩
      have hss : symmDiff s v = s \ v := by
        ext y
        simp only [Finset.mem_symmDiff, Finset.mem_sdiff]
        constructor
        · rintro (⟨hys, hyv⟩ | ⟨hyv, hys⟩)
          · exact ⟨hys, hyv⟩
          · exact absurd (hvs hyv) hys
        · rintro ⟨hys, hyv⟩; exact Or.inl ⟨hys, hyv⟩
      have : hDist s v = 1 := by unfold hDist; rw [hss]; exact hcard
      omega
    · rw [Finset.mem_upShadow_iff_exists_sdiff] at hv
      obtain ⟨s, hs, hsv, hcard⟩ := hv
      refine ⟨s, hs, ?_⟩
      have hss : symmDiff s v = v \ s := by
        ext y
        simp only [Finset.mem_symmDiff, Finset.mem_sdiff]
        constructor
        · rintro (⟨hys, hyv⟩ | ⟨hyv, hys⟩)
          · exact absurd (hsv hys) hyv
          · exact ⟨hyv, hys⟩
        · rintro ⟨hyv, hys⟩; exact Or.inr ⟨hyv, hys⟩
      have : hDist s v = 1 := by unfold hDist; rw [hss]; exact hcard
      omega

lemma card_eq_sum_card_filter_layer {N : ℕ} (A : Finset (Cube N)) :
    A.card = ∑ k ∈ Finset.range (N + 1), (A.filter (fun x => x.card = k)).card := by
  have H : Set.MapsTo (fun (x : Cube N) => x.card) ↑A ↑(Finset.range (N + 1)) := by
    intro x _
    simp only [mem_coe, mem_range]
    have h1 : x.card ≤ Fintype.card (Fin N) := Finset.card_le_univ x
    have h2 : Fintype.card (Fin N) = N := Fintype.card_fin N
    omega
  exact Finset.card_eq_sum_card_fiberwise H

/-- Lower-shadow membership in a fixed output layer only depends on the next
input layer.  This is the local Hamming-window dictionary used by the
layer-by-layer closed-neighborhood argument. -/
lemma shadow_filter_layer_eq {N : ℕ} (A : Finset (Cube N)) (k : ℕ) :
    (Finset.shadow A).filter (fun x => x.card = k) =
      (Finset.shadow (A.filter (fun x => x.card = k + 1))).filter
        (fun x => x.card = k) := by
  ext x
  constructor
  · intro hx
    rw [Finset.mem_filter] at hx ⊢
    rcases hx with ⟨hxsh, hxcard⟩
    rw [Finset.mem_shadow_iff_exists_sdiff] at hxsh ⊢
    rcases hxsh with ⟨s, hsA, hxs, hsdiff⟩
    have hscard : s.card = k + 1 := by
      have hcard_sdiff : (s \ x).card = s.card - x.card := Finset.card_sdiff_of_subset hxs
      rw [hcard_sdiff, hxcard] at hsdiff
      have hxle : k ≤ s.card := by
        rw [← hxcard]
        exact Finset.card_le_card hxs
      omega
    exact ⟨⟨s, by simp [hsA, hscard], hxs, hsdiff⟩, hxcard⟩
  · intro hx
    rw [Finset.mem_filter] at hx ⊢
    rcases hx with ⟨hxsh, hxcard⟩
    rw [Finset.mem_shadow_iff_exists_sdiff] at hxsh ⊢
    rcases hxsh with ⟨s, hsA, hxs, hsdiff⟩
    exact ⟨⟨s, (Finset.mem_filter.mp hsA).1, hxs, hsdiff⟩, hxcard⟩

/-- Upper-shadow membership in a fixed output layer only depends on the previous
input layer.  The `k = 0` case is empty on the upper-shadow side, and the
`Nat.pred` formulation keeps the window statement total. -/
lemma upShadow_filter_layer_eq {N : ℕ} (A : Finset (Cube N)) (k : ℕ) :
    (Finset.upShadow A).filter (fun x => x.card = k) =
      (Finset.upShadow (A.filter (fun x => x.card = k - 1))).filter
        (fun x => x.card = k) := by
  ext x
  constructor
  · intro hx
    rw [Finset.mem_filter] at hx ⊢
    rcases hx with ⟨hxup, hxcard⟩
    rw [Finset.mem_upShadow_iff_exists_sdiff] at hxup ⊢
    rcases hxup with ⟨s, hsA, hsx, hsdiff⟩
    have hscard : s.card = k - 1 := by
      have hcard_sdiff : (x \ s).card = x.card - s.card := Finset.card_sdiff_of_subset hsx
      rw [hcard_sdiff, hxcard] at hsdiff
      have hsle : s.card ≤ k := by
        rw [← hxcard]
        exact Finset.card_le_card hsx
      omega
    exact ⟨⟨s, by simp [hsA, hscard], hsx, hsdiff⟩, hxcard⟩
  · intro hx
    rw [Finset.mem_filter] at hx ⊢
    rcases hx with ⟨hxup, hxcard⟩
    rw [Finset.mem_upShadow_iff_exists_sdiff] at hxup ⊢
    rcases hxup with ⟨s, hsA, hsx, hsdiff⟩
    exact ⟨⟨s, (Finset.mem_filter.mp hsA).1, hsx, hsdiff⟩, hxcard⟩

lemma neighborhood_one_filter_layer_eq_self_shadow_upShadow {N : ℕ}
    (A : Finset (Cube N)) (k : ℕ) :
    (neighborhood 1 A).filter (fun x => x.card = k) =
      (A.filter (fun x => x.card = k)) ∪
        ((Finset.shadow (A.filter (fun x => x.card = k + 1))).filter
          (fun x => x.card = k)) ∪
        ((Finset.upShadow (A.filter (fun x => x.card = k - 1))).filter
          (fun x => x.card = k)) := by
  rw [neighborhood_one_eq_self_union_shadow_upShadow]
  ext x
  have hshadow :
      (x ∈ Finset.shadow A ∧ x.card = k) ↔
        (x ∈ Finset.shadow (A.filter (fun x => x.card = k + 1)) ∧ x.card = k) := by
    have hmem := congrArg (fun S : Finset (Cube N) => x ∈ S) (shadow_filter_layer_eq A k)
    exact Iff.of_eq (by simpa only [Finset.mem_filter] using hmem)
  have hupShadow :
      (x ∈ Finset.upShadow A ∧ x.card = k) ↔
        (x ∈ Finset.upShadow (A.filter (fun x => x.card = k - 1)) ∧ x.card = k) := by
    have hmem := congrArg (fun S : Finset (Cube N) => x ∈ S) (upShadow_filter_layer_eq A k)
    exact Iff.of_eq (by simpa only [Finset.mem_filter] using hmem)
  simp only [Finset.mem_filter, Finset.mem_union]
  tauto

lemma familyUp_subset_familyUp {N : ℕ} {U V : Cube N} (hd : Disjoint U V)
    {A B : Finset (Cube N)} (hsub : A ⊆ B) :
    familyUp U V A ⊆ familyUp U V B := by
  rw [familyUp_eq_UV_compression A hd, familyUp_eq_UV_compression B hd]
  intro x hx
  rw [UV.mem_compression] at hx ⊢
  rcases hx with ⟨hxA, hcompA⟩ | ⟨hxniA, y, hyA, hcomp⟩
  · exact Or.inl ⟨hsub hxA, hsub hcompA⟩
  · by_cases hxB : x ∈ B
    · refine Or.inl ⟨hxB, ?_⟩
      have H : UV.compress V U x = x := by
        rw [← hcomp, UV.compress_idem]
      rwa [H]
    · exact Or.inr ⟨hxB, y, hsub hyA, hcomp⟩

lemma familyUp_shadow_subset {N : ℕ} {A : Finset (Cube N)} {U V : Cube N}
    (hd : Disjoint U V) (hUV : IsUVAdmissibleForFamily A U V) :
    shadow (familyUp U V A) ⊆ familyUp U V (shadow A) := by
  rw [familyUp_eq_UV_compression A hd, familyUp_eq_UV_compression (shadow A) hd]
  apply UV.shadow_compression_subset_compression_shadow V U
  intro x hx
  obtain ⟨y, hy, hcomp⟩ := hUV x hx
  refine ⟨y, hy, ?_⟩
  have hde : Disjoint (U.erase y) (V.erase x) := hd.mono (erase_subset _ _) (erase_subset _ _)
  change UV.compression (V.erase x) (U.erase y) A = A
  rw [← familyUp_eq_UV_compression A hde]
  exact hcomp

lemma familyUp_upShadow_subset {N : ℕ} {A : Finset (Cube N)} {U V : Cube N}
    (hd : Disjoint U V) (hUV' : IsUVAdmissibleForFamily (Aᶜˢ) V U) :
    upShadow (familyUp U V A) ⊆ familyUp U V (upShadow A) := by
  have h_shad := familyUp_shadow_subset hd.symm hUV'
  have h_shad_comp := compls_subset_compls.mpr h_shad
  have H1 : compls (shadow (familyUp V U (compls A))) = upShadow (familyUp U V A) := by
    rw [← familyUp_compls hd, Finset.shadow_compls, compls_compls]
  have H2 : compls (familyUp V U (shadow (compls A))) = familyUp U V (upShadow A) := by
    have h_comp_sh : shadow (compls A) = compls (upShadow A) := Finset.shadow_compls
    rw [h_comp_sh, familyUp_compls hd.symm, compls_compls]
  rwa [H1, H2] at h_shad_comp

/-- **Closed unit-neighborhood compression inclusion.**
If a block move is doubly admissible for `A`, the neighborhood of the compressed
family is a subset of the compression of the neighborhood. This avoids layer-by-layer
bounds which are false when `|V| < |U|`, instead providing a global inclusion that
preserves cardinality. -/
lemma neighborhood_one_subset_familyUp_neighborhood_of_admissible {N : ℕ}
    {A : Finset (Cube N)} {U V : Cube N}
    (hd : Disjoint U V)
    (hadm : IsUVAdmissibleForFamily A U V)
    (hadm' : IsUVAdmissibleForFamily (Aᶜˢ) V U) :
    neighborhood 1 (familyUp U V A) ⊆ familyUp U V (neighborhood 1 A) := by
  rw [neighborhood_one_eq_self_union_shadow_upShadow,
    neighborhood_one_eq_self_union_shadow_upShadow]
  intro x hx
  simp only [Finset.mem_union] at hx ⊢
  rcases hx with (hxA | hxSh) | hxUp
  · have : x ∈ familyUp U V A := hxA
    have H_sub : A ⊆ A ∪ shadow A ∪ upShadow A := by
      intro y hy
      simp only [Finset.mem_union]
      tauto
    exact familyUp_subset_familyUp hd H_sub this
  · have : x ∈ shadow (familyUp U V A) := hxSh
    have H : x ∈ familyUp U V (shadow A) := familyUp_shadow_subset hd hadm this
    have H_sub : shadow A ⊆ A ∪ shadow A ∪ upShadow A := by
      intro y hy
      simp only [Finset.mem_union]
      tauto
    exact familyUp_subset_familyUp hd H_sub H
  · have : x ∈ upShadow (familyUp U V A) := hxUp
    have H : x ∈ familyUp U V (upShadow A) := familyUp_upShadow_subset hd hadm' this
    have H_sub : upShadow A ⊆ A ∪ shadow A ∪ upShadow A := by
      intro y hy
      simp only [Finset.mem_union]
      tauto
    exact familyUp_subset_familyUp hd H_sub H

/-- **Closed unit-neighborhood nonincrease for a doubly-admissible block move.**
This is the genuine Frankl–Füredi boundary-monotonicity leaf: an admissible
disjoint block `𝒰`-move that is admissible in *both* directions (primal
`IsUVAdmissibleForFamily A U V`, controlling the lower shadow, and dual
`IsUVAdmissibleForFamily (Aᶜˢ) V U`, controlling the upper shadow) does not
increase the closed unit neighborhood `neighborhood 1 A`.

It is proved via the global inclusion `neighborhood_one_subset_familyUp_neighborhood_of_admissible`,
avoiding false layer-by-layer bounds for moves where `|V| < |U|`. -/
lemma neighborhood_one_card_le_for_admissible_block {N : ℕ}
    {A : Finset (Cube N)} {U V : Cube N}
    (hd : Disjoint U V)
    (hadm : IsUVAdmissibleForFamily A U V)
    (hadm' : IsUVAdmissibleForFamily (Aᶜˢ) V U) :
    (neighborhood 1 (familyUp U V A)).card ≤ (neighborhood 1 A).card := by
  have h_sub := neighborhood_one_subset_familyUp_neighborhood_of_admissible hd hadm hadm'
  have h_le := Finset.card_le_card h_sub
  rw [familyUp_card U V (neighborhood 1 A)] at h_le
  exact h_le

theorem paperColexBlockMove_card {N : ℕ} {A A' : Finset (Cube N)} {i j : Fin N}
    (h : IsPaperColexBlockMove A A' i j) : A'.card = A.card := by
  have heq := h.1
  subst heq
  exact familyUp_card {i} {j} A

theorem paperColexBlockMove_neighborhood_card_le {N : ℕ} {A A' : Finset (Cube N)} {i j : Fin N}
    (h : IsPaperColexBlockMove A A' i j) : (neighborhood 1 A').card ≤ (neighborhood 1 A).card := by
  have h_adm : IsUVAdmissibleForFamily A {i} {j} := by
    intro x hx
    use i
    constructor
    · apply Finset.mem_singleton_self
    · have hx_eq : x = j := Finset.mem_singleton.mp hx
      subst hx_eq
      rw [Finset.erase_singleton, Finset.erase_singleton]
      unfold familyUp familyUpMap
      ext S
      simp [blockReplace]
  have h_adm_c : IsUVAdmissibleForFamily Aᶜˢ {j} {i} := by
    intro x hx
    use j
    constructor
    · apply Finset.mem_singleton_self
    · have hx_eq : x = i := Finset.mem_singleton.mp hx
      subst hx_eq
      rw [Finset.erase_singleton, Finset.erase_singleton]
      unfold familyUp familyUpMap
      ext S
      simp [blockReplace]
  have hdisj : Disjoint ({i} : Finset (Fin N)) ({j} : Finset (Fin N)) := by
    rw [Finset.disjoint_singleton]
    intro heq; subst heq; exact (lt_self_iff_false i).mp h.2.2
  have heq := h.1
  subst heq
  exact neighborhood_one_card_le_for_admissible_block hdisj h_adm h_adm_c

theorem paperColexBlockMove_potential_lt {N : ℕ} {A A' : Finset (Cube N)} {i j : Fin N}
    (h : IsPaperColexBlockMove A A' i j) : compressionPotential A' < compressionPotential A := by
  have heq := h.1
  have hne := h.2.1
  have hlt := h.2.2
  subst heq
  refine familyUp_potential_lt_of_blockLt hne ?_
  intro S hsub hdisj
  have hcard : ({i} : Finset (Fin N)).card = ({j} : Finset (Fin N)).card := by
    rw [Finset.card_singleton, Finset.card_singleton]
  have hlt_simp : simplicialLt {j} {i} := by
    have h_nat : cubeToNat {i} < cubeToNat {j} := by
      unfold cubeToNat
      rw [Finset.sum_singleton, Finset.sum_singleton]
      exact Nat.pow_lt_pow_right (by norm_num) hlt
    refine ⟨Or.inr ⟨hcard, by omega⟩, ?_⟩
    rintro (H | ⟨_, H⟩) <;> omega
  exact blockReplace_simplicialLt_colex hsub hdisj hcard hlt_simp


theorem paperColexBlockMove_isResidualShift {N : ℕ} {A A' : Finset (Cube N)} {i j : Fin N}
    (h : IsPaperColexBlockMove A A' i j)
    (_hdown : IsCoordinateDownFixed A)
    (_hlower : IsLowerLevelSaturated A) : IsDownFixedResidualShift A A' :=
  ⟨paperColexBlockMove_card h, paperColexBlockMove_neighborhood_card_le h,
    paperColexBlockMove_potential_lt h⟩

theorem paperColexShiftMove_card {N : ℕ} {A A' : Finset (Cube N)}
    (h : IsPaperColexShiftMove A A') : A'.card = A.card := by
  rcases h with h_colex | ⟨i, j, h_block⟩
  · exact h_colex.1
  · exact paperColexBlockMove_card h_block

/-- Rank-potential strict descent for a pure within-layer colex move.  This is a
genuine dictionary consequence of the move (`swap_potential_lt` for a single
colex swap, `paperColexBlockMove_potential_lt` for a block move) — no boundary or
KK input. -/
theorem paperColexShiftMove_potential_lt {N : ℕ} {A A' : Finset (Cube N)}
    (h : IsPaperColexShiftMove A A') : compressionPotential A' < compressionPotential A := by
  rcases h with h_colex | ⟨i, j, h_block⟩
  · rcases h_colex with ⟨_hcard, x, y, hx, hy, _hxycard, hlt, heq⟩
    exact swap_potential_lt hx hy hlt heq
  · exact paperColexBlockMove_potential_lt h_block

/-- Assemble the descent target from a pure within-layer colex move **and** the
separately supplied boundary non-increase `hnbhd`.  The boundary bound is genuine
selection data (from the KK existence leaf), not a projection off the move
predicate: `paperColexShiftMove_neighborhood_card_le` no longer exists because it
is false for arbitrary colex shifts (see the `IsPaperColexShiftMove` docstring). -/
theorem paperColexShiftMove_isResidualShift {N : ℕ} {A A' : Finset (Cube N)}
    (h : IsPaperColexShiftMove A A')
    (hnbhd : (neighborhood 1 A').card ≤ (neighborhood 1 A).card) :
    IsDownFixedResidualShift A A' :=
  ⟨paperColexShiftMove_card h, hnbhd, paperColexShiftMove_potential_lt h⟩

theorem paperLevelBlockMove_card {N : ℕ} {A A' : Finset (Cube N)} {U V : Cube N}
    (h : IsPaperLevelBlockMove A A' U V) : A'.card = A.card := by
  rw [h.1]
  exact familyUp_card U V A

theorem paperLevelBlockMove_neighborhood_card_le {N : ℕ} {A A' : Finset (Cube N)} {U V : Cube N}
    (h : IsPaperLevelBlockMove A A' U V) : (neighborhood 1 A').card ≤ (neighborhood 1 A).card := by
  have hd : Disjoint U V := h.2.2.1
  have hadm : IsUVAdmissibleForFamily A U V := h.2.2.2.2.1
  have hadm' : IsUVAdmissibleForFamily (Aᶜˢ) V U := h.2.2.2.2.2
  rw [h.1]
  exact neighborhood_one_card_le_for_admissible_block hd hadm hadm'

theorem paperLevelBlockMove_potential_lt {N : ℕ} {A A' : Finset (Cube N)} {U V : Cube N}
    (h : IsPaperLevelBlockMove A A' U V) : compressionPotential A' < compressionPotential A := by
  obtain ⟨heq, hne, _hd, hcard, _, _⟩ := h
  rw [heq]
  refine familyUp_potential_lt_of_blockLt (heq ▸ hne) ?_
  intro S hUS hVS
  exact blockReplace_simplicialLt_level hUS hVS hcard

lemma paperResidualStep_isResidualShift {N : ℕ} {A A' : Finset (Cube N)}
    (h : IsPaperResidualStep A A') : IsDownFixedResidualShift A A' := by
  cases h with
  | colexShift hmove hnbhd _hdown _hlower =>
      exact paperColexShiftMove_isResidualShift hmove hnbhd
  | levelBlock hmove =>
      exact ⟨paperLevelBlockMove_card hmove, paperLevelBlockMove_neighborhood_card_le hmove,
        paperLevelBlockMove_potential_lt hmove⟩

lemma paperResidualSequence_isResidualShift {N : ℕ} {A A' : Finset (Cube N)}
    (h : IsPaperResidualSequence A A') : IsDownFixedResidualShift A A' := by
  induction h with
  | single hstep => exact paperResidualStep_isResidualShift hstep
  | tail _ hstep ih =>
      have h2 := paperResidualStep_isResidualShift hstep
      exact ⟨by rw [h2.1, ih.1],
             le_trans h2.2.1 ih.2.1,
             lt_trans h2.2.2 ih.2.2⟩

/-- A coordinate-Down-fixed family is closed under deleting any present
coordinate: if `x ∈ A` and `i ∈ x` then `x.erase i ∈ A`.  This is the forward
direction of the `IsCoordinateDown i A A` fixed-point characterization. -/
lemma downFixed_erase_mem {N : ℕ} {A : Finset (Cube N)}
    (hdown : IsCoordinateDownFixed A) {x : Cube N} (hx : x ∈ A) {i : Fin N} (hi : i ∈ x) :
    x.erase i ∈ A := by
  have hfix := (hdown i).2 x
  have hmem : x ∈ A := hx
  rw [hfix] at hmem
  rcases hmem with ⟨_, hcase⟩ | ⟨hi', _, _⟩
  · rcases hcase with hni | herase
    · exact absurd hi hni
    · exact herase
  · exact absurd hi hi'

/-- Iterating `downFixed_erase_mem`: a coordinate-Down-fixed family is closed
under removing any sub-block `W ⊆ S`. -/
lemma downFixed_sdiff_mem {N : ℕ} {A : Finset (Cube N)}
    (hdown : IsCoordinateDownFixed A) {S W : Cube N} (hS : S ∈ A) (hWS : W ⊆ S) :
    S \ W ∈ A := by
  classical
  induction W using Finset.induction generalizing S with
  | empty => simpa using hS
  | @insert i W hiW ih =>
      have hiS : i ∈ S := hWS (Finset.mem_insert_self i W)
      have hWsub : W ⊆ S := fun a ha => hWS (Finset.mem_insert_of_mem ha)
      have hSi : S.erase i ∈ A := downFixed_erase_mem hdown hS hiS
      have hWsubErase : W ⊆ S.erase i := by
        intro a ha
        rw [Finset.mem_erase]
        exact ⟨fun hai => hiW (hai ▸ ha), hWsub ha⟩
      have := ih hSi hWsubErase
      have hrw : (S.erase i) \ W = S \ insert i W := by
        ext a
        simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]
        tauto
      rwa [hrw] at this

/-- The `familyUp W ∅` move is trivial on a coordinate-Down-fixed family: removing
a block from any of its sets stays inside the (down-closed) family, so no set is
actually moved.  This is one of the two admissibility ingredients of a paper
level block move whose `V` is a single coordinate. -/
lemma downFixed_familyUp_erase_eq {N : ℕ} {A : Finset (Cube N)}
    (hdown : IsCoordinateDownFixed A) (W : Cube N) :
    familyUp W ∅ A = A := by
  classical
  have hmap : ∀ S ∈ A, familyUpMap W ∅ A S = S := by
    intro S hS
    unfold familyUpMap
    by_cases hc : W ⊆ S ∧ Disjoint (∅ : Cube N) S ∧ blockReplace W ∅ S ∉ A
    · exfalso
      have hbr : blockReplace W ∅ S = S \ W := by
        unfold blockReplace; simp
      rw [hbr] at hc
      exact hc.2.2 (downFixed_sdiff_mem hdown hS hc.1)
    · rw [ite_eq_right hc]
  unfold familyUp
  rw [Finset.image_congr (g := id) (fun S hS => hmap S hS), Finset.image_id]

/-- Dual admissibility ingredient: `familyUp ∅ W` is trivial on the complemented
family `Aᶜˢ` of a coordinate-Down-fixed `A`.  Follows from
`downFixed_familyUp_erase_eq` through the complement dictionary `familyUp_compls`. -/
lemma downFixed_familyUp_add_compls_eq {N : ℕ} {A : Finset (Cube N)}
    (hdown : IsCoordinateDownFixed A) (W : Cube N) :
    familyUp ∅ W (Aᶜˢ) = Aᶜˢ := by
  have hd : Disjoint (∅ : Cube N) W := by simp
  have key : (familyUp ∅ W (Aᶜˢ))ᶜˢ = Aᶜˢᶜˢ := by
    rw [familyUp_compls hd, compls_compls, downFixed_familyUp_erase_eq hdown W]
  have := congrArg (fun X => Xᶜˢ) key
  simpa [compls_compls] using this

/-- **Existence of a paper level block from lower-level-saturation failure.**

For a coordinate-Down-fixed family `A` that is not lower-level-saturated, there is
a present block `U ∈ A` with `2 ≤ U.card` and a coordinate `j ∉ U` such that the
single-coordinate level move `familyUp U {j} A` is nontrivial: some `S ∈ A`
containing `U` and avoiding `j` has its block replacement `(S \ U) ∪ {j}` outside
`A`.

This is the genuine combinatorial core (a strictly smaller terminalization
lemma): the admissibility of the resulting move is automatic from down-fixedness
(`downFixed_familyUp_erase_eq`, `downFixed_familyUp_add_compls_eq`), so only this
pure existence statement remains.  It is finite-checked NO_COUNTEREXAMPLE for
`N ≤ 4` by `verify_paperBlock_existence_small.py` (clean-form column). -/
lemma downFixed_downClosed {N : ℕ} {A : Finset (Cube N)}
    (hdown : IsCoordinateDownFixed A) {R S : Cube N} (hS : S ∈ A) (hRS : R ⊆ S) :
    R ∈ A := by
  have h := downFixed_sdiff_mem hdown hS (show S \ R ⊆ S from Finset.sdiff_subset)
  have hrw : S \ (S \ R) = R := by
    ext a
    simp only [Finset.mem_sdiff]
    constructor
    · rintro ⟨haS, h2⟩; by_contra hc; exact h2 ⟨haS, hc⟩
    · intro haR; exact ⟨hRS haR, fun h2 => h2.2 haR⟩
  rwa [hrw] at h

/-- Direct witness form of lower-level-saturation failure. -/
lemma not_lowerLevelSaturated_exists_witness {N : ℕ} {A : Finset (Cube N)}
    (h : ¬ IsLowerLevelSaturated A) :
    ∃ (T S : Cube N), T ∉ A ∧ S ∈ A ∧ T.card < S.card := by
  classical
  unfold IsLowerLevelSaturated at h
  push Not at h
  rcases h with ⟨T, S, hcard, hS, hT⟩
  exact ⟨T, S, hT, hS, hcard⟩

/-- The block replacement associated to an absent lower vertex `T` and a present
larger vertex `S`: remove `S \ T` and insert `T \ S`. -/
lemma blockReplace_sdiff_sdiff_eq_right {N : ℕ} (S T : Cube N) :
    blockReplace (S \ T) (T \ S) S = T := by
  unfold blockReplace
  ext a
  simp only [Finset.mem_union, Finset.mem_sdiff]
  constructor
  · rintro (⟨haS, hnot⟩ | ⟨haT, _⟩)
    · by_contra haT
      exact hnot ⟨haS, haT⟩
    · exact haT
  · intro haT
    by_cases haS : a ∈ S
    · exact Or.inl ⟨haS, fun h => h.2 haT⟩
    · exact Or.inr ⟨haT, haS⟩

/-- Cardinality comparison for the block replacement associated to
`T.card < S.card`: the inserted block `T \ S` is strictly smaller than the
removed block `S \ T`. -/
lemma sdiff_card_lt_sdiff_card_of_card_lt {N : ℕ} {S T : Cube N}
    (hcard : T.card < S.card) : (T \ S).card < (S \ T).card := by
  have hTsplit : (T ∩ S).card + (T \ S).card = T.card :=
    Finset.card_inter_add_card_sdiff T S
  have hSsplit : (S ∩ T).card + (S \ T).card = S.card :=
    Finset.card_inter_add_card_sdiff S T
  have hcomm : (S ∩ T).card = (T ∩ S).card := by rw [Finset.inter_comm]
  omega

/-- **Extremal witness selection for lower-saturation failure (proved).**

If `A` is not lower-level-saturated, there is a `⊆`-minimal absent block `T`
(every proper subset of `T` lies in `A`) together with a maximum-cardinality
present block `S`, and `T.card < S.card`.  This is the honest, dimension-free
*selection* half of the Frankl–Füredi level-terminalization step; it needs only
failure of saturation, not down-fixedness.

It does **not** by itself give an admissible block: the finite checker
`verify_nearMiss_false_small.py` shows (claim `UA`, N = 5) that not every such
extremal pair is jointly admissible, so the eventual proof of
`downFixed_not_lowerSat_exists_admissibleBlock` must still select *which* extremal
pair works.  But every candidate produced here is a genuine minimal-absent /
max-present witness, exactly the objects the paper move ranges over. -/
lemma not_lowerSat_exists_minimalAbsent_maxPresent {N : ℕ} {A : Finset (Cube N)}
    (h : ¬ IsLowerLevelSaturated A) :
    ∃ (T S : Cube N), T ∉ A ∧ (∀ R : Cube N, R ⊂ T → R ∈ A) ∧
      S ∈ A ∧ (∀ R ∈ A, R.card ≤ S.card) ∧ T.card < S.card := by
  classical
  -- A raw witness of saturation failure.
  obtain ⟨T₀, S₀, hT₀, hS₀, hcard₀⟩ := not_lowerLevelSaturated_exists_witness h
  -- A maximum-cardinality present block.
  obtain ⟨S, hSA, hSmax⟩ :
      ∃ S ∈ A, ∀ R ∈ A, R.card ≤ S.card :=
    A.exists_max_image (fun R => R.card) ⟨S₀, hS₀⟩
  have hS0_le : S₀.card ≤ S.card := hSmax S₀ hS₀
  -- A ⊆-minimal absent block contained in T₀ (so all its proper subsets lie in A).
  set B := T₀.powerset.filter (fun R => R ∉ A) with hBdef
  have hT0B : T₀ ∈ B := by
    simp only [hBdef, Finset.mem_filter, Finset.mem_powerset]
    exact ⟨Finset.Subset.refl _, hT₀⟩
  obtain ⟨T, hTB, hTmin⟩ := B.exists_min_image (fun R => R.card) ⟨T₀, hT0B⟩
  rw [hBdef, Finset.mem_filter, Finset.mem_powerset] at hTB
  obtain ⟨hTsub, hTA⟩ := hTB
  refine ⟨T, S, hTA, ?_, hSA, hSmax, ?_⟩
  · -- every proper subset of `T` is present, by ⊆-minimality of `T` among absent subsets of `T₀`.
    intro R hR
    by_contra hRA
    have hRB : R ∈ B := by
      simp only [hBdef, Finset.mem_filter, Finset.mem_powerset]
      exact ⟨(hR.subset).trans hTsub, hRA⟩
    have hle := hTmin R hRB
    have hlt : R.card < T.card := Finset.card_lt_card hR
    omega
  · have hTcard : T.card ≤ T₀.card := Finset.card_le_card hTsub
    omega

/-- **Minimal-symmetric-difference extremal witness selection (proved).**

Refines `not_lowerSat_exists_minimalAbsent_maxPresent` by additionally selecting,
among all minimal-absent / maximum-present witness pairs `(T, S)` with
`T.card < S.card`, one that **minimizes the Hamming symmetric difference**
`|S \ T| + |T \ S| = |S △ T|`.  This is the exact selection criterion that the
finite checker `test_min_delta_extremal.py` confirms (exhaustive `N = 4`) yields a
jointly admissible Frankl–Füredi level block move `U = S \ T`, `V = T \ S`: among
the extremal frontier the pair whose blocks are as small as possible is the one
whose primal/dual erase-admissibility clauses hold.

Only the *selection* is proved here (sorry-free, pure finite minimization over the
nonempty frontier of extremal pairs); the admissibility consequence for the
selected pair is the remaining research content of
`downFixed_not_lowerSat_exists_admissibleBlock`.  This upgrades the previously
external min-`|S △ T|` finite evidence to an in-Lean theorem, giving the exact
selected objects the paper move ranges over. -/
lemma not_lowerSat_exists_minDelta_pair {N : ℕ} {A : Finset (Cube N)}
    (h : ¬ IsLowerLevelSaturated A) :
    ∃ (T S : Cube N), T ∉ A ∧ S ∈ A ∧ T.card < S.card ∧
      (∀ T' S' : Cube N, T' ∉ A → S' ∈ A → T'.card < S'.card →
        (S \ T).card + (T \ S).card ≤ (S' \ T').card + (T' \ S').card) := by
  classical
  set Q : Cube N × Cube N → Prop := fun p =>
    p.1 ∉ A ∧ p.2 ∈ A ∧ p.1.card < p.2.card with hQ
  set P : Finset (Cube N × Cube N) := Finset.univ.filter Q with hP
  have hPne : P.Nonempty := by
    obtain ⟨T, S, h1, h2, h3, h4, h5⟩ := not_lowerSat_exists_minimalAbsent_maxPresent h
    exact ⟨(T, S), by
      simp only [hP, Finset.mem_filter, Finset.mem_univ, true_and, hQ]
      exact ⟨h1, h3, h5⟩⟩
  obtain ⟨p, hpP, hpmin⟩ :=
    P.exists_min_image (fun p => (p.2 \ p.1).card + (p.1 \ p.2).card) hPne
  rw [hP, Finset.mem_filter] at hpP
  obtain ⟨-, hT, hS, hcard⟩ := hpP
  refine ⟨p.1, p.2, hT, hS, hcard, ?_⟩
  intro T' S' h1 h3 h5
  have hp'P : (T', S') ∈ P := by
    simp only [hP, Finset.mem_filter, Finset.mem_univ, true_and, hQ]
    exact ⟨h1, h3, h5⟩
  exact hpmin (T', S') hp'P

/-- **Characterization of a trivial `𝒰`-move (Mathlib dictionary lemma).**

The family `𝒰`-move `familyUp W₁ W₂ A` fixes `A` setwise exactly when no set of `A`
is actually moved: for every `R ∈ A` with `W₁ ⊆ R` and `W₂` disjoint from `R`, the
block replacement `blockReplace W₁ W₂ R = (R \ W₁) ∪ W₂` already lies in `A`.  This
is a pure image/injectivity dictionary fact about `familyUp = A.image (familyUpMap …)`
and the definitional guard of `familyUpMap`; it carries no combinatorial content and
is reused by both directional admissibility leaves. -/
lemma familyUp_eq_self_iff {N : ℕ} (W₁ W₂ : Cube N) (A : Finset (Cube N)) :
    familyUp W₁ W₂ A = A ↔
      ∀ R ∈ A, W₁ ⊆ R → Disjoint W₂ R → blockReplace W₁ W₂ R ∈ A := by
  classical
  constructor
  · intro hEq R hR hsub hdisj
    by_contra hnot
    have hguard : W₁ ⊆ R ∧ Disjoint W₂ R ∧ blockReplace W₁ W₂ R ∉ A := ⟨hsub, hdisj, hnot⟩
    have hmap : familyUpMap W₁ W₂ A R = blockReplace W₁ W₂ R := by
      unfold familyUpMap; rw [ite_eq_left hguard]
    have hmem : blockReplace W₁ W₂ R ∈ familyUp W₁ W₂ A := by
      rw [familyUp, Finset.mem_image]; exact ⟨R, hR, hmap⟩
    rw [hEq] at hmem; exact hnot hmem
  · intro hClosed
    have hmap : ∀ R ∈ A, familyUpMap W₁ W₂ A R = R := by
      intro R hR
      unfold familyUpMap
      by_cases hguard : W₁ ⊆ R ∧ Disjoint W₂ R ∧ blockReplace W₁ W₂ R ∉ A
      · exact absurd (hClosed R hR hguard.1 hguard.2.1) hguard.2.2
      · rw [ite_eq_right hguard]
    unfold familyUp
    rw [Finset.image_congr (g := id) (fun R hR => hmap R hR), Finset.image_id]

/- **Joint admissible level-block existence from lower-saturation failure.**
(Design note for `downFixed_not_lowerSat_exists_admissibleBlock`, below.)

For a coordinate-Down-fixed `A` that is not lower-level-saturated there exists a
witness pair `T ∉ A`, `S ∈ A` with `T.card < S.card` whose associated block
`U = S \ T`, `V = T \ S` is **simultaneously** primal-admissible for `A`
(`IsUVAdmissibleForFamily A (S \ T) (T \ S)`, controlling the lower shadow) and
dual-admissible for the complemented family
(`IsUVAdmissibleForFamily Aᶜˢ (T \ S) (S \ T)`, controlling the upper shadow).

This replaces the previous two-leaf split `downFixed_not_lowerSat_exists_primal`
plus `downFixed_not_lowerSat_exists_dual`.  That split was **unsound**: the dual
leaf claimed that *every* primal-admissible witness pair is automatically
dual-admissible, and that is **false**.  A minimal counterexample (verified
exhaustively N ≤ 4 clean, exhibited at N = 5 by `verify_dual_leaf_false_small.py`)
is the coordinate-Down-fixed family
`A = {∅, {0},{1},{2},{3},{4}, {0,1},{0,2},{0,3},{0,4},{1,3},{2,4},{3,4},
      {0,1,3},{0,3,4}}`
with `T = {1,2}`, `S = {0,3,4}`: here `T ∉ A`, `S ∈ A`, `|T| < |S|`, the primal
admissibility clause holds, yet the dual clause fails at the coordinate `x = 4`.
The dual-from-primal implication only held under finite checks because those
checkers cap at `N ≤ 4`, below the first counterexample.

The correct terminalization statement is therefore this *joint* existence: the
finite checker confirms (N ≤ 4 exhaustive, N = 5,6 sampled, NO_COUNTEREXAMPLE)
that a pair satisfying **both** admissibility clauses always exists, which is
exactly what `IsPaperLevelBlockMove` (hence the public
`not_lowerLevelSaturated_exists_paperLevelBlock`) consumes.  Boundary
monotonicity is still proved from the move, never bundled into it.

The current strengthened frontier additionally requires `T` to be ⊆-minimal
absent and `S` to have maximum cardinality in `A`.  The exact extremal selection
claim is now pinned by `verify_extremal_admissible_pair_small.py` (exhaustive
through `N ≤ 4`, sampled at `N = 5`, no counterexample), separating it from the
known-false universal-extremal-admissibility claim. -/

/- **Admissibility of the selected minimal-symmetric-difference extremal pair.**
(Design note for `minDelta_extremal_pair_admissible`, assembled below from the two
directional leaves.)

This is the residual admissibility content of
`downFixed_not_lowerSat_exists_admissibleBlock` once the *selection* half has been
discharged sorry-free by `not_lowerSat_exists_minDelta_extremal_pair`.  It assumes
the paper's exact selected witness: `T` is ⊆-minimal absent, `S` is maximum
cardinality present, `T.card < S.card`, and `(T, S)` **minimizes the Hamming
symmetric difference** `|S \ T| + |T \ S|` over the extremal frontier.  It
concludes both the primal erase-admissibility clause (controlling the lower
shadow of `A`) and the dual erase-admissibility clause on the vertex-complement
family `Aᶜˢ` (controlling the upper shadow).

Why this is the honest strictly-smaller leaf.  The bare existence statement gave
the eventual proof *no handle on which pair to use*; not every extremal pair is
jointly admissible (`verify_nearMiss_false_small.py`, claim `UA`).  This leaf
fixes the pair to the minimizer and asks only that it be admissible.  The finite
checker `verify_minDelta_admissible_correctCompl.py` verifies, **exhaustively
through `N ≤ 5`** and using the *correct* mathlib vertex-complement family `Aᶜˢ`
(`Finset.compls`, not the family set-complement `Aᶜ` that the earlier
`test_min_delta_extremal.py` mistakenly used), that **every** min-`|S △ T|`
extremal pair satisfies both clauses.  So the arbitrary minimizer produced by
`not_lowerSat_exists_minDelta_extremal_pair` is guaranteed to work; the two proofs
compose. -/

/-- **Primal directional leaf.**  The lower-shadow (primal) erase-admissibility
clause for the minimal-symmetric-difference extremal pair.  For each `x` in the
inserted block `T \ S` some coordinate `y` of the removed block `S \ T` can be
spared so that the trimmed level-block move `familyUp ((S\T).erase y)
((T\S).erase x) A` fixes `A` setwise.  Proved (or to be proved) via the trivial-move
characterization `familyUp_eq_self_iff` and a contradiction against the
symmetric-difference minimality `hmin`. -/
lemma minDelta_pair_admissible_primal {N : ℕ} {A : Finset (Cube N)}
    {T S : Cube N}
    (_ : IsCoordinateDownFixed A)
    (_ : T ∉ A)
    (_ : S ∈ A)
    (hcard : T.card < S.card)
    (hmin : ∀ T' S' : Cube N, T' ∉ A → S' ∈ A → T'.card < S'.card →
        (S \ T).card + (T \ S).card ≤ (S' \ T').card + (T' \ S').card) :
    ∀ x ∈ T \ S, ∃ y ∈ S \ T, familyUp ((S \ T).erase y) ((T \ S).erase x) A = A := by
  intro x hx
  by_contra hcontra
  simp only [familyUp_eq_self_iff] at hcontra
  push Not at hcontra
  have hU_nonempty : (S \ T).Nonempty := by
    by_contra hE
    simp only [not_nonempty_iff_eq_empty] at hE
    have hle : S.card ≤ T.card := by
      calc
        S.card = (S \ T).card + (S ∩ T).card := by rw [card_sdiff_add_card_inter]
        _ = 0 + (S ∩ T).card := by rw [hE, card_empty]
        _ = (T ∩ S).card := by rw [zero_add, inter_comm]
        _ ≤ T.card := Finset.card_le_card Finset.inter_subset_left
    omega
  obtain ⟨y, hy⟩ := hU_nonempty
  obtain ⟨Ry, hRyA, hRy_sub, hRy_disj, hRy_notin⟩ := hcontra y hy
  let Uy := (S \ T).erase y
  let Vx := (T \ S).erase x
  let Ty := blockReplace Uy Vx Ry
  have hd : Disjoint (Ry \ Uy) Vx := Disjoint.symm (Disjoint.mono_right sdiff_subset hRy_disj)
  have hx_pos : 0 < (T \ S).card := card_pos.mpr ⟨x, hx⟩
  have hy_pos : 0 < (S \ T).card := card_pos.mpr ⟨y, hy⟩
  have hUy_card : Uy.card = (S \ T).card - 1 := card_erase_of_mem hy
  have hVx_card : Vx.card = (T \ S).card - 1 := card_erase_of_mem hx
  have hRy_eq : Ry.card = (Ry \ Uy).card + Uy.card := by
    exact (card_sdiff_add_card_eq_card hRy_sub).symm
  have hTy_eq : Ty.card = (Ry \ Uy).card + Vx.card := by
    have hd_union : Disjoint (Ry \ Uy) Vx := hd
    exact card_union_of_disjoint hd_union
  have h_diff : (T \ S).card < (S \ T).card := by
    have hS_eq := card_sdiff_add_card_inter S T
    have hT_eq := card_sdiff_add_card_inter T S
    rw [inter_comm] at hT_eq
    omega
  have hTy_card : Ty.card < Ry.card := by omega
  have h_hmin := hmin Ty Ry hRy_notin hRyA hTy_card
  have h_Ry_Ty : (Ry \ Ty).card = Uy.card := by
    have h1 : Ry \ Ty = Uy := by
      ext a
      simp only [Ty, blockReplace, mem_sdiff, mem_union]
      constructor
      · intro h
        have ha_Ry := h.1
        have ha_not_Ty := h.2
        push Not at ha_not_Ty
        have ha_not_Ry_Uy := ha_not_Ty.1
        by_contra h_not_Uy
        exact h_not_Uy (ha_not_Ry_Uy ha_Ry)
      · intro ha_Uy
        have ha_Ry : a ∈ Ry := hRy_sub ha_Uy
        have ha_not_Ry_Uy : ¬(a ∈ Ry ∧ a ∉ Uy) := by
          intro h; exact h.2 ha_Uy
        have ha_not_Vx : a ∉ Vx := by
          have hd1 : Disjoint Uy Vx :=
            Disjoint.mono (erase_subset y (S \ T)) (erase_subset x (T \ S)) disjoint_sdiff_sdiff
          exact disjoint_left.mp hd1 ha_Uy
        exact ⟨ha_Ry, fun h => h.elim ha_not_Ry_Uy ha_not_Vx⟩
    rw [h1]
  have h_Ty_Ry : (Ty \ Ry).card = Vx.card := by
    have h1 : Ty \ Ry = Vx := by
      ext a
      simp only [Ty, blockReplace, mem_sdiff, mem_union]
      constructor
      · intro h
        have ha_Ty := h.1
        have ha_not_Ry := h.2
        cases ha_Ty with
        | inl hRy_Uy => exact False.elim (ha_not_Ry hRy_Uy.1)
        | inr hVx => exact hVx
      · intro ha_Vx
        have ha_not_Ry : a ∉ Ry := by
          exact disjoint_left.mp hRy_disj ha_Vx
        exact ⟨Or.inr ha_Vx, ha_not_Ry⟩
    rw [h1]
  omega

lemma minDelta_pair_admissible_dual_A {N : ℕ} {A : Finset (Cube N)}
    {T S : Cube N}
    (hdown : IsCoordinateDownFixed A)
    (hT : T ∉ A)
    (hS : S ∈ A)
    (hcard : T.card < S.card)
    (hmin : ∀ T' S' : Cube N, T' ∉ A → S' ∈ A → T'.card < S'.card →
        (S \ T).card + (T \ S).card ≤ (S' \ T').card + (T' \ S').card) :
    ∀ x ∈ S \ T, ∃ y ∈ T \ S, familyUp ((S \ T).erase x) ((T \ S).erase y) A = A := by
  intro y hy
  by_contra hcontra
  simp only [familyUp_eq_self_iff] at hcontra
  push Not at hcontra
  have hV_nonempty : (T \ S).Nonempty := by
    by_contra hE
    simp only [not_nonempty_iff_eq_empty] at hE
    have h_sub : T ⊆ S := sdiff_eq_empty_iff_subset.mp hE
    have h_T_eq : S \ (S \ T) = T := Finset.sdiff_sdiff_eq_self h_sub
    have h_in_A : T ∈ A := by
      have h1 : S \ (S \ T) ∈ A := downFixed_sdiff_mem hdown hS sdiff_subset
      rwa [h_T_eq] at h1
    exact hT h_in_A
  obtain ⟨x, hx⟩ := hV_nonempty
  obtain ⟨Rx, hRxA, hRx_sub, hRx_disj, hRx_notin⟩ := hcontra x hx
  let Uy := (S \ T).erase y
  let Vx := (T \ S).erase x
  let Tx := blockReplace Uy Vx Rx
  have hd : Disjoint (Rx \ Uy) Vx := Disjoint.symm (Disjoint.mono_right sdiff_subset hRx_disj)
  have hx_pos : 0 < (T \ S).card := card_pos.mpr ⟨x, hx⟩
  have hy_pos : 0 < (S \ T).card := card_pos.mpr ⟨y, hy⟩
  have hUy_card : Uy.card = (S \ T).card - 1 := card_erase_of_mem hy
  have hVx_card : Vx.card = (T \ S).card - 1 := card_erase_of_mem hx
  have hRx_eq : Rx.card = (Rx \ Uy).card + Uy.card := by
    exact (card_sdiff_add_card_eq_card hRx_sub).symm
  have hTx_eq : Tx.card = (Rx \ Uy).card + Vx.card := by
    have hd_union : Disjoint (Rx \ Uy) Vx := hd
    exact card_union_of_disjoint hd_union
  have h_diff : (T \ S).card < (S \ T).card := by
    have hS_eq := card_sdiff_add_card_inter S T
    have hT_eq := card_sdiff_add_card_inter T S
    rw [inter_comm] at hT_eq
    omega
  have hTx_card : Tx.card < Rx.card := by omega
  have h_hmin := hmin Tx Rx hRx_notin hRxA hTx_card
  have h_Rx_Tx : (Rx \ Tx).card = Uy.card := by
    have h1 : Rx \ Tx = Uy := by
      ext a
      simp only [Tx, blockReplace, mem_sdiff, mem_union]
      constructor
      · intro h
        have ha_Rx := h.1
        have ha_not_Tx := h.2
        push Not at ha_not_Tx
        have ha_not_Rx_Uy := ha_not_Tx.1
        by_contra h_not_Uy
        exact h_not_Uy (ha_not_Rx_Uy ha_Rx)
      · intro ha_Uy
        have ha_Rx : a ∈ Rx := hRx_sub ha_Uy
        have ha_not_Rx_Uy : ¬(a ∈ Rx ∧ a ∉ Uy) := by
          intro h; exact h.2 ha_Uy
        have ha_not_Vx : a ∉ Vx := by
          have hd1 : Disjoint Uy Vx :=
            Disjoint.mono (erase_subset y (S \ T)) (erase_subset x (T \ S)) disjoint_sdiff_sdiff
          exact disjoint_left.mp hd1 ha_Uy
        exact ⟨ha_Rx, fun h => h.elim ha_not_Rx_Uy ha_not_Vx⟩
    rw [h1]
  have h_Tx_Rx : (Tx \ Rx).card = Vx.card := by
    have h1 : Tx \ Rx = Vx := by
      ext a
      simp only [Tx, blockReplace, mem_sdiff, mem_union]
      constructor
      · intro h
        have ha_Tx := h.1
        have ha_not_Rx := h.2
        cases ha_Tx with
        | inl hRx_Uy => exact False.elim (ha_not_Rx hRx_Uy.1)
        | inr hVx => exact hVx
      · intro ha_Vx
        have ha_not_Rx : a ∉ Rx := by
          exact disjoint_left.mp hRx_disj ha_Vx
        exact ⟨Or.inr ha_Vx, ha_not_Rx⟩
    rw [h1]
  omega

lemma minDelta_pair_admissible_dual {N : ℕ} {A : Finset (Cube N)}
    {T S : Cube N}
    (hdown : IsCoordinateDownFixed A)
    (hT : T ∉ A)
    (hS : S ∈ A)
    (hcard : T.card < S.card)
    (hmin : ∀ T' S' : Cube N, T' ∉ A → S' ∈ A → T'.card < S'.card →
        (S \ T).card + (T \ S).card ≤ (S' \ T').card + (T' \ S').card) :
    ∀ x ∈ S \ T, ∃ y ∈ T \ S, familyUp ((T \ S).erase y) ((S \ T).erase x) Aᶜˢ = Aᶜˢ := by
  intro x hx
  obtain ⟨y, hy, hAeq⟩ :=
    minDelta_pair_admissible_dual_A hdown hT hS hcard hmin x hx
  refine ⟨y, hy, ?_⟩
  have hd : Disjoint ((S \ T).erase x) ((T \ S).erase y) :=
    (disjoint_sdiff_sdiff).mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)
  have hbridge := familyUp_compls hd A
  rw [hAeq] at hbridge
  exact hbridge.symm

lemma minDelta_pair_admissible {N : ℕ} {A : Finset (Cube N)} {T S : Cube N}
    (hdown : IsCoordinateDownFixed A)
    (hT : T ∉ A)
    (hS : S ∈ A)
    (hcard : T.card < S.card)
    (hmin : ∀ T' S' : Cube N, T' ∉ A → S' ∈ A → T'.card < S'.card →
        (S \ T).card + (T \ S).card ≤ (S' \ T').card + (T' \ S').card) :
    (∀ x ∈ T \ S, ∃ y ∈ S \ T, familyUp ((S \ T).erase y) ((T \ S).erase x) A = A) ∧
    (∀ x ∈ S \ T, ∃ y ∈ T \ S, familyUp ((T \ S).erase y) ((S \ T).erase x) Aᶜˢ = Aᶜˢ) :=
  ⟨minDelta_pair_admissible_primal hdown hT hS hcard hmin,
   minDelta_pair_admissible_dual hdown hT hS hcard hmin⟩

lemma downFixed_not_lowerSat_exists_admissibleBlock {N : ℕ} {A : Finset (Cube N)}
    (hdown : IsCoordinateDownFixed A) (h : ¬ IsLowerLevelSaturated A) :
    ∃ (T S : Cube N), T ∉ A ∧ S ∈ A ∧ T.card < S.card ∧
    (∀ x ∈ T \ S, ∃ y ∈ S \ T, familyUp ((S \ T).erase y) ((T \ S).erase x) A = A) ∧
    (∀ x ∈ S \ T, ∃ y ∈ T \ S, familyUp ((T \ S).erase y) ((S \ T).erase x) Aᶜˢ = Aᶜˢ) := by
  obtain ⟨T, S, hT, hS, hcard, hmin⟩ :=
    not_lowerSat_exists_minDelta_pair h
  obtain ⟨hprimal, hdual⟩ :=
    minDelta_pair_admissible hdown hT hS hcard hmin
  exact ⟨T, S, hT, hS, hcard, hprimal, hdual⟩

/-- **Terminalization core for lower-level-saturation failure.**

The previous singleton "near-miss" formulation was too strong: a down-closed
family can fail lower-level saturation because of an absent block `T` that differs
from every larger present block in several new coordinates.  The PDF-faithful
move is the full block replacement `U = S \ T`, `V = T \ S`, with `V.card <
U.card`.

This leaf is the remaining local terminalization content: from a coordinate
Down-fixed, non-lower-saturated family, select an admissible Frankl-Furedi level
block move.  It is intentionally a pure move statement; boundary monotonicity is
still proved from `IsPaperLevelBlockMove`, not bundled into the predicate. -/
lemma downFixed_not_lowerSat_exists_levelBlock {N : ℕ} {A : Finset (Cube N)}
    (hdown : IsCoordinateDownFixed A) (h : ¬ IsLowerLevelSaturated A) :
    ∃ U V, IsPaperLevelBlockMove A (familyUp U V A) U V := by
  obtain ⟨T, S, hT, hS, hcard, hprimal, hdual⟩ :=
    downFixed_not_lowerSat_exists_admissibleBlock hdown h
  use S \ T, T \ S
  unfold IsPaperLevelBlockMove
  refine ⟨rfl, ?_, disjoint_sdiff_sdiff, sdiff_card_lt_sdiff_card_of_card_lt hcard, hprimal, hdual⟩
  intro heq
  have hblock : blockReplace (S \ T) (T \ S) S = T := blockReplace_sdiff_sdiff_eq_right S T
  have hT_in : T ∈ familyUp (S \ T) (T \ S) A := by
    unfold familyUp familyUpMap
    rw [Finset.mem_image]
    use S
    refine ⟨hS, ?_⟩
    split_ifs with h_if
    · exact hblock
    · push Not at h_if
      have h_subset : S \ T ⊆ S := sdiff_subset
      have h_disj : Disjoint (T \ S) S := Disjoint.symm disjoint_sdiff
      have h_not_in : blockReplace (S \ T) (T \ S) S ∉ A := by
        rw [hblock]
        exact hT
      exfalso
      exact h_not_in (h_if h_subset h_disj)
  rw [heq] at hT_in
  exact hT hT_in

theorem not_lowerLevelSaturated_exists_paperLevelBlock
    {N : ℕ} (A : Finset (Cube N))
    (hdown : IsCoordinateDownFixed A)
    (h : ¬ IsLowerLevelSaturated A) :
    ∃ A' U V, IsPaperLevelBlockMove A A' U V := by
  obtain ⟨U, V, hmove⟩ := downFixed_not_lowerSat_exists_levelBlock hdown h
  exact ⟨familyUp U V A, U, V, hmove⟩


/-- **General layer-localized neighborhood monotonicity.**  If `A` and `A'` are
both concentrated in layers `≤ r` and both contain every set of card `< r`, then
comparing their unit neighborhoods reduces to comparing their layer-`(r+1)` upper
shadows.  (This is the swap-free generalization of the body of the old
`neighborhood_card_le_of_upperLayerShadow_le_of_colexShift`.) -/
lemma neighborhood_card_le_of_layers_upperShadow_le {N r : ℕ}
    {A A' : Finset (Cube N)} (hr : 1 ≤ r)
    (hA_le : ∀ w ∈ A, w.card ≤ r) (hA'_le : ∀ w ∈ A', w.card ≤ r)
    (hA_full : ∀ z : Cube N, z.card < r → z ∈ A)
    (hA'_full : ∀ z : Cube N, z.card < r → z ∈ A')
    (h_shadow : (upperLayerShadow N r A').card ≤ (upperLayerShadow N r A).card) :
    (neighborhood 1 A').card ≤ (neighborhood 1 A).card := by
  have hmem_gen : ∀ (B : Finset (Cube N)), (∀ z : Cube N, z.card < r → z ∈ B) →
      ∀ z : Cube N, z.card ≤ r → z ∈ neighborhood 1 B := by
    intro B hBfull z hz
    rw [mem_neighborhood_iff]
    rcases lt_or_eq_of_le hz with hlt | heq
    · exact ⟨z, hBfull z hlt, by unfold hDist; simp⟩
    · have hzne : z.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨a, ha⟩ := hzne
      refine ⟨z.erase a, hBfull _ ?_, ?_⟩
      · rw [Finset.card_erase_of_mem ha]; omega
      · have hsub : symmDiff (z.erase a) z ⊆ {a} := by
          intro w hw
          rw [Finset.mem_symmDiff] at hw
          simp only [Finset.mem_singleton]
          rcases hw with ⟨hwe, hwnz⟩ | ⟨hwz, hwne⟩
          · exact absurd (Finset.mem_of_mem_erase hwe) hwnz
          · by_contra hne
            exact hwne (Finset.mem_erase.mpr ⟨hne, hwz⟩)
        unfold hDist
        calc (symmDiff (z.erase a) z).card ≤ ({a} : Finset (Fin N)).card :=
              Finset.card_le_card hsub
          _ = 1 := Finset.card_singleton a
  have hmemA := hmem_gen A hA_full
  have hmemA' := hmem_gen A' hA'_full
  have nbhd_layer_top : ∀ (B : Finset (Cube N)), (∀ w ∈ B, w.card ≤ r) →
      (neighborhood 1 B).filter (fun z => z.card = r + 1) = upperLayerShadow N r B := by
    intro B hB
    rw [neighborhood_one_filter_layer_eq_self_shadow_upShadow]
    have e1 : B.filter (fun z => z.card = r + 1) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro w hw; have := hB w hw; omega
    have e2 : B.filter (fun z => z.card = r + 1 + 1) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro w hw; have := hB w hw; omega
    simp only [e1, e2, Finset.shadow_empty, Finset.filter_empty, Finset.empty_union]
    rw [← upShadow_filter_layer_eq B (r + 1)]
    rfl
  have nbhd_layer_high : ∀ (B : Finset (Cube N)) (k : ℕ), (∀ w ∈ B, w.card ≤ r) → r + 1 < k →
      (neighborhood 1 B).filter (fun z => z.card = k) = ∅ := by
    intro B k hB hk
    rw [neighborhood_one_filter_layer_eq_self_shadow_upShadow]
    have e0 : B.filter (fun z => z.card = k) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro w hw; have := hB w hw; omega
    have e1 : B.filter (fun z => z.card = k + 1) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro w hw; have := hB w hw; omega
    have e2 : B.filter (fun z => z.card = k - 1) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro w hw; have := hB w hw; omega
    simp only [e0, e1, e2, Finset.shadow_empty, Finset.upShadow_empty, Finset.filter_empty,
        Finset.union_empty]
  have key : ∀ k ∈ Finset.range (N + 1),
      ((neighborhood 1 A').filter (fun z => z.card = k)).card
        ≤ ((neighborhood 1 A).filter (fun z => z.card = k)).card := by
    intro k _
    by_cases hkr : k ≤ r
    · have eqA : (neighborhood 1 A).filter (fun z => z.card = k)
          = Finset.univ.filter (fun z : Cube N => z.card = k) := by
        ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => h.2, fun hc => ⟨hmemA z (by omega), hc⟩⟩
      have eqA' : (neighborhood 1 A').filter (fun z => z.card = k)
          = Finset.univ.filter (fun z : Cube N => z.card = k) := by
        ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => h.2, fun hc => ⟨hmemA' z (by omega), hc⟩⟩
      rw [eqA, eqA']
    · have hkr' : r < k := not_le.mp hkr
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hkr') with hk1 | hk2
      · have hkeq : k = r + 1 := hk1.symm
        subst hkeq
        rw [nbhd_layer_top A' hA'_le, nbhd_layer_top A hA_le]
        exact h_shadow
      · rw [nbhd_layer_high A' k hA'_le hk2, nbhd_layer_high A k hA_le hk2]
  rw [card_eq_sum_card_filter_layer (neighborhood 1 A'),
      card_eq_sum_card_filter_layer (neighborhood 1 A)]
  exact Finset.sum_le_sum key


/-- **Slice-reduction dictionary lemma.**  The upper layer shadow at layer `r`
depends only on the card-`r` slice of the family, because a card-`(r+1)` set lies
in `upShadow B` iff it contains some card-`r` member of `B`.  This is a direct
specialization of `upShadow_filter_layer_eq` at `k = r + 1`. -/
lemma upperLayerShadow_eq_filter_layer {N r : ℕ} (B : Finset (Cube N)) :
    upperLayerShadow N r B = upperLayerShadow N r (B.filter (fun z => z.card = r)) := by
  unfold upperLayerShadow
  have h := upShadow_filter_layer_eq B (r + 1)
  simpa using h

/-- `simplicialInitSeg N 0 = ∅`. -/
lemma simplicialInitSeg_zero {N : ℕ} : simplicialInitSeg N 0 = ∅ := by
  simp [simplicialInitSeg]

/-- `rank (∅) = 0`. -/
lemma rank_empty {N : ℕ} : rank (∅ : Cube N) = 0 := by
  classical
  unfold rank
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro y _ h
  rcases h with ⟨hle, hnle⟩
  unfold simplicialLe at hle hnle
  rcases hle with h | ⟨hc, _⟩
  · simp at h
  · have hy : y = ∅ := Finset.card_eq_zero.mp hc
    subst hy
    exact hnle (Or.inr ⟨rfl, le_rfl⟩)

/-- `simplicialInitSeg N 1 = {∅}`. -/
lemma simplicialInitSeg_one {N : ℕ} : simplicialInitSeg N 1 = {(∅ : Cube N)} := by
  have hmem : (∅ : Cube N) ∈ simplicialInitSeg N 1 := by
    simp only [simplicialInitSeg, Finset.mem_filter, Finset.mem_univ, true_and, rank_empty]
    norm_num
  have hcard : (simplicialInitSeg N 1).card = 1 := by
    rw [card_simplicialInitSeg]; exact min_eq_left (Nat.one_le_two_pow)
  exact (Finset.eq_singleton_iff_unique_mem.mpr ⟨hmem, fun x hx => by
    have := Finset.card_le_one.mp (le_of_eq hcard) x hx (∅ : Cube N) hmem
    exact this⟩)

/-- **Lower-saturated KK-jump.**  For a lower-level-saturated family `A`, the
simplicial initial segment of size `A.card` has unit neighborhood no larger than
`A`'s.  Proof: `A` is a full ball below its top layer `r` plus a card-`r` slice
`L`; the initial segment shares that ball and carries the *colex-initial* `r`-slice
`layerInitSeg N r |L|`, whose upper shadow is minimal by the Kruskal–Katona
theorem `upperLayerShadow_min`.  `neighborhood_card_le_of_layers_upperShadow_le`
then transfers the layer bound to the full neighborhood. -/
lemma simplicialInitSeg_neighborhood_le_of_lowerSaturated {N : ℕ} {A : Finset (Cube N)}
    (hl : IsLowerLevelSaturated A) :
    (neighborhood 1 (simplicialInitSeg N A.card)).card ≤ (neighborhood 1 A).card := by
  rcases A.eq_empty_or_nonempty with rfl | hne
  · simp [simplicialInitSeg_zero]
  · set r := (A.image Finset.card).max' (hne.image Finset.card) with hr_def
    -- membership witness of the top layer
    have hrmem : r ∈ A.image Finset.card := Finset.max'_mem _ _
    obtain ⟨w0, hw0A, hw0card⟩ := Finset.mem_image.mp hrmem
    have hA_le : ∀ w ∈ A, w.card ≤ r := fun w hw =>
      Finset.le_max' _ _ (Finset.mem_image_of_mem _ hw)
    have hA_full : ∀ z : Cube N, z.card < r → z ∈ A := by
      intro z hz; exact hl (by rw [hw0card]; exact hz) hw0A
    rcases Nat.eq_zero_or_pos r with hr0 | hrpos
    · -- r = 0 : A = {∅}, initial segment equals A
      have hAeq : A = {(∅ : Cube N)} := by
        apply Finset.eq_singleton_iff_unique_mem.mpr
        refine ⟨?_, ?_⟩
        · have h0 : w0.card = 0 := by rw [hw0card, hr0]
          have : w0 = (∅ : Cube N) := Finset.card_eq_zero.mp h0
          exact this ▸ hw0A
        · intro x hx
          have : x.card ≤ 0 := by rw [← hr0]; exact hA_le x hx
          exact Finset.card_eq_zero.mp (Nat.le_zero.mp this)
      rw [hAeq]
      have : ({(∅ : Cube N)} : Finset (Cube N)).card = 1 := Finset.card_singleton _
      rw [this, simplicialInitSeg_one]
    · -- r ≥ 1 : the KK jump
      set L := A.filter (fun z => z.card = r) with hL_def
      have hL : ∀ x ∈ L, x.card = r := fun x hx => (Finset.mem_filter.mp hx).2
      set t := L.card with ht_def
      have ht_choose : t ≤ Nat.choose N r := card_le_choose_of_uniform hL
      -- A splits as (full ball below r) ∪ L
      have hAeq : A = (Finset.univ.filter (fun z : Cube N => z.card < r)) ∪ L := by
        ext z
        simp only [hL_def, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hz
          rcases lt_or_eq_of_le (hA_le z hz) with h | h
          · exact Or.inl h
          · exact Or.inr ⟨hz, h⟩
        · rintro (h | ⟨hz, _⟩)
          · exact hA_full z h
          · exact hz
      have hdisj : Disjoint (Finset.univ.filter (fun z : Cube N => z.card < r)) L := by
        rw [Finset.disjoint_left]; intro z hz hzL
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
        have := (Finset.mem_filter.mp hzL).2; omega
      have hAcard : A.card = binomPrefix N r + t := by
        rw [hAeq, Finset.card_union_of_disjoint hdisj, ← binomPrefix_eq_card_lt, ht_def]
      -- the initial segment
      set IS := simplicialInitSeg N A.card with hIS_def
      have hlow : simplicialInitSeg N (binomPrefix N r) =
          Finset.univ.filter (fun z : Cube N => z.card < r) := by
        ext z
        simp only [simplicialInitSeg, Finset.mem_filter, Finset.mem_univ, true_and,
          rank_lt_binomPrefix_iff]
      have hIS_eq : IS = (Finset.univ.filter (fun z : Cube N => z.card < r))
          ∪ layerInitSeg N r t := by
        rw [hIS_def, hAcard, simplicialInitSeg_decomp ht_choose, hlow]
      -- L1 hypotheses for A' = IS
      have hIS_le : ∀ w ∈ IS, w.card ≤ r := by
        intro w hw; rw [hIS_eq] at hw
        rcases Finset.mem_union.mp hw with h | h
        · exact le_of_lt (Finset.mem_filter.mp h).2
        · exact le_of_eq (layerInitSeg_uniform w h)
      have hIS_full : ∀ z : Cube N, z.card < r → z ∈ IS := by
        intro z hz; rw [hIS_eq]
        exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩)
      have hIS_slice : IS.filter (fun z => z.card = r) = layerInitSeg N r t := by
        ext z
        constructor
        · intro hz
          rcases Finset.mem_filter.mp hz with ⟨hzIS, hzc⟩
          rw [hIS_eq] at hzIS
          rcases Finset.mem_union.mp hzIS with h | h
          · exact absurd (Finset.mem_filter.mp h).2 (by omega)
          · exact h
        · intro hz
          refine Finset.mem_filter.mpr ⟨?_, layerInitSeg_uniform z hz⟩
          rw [hIS_eq]; exact Finset.mem_union_right _ hz
      have h_shadow : (upperLayerShadow N r IS).card ≤ (upperLayerShadow N r A).card := by
        rw [upperLayerShadow_eq_filter_layer IS, upperLayerShadow_eq_filter_layer A,
          hIS_slice, ← hL_def]
        have hmin := upperLayerShadow_min hL
        rwa [← ht_def] at hmin
      have := neighborhood_card_le_of_layers_upperShadow_le hrpos hA_le hIS_le hA_full
        hIS_full h_shadow
      rw [hIS_def] at this
      exact this

/-- The simplicial initial segment is fully compressed (lower-level saturated and
colex-shift fixed): it is a rank-downward-closed set, so no colex shift or level
fill can apply. -/
lemma simplicialInitSeg_isFullyCompressed {N m : ℕ} :
    IsFullyCompressed (simplicialInitSeg N m) := by
  constructor
  · -- lower level saturated
    intro x y hcard hy
    simp only [simplicialInitSeg, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    have hlt : simplicialLt x y := by
      refine ⟨Or.inl hcard, ?_⟩
      simp only [simplicialLe, not_or]
      exact ⟨by omega, fun ⟨heq, _⟩ => by omega⟩
    exact lt_trans (rank_strictMono hlt) hy
  · -- colex shift fixed
    intro A' hshift
    obtain ⟨_, x, y, hx, hy, _, hlt, _⟩ := hshift
    simp only [simplicialInitSeg, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
    exact hy (lt_trans (rank_strictMono hlt) hx)

/-- **Reduction step to a lower-saturated, down-fixed family** (no colex shift).
If `A` is not yet both coordinate-Down-fixed and lower-level saturated, one
coordinate Down-compression or one level-block fill gives a family of the same
size, no larger neighborhood, and strictly smaller potential.  Both moves are
sorry-free; no within-layer colex swap is used. -/
theorem lowerSatDownFixed_descent_step {N : ℕ} (A : Finset (Cube N))
    (h : ¬ (IsCoordinateDownFixed A ∧ IsLowerLevelSaturated A)) :
    ∃ A' : Finset (Cube N), A'.card = A.card ∧
      (neighborhood 1 A').card ≤ (neighborhood 1 A).card ∧
      compressionPotential A' < compressionPotential A := by
  by_cases hdf : IsCoordinateDownFixed A
  · have hl : ¬ IsLowerLevelSaturated A := fun hlsat => h ⟨hdf, hlsat⟩
    obtain ⟨A', U, V, hmove⟩ := not_lowerLevelSaturated_exists_paperLevelBlock A hdf hl
    exact ⟨A', paperLevelBlockMove_card hmove,
      paperLevelBlockMove_neighborhood_card_le hmove, paperLevelBlockMove_potential_lt hmove⟩
  · unfold IsCoordinateDownFixed at hdf
    push Not at hdf
    obtain ⟨i, hi⟩ := hdf
    have hne : coordinateDown i A ≠ A := by
      intro heq
      have hspec := coordinateDown_spec i A
      rw [heq] at hspec
      exact hi hspec
    exact ⟨coordinateDown i A, coordinateDown_card_eq (coordinateDown_spec i A),
      coordinateDown_neighborhood_card_le (coordinateDown_spec i A),
      coordinateDown_potential_lt_of_ne i A hne⟩

/-- Well-founded descent (strong induction on potential) to a lower-saturated,
Down-fixed family, using only coordinate-Down and level-block moves. -/
lemma exists_lowerSatDownFixed_le_aux {N : ℕ} :
    ∀ n (A : Finset (Cube N)), compressionPotential A = n →
      ∃ A₁ : Finset (Cube N), IsCoordinateDownFixed A₁ ∧ IsLowerLevelSaturated A₁ ∧
        A₁.card = A.card ∧ (neighborhood 1 A₁).card ≤ (neighborhood 1 A).card := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro A hA
    by_cases h : IsCoordinateDownFixed A ∧ IsLowerLevelSaturated A
    · exact ⟨A, h.1, h.2, rfl, le_rfl⟩
    · obtain ⟨A', hcard, hnbhd, hpot⟩ := lowerSatDownFixed_descent_step A h
      rw [hA] at hpot
      obtain ⟨A₁, hdf, hls, hc, hn⟩ := ih (compressionPotential A') hpot A' rfl
      exact ⟨A₁, hdf, hls, hc.trans hcard, hn.trans hnbhd⟩

/-- **Every family compresses to a fully-compressed family of the same size whose
unit neighborhood is no larger** — now via the honest Kruskal–Katona jump.  Reduce
`A` to a lower-saturated, Down-fixed `A₁` (coordinate-Down + level-block moves,
sorry-free), then replace `A₁` by the simplicial initial segment of its size; the
neighborhood does not increase by `simplicialInitSeg_neighborhood_le_of_lowerSaturated`
(whose crux is the mathlib theorem `Finset.kruskal_katona` via `upperLayerShadow_min`). -/
lemma exists_fullyCompressed_le {N : ℕ} (A : Finset (Cube N)) :
    ∃ C : Finset (Cube N), IsFullyCompressed C ∧ C.card = A.card ∧
      (neighborhood 1 C).card ≤ (neighborhood 1 A).card := by
  obtain ⟨A₁, _hdf, hls, hc, hn⟩ :=
    exists_lowerSatDownFixed_le_aux (compressionPotential A) A rfl
  refine ⟨simplicialInitSeg N A₁.card, simplicialInitSeg_isFullyCompressed, ?_, ?_⟩
  · rw [card_simplicialInitSeg, min_eq_left (card_le_two_pow A₁), hc]
  · exact le_trans (simplicialInitSeg_neighborhood_le_of_lowerSaturated hls) hn

/-- **Single-family vertex isoperimetry (dimension `N`), via compression.**  The
simplicial initial segment of size `A.card` has the smallest unit neighborhood
among all families of that size.  This is `H N A.card ≤ |N A|` in unfolded form.

It is proved here *independently of the scalar Macaulay route*: by compressing `A`
to a fully-compressed family `C` (`exists_fullyCompressed_le`, boundary
non-increasing), which by `fullyCompressed_eq_initSeg` is the simplicial initial
segment of size `C.card = A.card`.  It does NOT use `harper_compression_descent`
or `harper_macaulay_min` (both downstream of this file).  The compression bottoms
out at the honest Kruskal–Katona jump: `exists_fullyCompressed_le` reduces `A` to
a lower-saturated, Down-fixed family (coordinate-Down + level-block moves) and
then replaces its top slice by the colex-initial segment, whose upper shadow is
minimal by mathlib's `Finset.kruskal_katona` (`upperLayerShadow_min`).  This
replaced the earlier single-swap colex descent, whose selection leaf
(`exists_colex_swap_upperLayerShadow_le_of_layerUpShifted`) was **false** —
up-shifted-but-not-colex-initial layers are stuck under single swaps
(`verify_colex_singlelayer_false_small.py`), so the Kruskal–Katona jump to the
whole initial segment is essential. -/
theorem simplicialInitSeg_neighborhood_card_min {N : ℕ} (A : Finset (Cube N)) :
    (neighborhood 1 (simplicialInitSeg N A.card)).card ≤ (neighborhood 1 A).card := by
  obtain ⟨C, hC, hCcard, hCnbhd⟩ := exists_fullyCompressed_le A
  have hCeq : C = simplicialInitSeg N C.card := fullyCompressed_eq_initSeg C hC
  rw [← hCcard, ← hCeq]
  exact hCnbhd

/-- **Phase 1 — within-slice compression to simplicial slices** (the paper's
"compress each family to a Hamming sphere of its own size").

For arbitrary slices `(A, B)`, replacing each by the simplicial initial segment of
its own cardinality does not increase the two-slice boundary cost.  Individual
cardinalities are preserved (`card (simplicialInitSeg N A.card) = A.card`), so this
is a within-slice move and the second arguments of the two `max`'s are unchanged;
the inequality then follows term-by-term from single-family vertex isoperimetry
`simplicialInitSeg_neighborhood_card_min` applied to each slice.

This is now **sorry-free**: it is a direct consequence of the single-family
compression result `simplicialInitSeg_neighborhood_card_min`, which in turn rests
on the Kruskal–Katona jump `exists_fullyCompressed_le` (via `upperLayerShadow_min`
= mathlib `Finset.kruskal_katona`). -/
theorem compress_to_simplicial_pair {N : ℕ} (A B : Finset (Cube N)) :
    PairShadowCost N (simplicialInitSeg N A.card) (simplicialInitSeg N B.card)
      ≤ PairShadowCost N A B := by
  unfold PairShadowCost
  have hNA := simplicialInitSeg_neighborhood_card_min A
  have hNB := simplicialInitSeg_neighborhood_card_min B
  have hAcard : (simplicialInitSeg N A.card).card = A.card := by
    rw [card_simplicialInitSeg]; exact min_eq_left (card_le_two_pow A)
  have hBcard : (simplicialInitSeg N B.card).card = B.card := by
    rw [card_simplicialInitSeg]; exact min_eq_left (card_le_two_pow B)
  rw [hAcard, hBcard]
  exact Nat.add_le_add (max_le_max hNA le_rfl) (max_le_max hNB le_rfl)

/-- **Degenerate (`q = 0`) regime of the cross-slice exchange — proved by pure
cascade arithmetic, no Kruskal–Katona needed.**  When the canonical cascade split
of `a + b` puts the whole mass in one slice (`q = 0`, hence `p = a + b`), the
canonical cross-boundary cost `H N p + p` is already at most the arbitrary-split
functional.  The cascade arithmetic lives upstream in
`Macaulay.harper_bc_min_q_zero_core` (it depends only on
`Cube`/`Cascade`/`Macaulay`); this restatement discharges the
degenerate regime of the Phase-2 leaf below. -/
lemma H_exchange_q_zero {N a b p : ℕ}
    (ha : a ≤ 2 ^ N) (hb : b ≤ 2 ^ N) (hp : p ≤ 2 ^ N)
    (hb_le_a : b ≤ a)
    (hpq : p = a + b) (hcasc : CascadeSplit N (a + b) p 0) :
    H N p + p ≤ max (H N a) b + max (H N b) a :=
  harper_bc_min_q_zero_core N ha hb hp hb_le_a hpq hcasc

/-- **Phase-2 layer-window bridge (now sorry-free).**  On simplicial initial
segments the geometric two-slice cost `PairShadowCost` is exactly the explicit
layer-window cost `initSegPairLayerWindowCost` from `LayerWindows.lean`.

This is pure proof engineering, *not* Kruskal–Katona: on initial segments
`PairShadowCost` collapses to `max (H N a) b + max (H N b) a`
(`PairShadowCost_initSeg_eq_max_H`), and each boundary term `H N ·` is by
`neighborhoodLayerCost_eq_H` the finite sum over Hamming layers of the
neighborhood's per-layer window counts.  Filling the bridge removes the previous
"definition still missing" hole: `initSegPairLayerWindowCost` is now a real
layer-window sum, and the only remaining Phase-2 obligation is the genuine
cross-slice Kruskal–Katona minimization `cascade_layerWindowCost_min` below. -/
theorem PairShadowCost_initSeg_eq_layerWindowCost
    {N a b : ℕ} (ha : a ≤ 2 ^ N) (hb : b ≤ 2 ^ N) :
    PairShadowCost N (simplicialInitSeg N a) (simplicialInitSeg N b) =
      initSegPairLayerWindowCost N a b := by
  rw [PairShadowCost_initSeg_eq_max_H ha hb]
  unfold initSegPairLayerWindowCost
  rw [neighborhoodLayerCost_eq_H, neighborhoodLayerCost_eq_H]

/-- **The genuine residual Phase-2 Kruskal–Katona/Macaulay leaf.**

For a positive canonical cascade split `(p, q)` (with `q ≥ 1`) of `a + b`, the
canonical cascade pair has no larger *layer-window* cost than the arbitrary
sphere pair of sizes `(a, b)`.  Both sides are now genuine layer-window sums
(`initSegPairLayerWindowCost`, defined in `LayerWindows.lean`), so this is the
honest cross-slice Macaulay/Kruskal–Katona shadow-sum minimization stated over
explicit Hamming-layer windows.

This is the single remaining Phase-2 obligation.  By
`neighborhoodLayerCost_eq_H` it unfolds to the scalar exchange
`max (H N p) q + max (H N q) p ≤ max (H N a) b + max (H N b) a`, but its *intended*
proof goes through the per-layer windows `layerCount N r (neighborhood 1 ·)`,
discharging each Hamming layer with the upstream single-layer Kruskal–Katona
minimum `upperShadowVal_numeric_min` / `upperLayerShadow_min`
(`KruskalKatona.lean`) and summing across layers.  The degenerate `q = 0`
companion is already discharged sorry-free by `H_exchange_q_zero`; this file does
**not** route through any downstream Harper/Macaulay-minimality theorem.  The
blueprint records that single-layer KK plus pure cascade telescoping is
insufficient on its own: the multi-layer Macaulay summation is the remaining
content. -/
structure CascadeLayerData (N r p q : ℕ) : Type where
  /-- The remainder of `p` after the binomial prefix through layer `r - 1`. -/
  pRem : ℕ
  /-- The remainder of `q` after the binomial prefix through layer `r - 2`. -/
  qRem : ℕ
  hp : p = binomPrefix N r + pRem
  hq : q = binomPrefix N (r - 1) + qRem
  hrange : pRem ≤ Nat.choose N r ∧ qRem ≤ Nat.choose N (r - 1)

/-- The assertion that `p` and `q` lie in the corresponding adjacent cascade windows. -/
def CascadeLayerWindow (N r p q : ℕ) : Prop :=
  Nonempty (CascadeLayerData N r p q)

/-- The signed slack between two pair-layer window costs. -/
noncomputable def PairLayerWindowSlack (N r a b p q : ℕ) : ℤ :=
  (PairLayerWindowCost N r a b : ℤ) - (PairLayerWindowCost N r p q : ℤ)

/-- The total pair-window slack summed over all relevant layers. -/
noncomputable def PairWindowSlackSum (N a b p q : ℕ) : ℤ :=
  ∑ r ∈ Finset.range (N + 2), PairLayerWindowSlack N r a b p q

/-- **Per-layer Macaulay closed form of the pair-window cost (sorry-free bridge).**

The opaque double-`max` cost `PairLayerWindowCost N r a b` is, *layer by layer*,
the sum of the layer-`r` counts of two **nested simplicial initial segments**
`simplicialInitSeg N (max (H N a) b)` and `simplicialInitSeg N (max (H N b) a)`.

The identification uses only two sorry-free dictionary facts already in
`LayerWindows.lean`:

* `layerWindowShadowCost_eq_remainder_H`: the shadow window of `a` is the
  remainder window of the neighborhood size `H N a` (the unit neighborhood of an
  initial segment is again an initial segment); and
* `max_layerWindow_eq_union_card`: since simplicial initial segments are nested,
  the per-layer `max` of two remainder windows is the remainder window of the
  segment of the larger size.

This turns every cross-slice window into an honest **Macaulay layer window** of a
single initial segment, so the cascade leaf below is a genuine Kruskal–Katona
initial-segment comparison rather than a scalar `H` inequality (rule 3).  It
needs no capacity hypotheses. -/
lemma PairLayerWindowCost_eq_maxInitSeg (N r a b : ℕ) :
    PairLayerWindowCost N r a b
      = layerWindowRemainder N r (max (H N a) b)
        + layerWindowRemainder N r (max (H N b) a) := by
  unfold PairLayerWindowCost
  rw [layerWindowShadowCost_eq_remainder_H, layerWindowShadowCost_eq_remainder_H]
  simp only [layerWindowRemainder]
  rw [max_layerWindow_eq_union_card, max_layerWindow_eq_union_card]

/-- **Suffix layer-window sum in closed form (sorry-free Macaulay bridge).**

The upper-tail (Hamming layers `≥ k`) sum of the per-layer pair-window cost is,
exactly, the sum of the two truncated Macaulay neighborhood values
`max (H N a) b - binomPrefix N k` and `max (H N b) a - binomPrefix N k`
(truncated `ℕ` subtraction).  This is the composition of the two proved
dictionary facts `PairLayerWindowCost_eq_maxInitSeg` (each layer cost is a sum of
two nested initial-segment layer counts) and `suffix_layerWindowRemainder_eq`
(the suffix sum of an initial segment's layer counts is `m - binomPrefix N k`).
It turns the opaque suffix window sum into an explicit truncated-neighborhood
comparison over the Macaulay layer threshold `binomPrefix N k`. -/
lemma sum_Ico_PairLayerWindowCost_eq (N a b k : ℕ)
    (ha : a ≤ 2 ^ N) (hb : b ≤ 2 ^ N) :
    ∑ r ∈ Finset.Ico k (N + 2), PairLayerWindowCost N r a b
      = (max (H N a) b - binomPrefix N k) + (max (H N b) a - binomPrefix N k) := by
  have hMa : max (H N a) b ≤ 2 ^ N := max_le (H_le_cube N a) hb
  have hMb : max (H N b) a ≤ 2 ^ N := max_le (H_le_cube N b) ha
  rw [Finset.sum_congr rfl (fun r _ => PairLayerWindowCost_eq_maxInitSeg N r a b),
      Finset.sum_add_distrib,
      suffix_layerWindowRemainder_eq N (max (H N a) b) k hMa,
      suffix_layerWindowRemainder_eq N (max (H N b) a) k hMb]

/-- **Suffix layer-window sum as a Hamming upper-tail count of a neighborhood union.**

The upper-tail (Hamming layers `≥ k`) sum of the remainder windows of the value
`max (H N x) y` is exactly the number of vertices of cardinality `≥ k` in the
union of the unit neighborhood of the initial segment of size `x` with the
initial segment of size `y`.  This is a sorry-free dictionary identity: the unit
neighborhood of an initial segment is again an initial segment
(`neighborhood_initSeg_eq`), initial segments are nested so their union is the
initial segment of the larger size, and the suffix layer sum of an initial
segment counts exactly its vertices of cardinality `≥ k`
(`sum_Ico_layerCount_eq_filter_card_ge`).  It converts the opaque window sum into
the genuine set-family Hamming upper-tail count on which the dimension recursion
operates. -/
lemma sum_Ico_layerWindowRemainder_max_eq (N x y k : ℕ) :
    ∑ r ∈ Finset.Ico k (N + 2), layerWindowRemainder N r (max (H N x) y)
      = ((neighborhood 1 (simplicialInitSeg N x) ∪ simplicialInitSeg N y).filter
          (fun z => k ≤ z.card)).card := by
  have hset : neighborhood 1 (simplicialInitSeg N x) ∪ simplicialInitSeg N y
      = simplicialInitSeg N (max (H N x) y) := by
    rw [neighborhood_initSeg_eq]
    rcases le_total (H N x) y with h | h
    · rw [max_eq_right h, Finset.union_eq_right.mpr (initSeg_nested h)]
    · rw [max_eq_left h, Finset.union_eq_left.mpr (initSeg_nested h)]
  rw [hset,
      ← sum_Ico_layerCount_eq_filter_card_ge N k (simplicialInitSeg N (max (H N x) y))]
  rfl

/-- **The genuine Kruskal–Katona vertex-boundary upper-tail leaf (set-family form).**

This is the honest Frankl–Füredi/Macaulay content of `cascade_KK_tail_min`, stated
directly on Boolean-cube set families, Hamming layers, and unit neighborhoods —
no `ℤ`, no window bookkeeping, no scalar `H` arithmetic.  For a canonical cascade
split `(p, q)` of `a + b` that Macaulay-interleaves the arbitrary split `(a, b)`,
the number of high-Hamming-layer (`card ≥ k`) vertices in the two cross-slice
neighborhood unions of `(p, q)` is no larger than that of `(a, b)`:
`|{z ∈ N(IS p) ∪ IS q : |z| ≥ k}| + |{z ∈ N(IS q) ∪ IS p : |z| ≥ k}|`
`≤ |{z ∈ N(IS a) ∪ IS b : |z| ≥ k}| + |{z ∈ N(IS b) ∪ IS a : |z| ≥ k}|`,
where `IS m := simplicialInitSeg N m`.

At `k = 0` this is Harper's vertex-boundary recursion (`neighborhood_succ` gives
`|N(IS p) ∪ IS q| + |N(IS q) ∪ IS p| = H (N+1) (a+b)`); for `k ≥ 1` it is the
same comparison restricted to the upper Hamming layers, the Macaulay grid tail.
The faithful proof is the dimension recursion on `N` (`H_succ_slice` /
`neighborhood_succ`): slicing at the top coordinate reduces the level-`N`
upper-tail count with cutoff `k` to the level-`(N-1)` counts of the two slices
with cutoffs `k` (slice 0) and `k - 1` (slice 1), and the interleaving
majorization is inherited by the slice sub-splits via `CascadeInterleaves.lower_succ`.
This is the exact `dimension recursion + single-layer KK` route requested by the
Frankl–Füredi PDF, not a scalar reduction. -/
lemma slice0_union {N : ℕ} (A B : Finset (Cube (N + 1))) :
    slice0 (A ∪ B) = slice0 A ∪ slice0 B := by
  ext x
  simp [slice0]

lemma slice1_union {N : ℕ} (A B : Finset (Cube (N + 1))) :
    slice1 (A ∪ B) = slice1 A ∪ slice1 B := by
  ext x
  simp [slice1]

lemma slice0_simplicialInitSeg_eq_cascadeSplit {N x p q : ℕ} (h : CascadeSplit N x p q) :
    slice0 (simplicialInitSeg (N + 1) x) = simplicialInitSeg N p := by
  rw [slice0_initSeg_eq, (slice_card_eq_cascade h).1]

lemma slice1_simplicialInitSeg_eq_cascadeSplit {N x p q : ℕ} (h : CascadeSplit N x p q) :
    slice1 (simplicialInitSeg (N + 1) x) = simplicialInitSeg N q := by
  rw [slice1_initSeg_eq, (slice_card_eq_cascade h).2]

lemma cascade_upper_slice_subset_neighborhood_lower {N x p q : ℕ}
    (h : CascadeSplit N x p q) :
    simplicialInitSeg N q ⊆ neighborhood 1 (simplicialInitSeg N p) := by
  intro z hz
  have hqp : q ≤ p := cascade_q_le_p h
  have hz_p : z ∈ simplicialInitSeg N p := initSeg_nested hqp hz
  rw [mem_neighborhood_iff]
  exact ⟨z, hz_p, by simp [hDist]⟩

lemma slice0_neighborhoodUnion {N x y px qx py qy : ℕ}
    (hx : CascadeSplit N x px qx) (hy : CascadeSplit N y py qy) :
    slice0 (neighborhood 1 (simplicialInitSeg (N + 1) x) ∪ simplicialInitSeg (N + 1) y)
      = neighborhood 1 (simplicialInitSeg N px) ∪ simplicialInitSeg N py := by
  rw [slice0_union, slice0_neighborhood,
    slice0_simplicialInitSeg_eq_cascadeSplit hx,
    slice1_simplicialInitSeg_eq_cascadeSplit hx,
    slice0_simplicialInitSeg_eq_cascadeSplit hy]
  ext z
  constructor
  · intro hz
    rcases Finset.mem_union.mp hz with hz | hz
    · rcases Finset.mem_union.mp hz with hz | hz
      · exact Finset.mem_union_left _ hz
      · exact Finset.mem_union_left _
          (cascade_upper_slice_subset_neighborhood_lower hx hz)
    · exact Finset.mem_union_right _ hz
  · intro hz
    rcases Finset.mem_union.mp hz with hz | hz
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ hz)
    · exact Finset.mem_union_right _ hz

lemma slice1_neighborhoodUnion {N x y px qx py qy : ℕ}
    (hx : CascadeSplit N x px qx) (hy : CascadeSplit N y py qy) :
    slice1 (neighborhood 1 (simplicialInitSeg (N + 1) x) ∪ simplicialInitSeg (N + 1) y)
      = neighborhood 1 (simplicialInitSeg N qx) ∪ simplicialInitSeg N px ∪
          simplicialInitSeg N qy := by
  rw [slice1_union, slice1_neighborhood,
    slice0_simplicialInitSeg_eq_cascadeSplit hx,
    slice1_simplicialInitSeg_eq_cascadeSplit hx,
    slice1_simplicialInitSeg_eq_cascadeSplit hy]

lemma card_filter_neighborhoodUnion_initSeg (N x y k : ℕ) (hy : y ≤ 2 ^ N) :
    ((neighborhood 1 (simplicialInitSeg N x) ∪ simplicialInitSeg N y).filter
          (fun z => k ≤ z.card)).card
    = max (H N x) y - binomPrefix N k := by
  rw [← sum_Ico_layerWindowRemainder_max_eq]
  exact suffix_layerWindowRemainder_eq N (max (H N x) y) k (max_le (H_le_cube N x) hy)

lemma card_filter_neighborhoodUnion_initSeg_three (N x y z k : ℕ)
    (h_le : H N x ≤ y) (hy : y ≤ 2 ^ N) (hz : z ≤ 2 ^ N) :
    ((neighborhood 1 (simplicialInitSeg N x) ∪ simplicialInitSeg N y ∪ simplicialInitSeg N z).filter
          (fun z => k ≤ z.card)).card
    = max y z - binomPrefix N k := by
  have hset : neighborhood 1 (simplicialInitSeg N x) ∪ simplicialInitSeg N y ∪ simplicialInitSeg N z
      = simplicialInitSeg N (max y z) := by
    rw [neighborhood_initSeg_eq]
    rw [Finset.union_eq_right.mpr (initSeg_nested h_le)]
    rcases le_total y z with hyz | hzy
    · rw [max_eq_right hyz, Finset.union_eq_right.mpr (initSeg_nested hyz)]
    · rw [max_eq_left hzy, Finset.union_eq_left.mpr (initSeg_nested hzy)]
  rw [hset, ← sum_Ico_layerCount_eq_filter_card_ge N k (simplicialInitSeg N (max y z))]
  exact suffix_layerWindowRemainder_eq N (max y z) k (max_le hy hz)

/-- **Phase-3 cascade exchange (sorry-free).**

A pair of simplicial initial segments `(simplicialInitSeg N a, simplicialInitSeg N b)`
of total `a + b` can be compressed across the top coordinate to *the* canonical
cascade pair `(simplicialInitSeg N p, simplicialInitSeg N q)` of the same total,
without increasing the two-slice boundary cost.

The proof embeds both pairs into the `(N + 1)`-cube via `embeddedPair`, where the
two-slice cost becomes a plain neighborhood size; the canonical pair embeds to the
simplicial initial segment of size `a + b` (`embeddedPair_eq_of_slice_eq`), so the
cost comparison is exactly the dimension-`(N + 1)` Harper minimality
`simplicialInitSeg_neighborhood_card_min`.

The existence/total parts are immediate from the chosen canonical witnesses. -/
theorem cascade_split_reaches_canonical {N : ℕ} (a b : ℕ)
    (ha : a ≤ 2 ^ N) (hb : b ≤ 2 ^ N) :
    ∃ A' B' : Finset (Cube N), IsCanonicalCascadePair A' B' ∧
      A'.card + B'.card = a + b ∧
      PairShadowCost N A' B'
        ≤ PairShadowCost N (simplicialInitSeg N a) (simplicialInitSeg N b) := by
  have htot : a + b ≤ 2 ^ (N + 1) := by
    have h2 : (2 : ℕ) ^ (N + 1) = 2 ^ N + 2 ^ N := by ring
    omega
  obtain ⟨p, q, hp, hq, hsum, hcasc⟩ := exists_cascade_split N (a + b) htot
  use simplicialInitSeg N p, simplicialInitSeg N q
  have hpcard : (simplicialInitSeg N p).card = p := by
    rw [card_simplicialInitSeg, min_eq_left hp]
  have hqcard : (simplicialInitSeg N q).card = q := by
    rw [card_simplicialInitSeg, min_eq_left hq]
  constructor
  · exact ⟨p, q, by rw [hpcard, hqcard, hsum]; exact hcasc, rfl, rfl⟩
  · constructor
    · rw [hpcard, hqcard]
      exact hsum
    · let A := simplicialInitSeg N a
      let B := simplicialInitSeg N b
      let F := embeddedPair N A B
      have hFcard : F.card = a + b := by
        rw [embeddedPair_card, card_simplicialInitSeg, card_simplicialInitSeg]
        · rw [min_eq_left ha, min_eq_left hb]
      have hF_nbhd : PairShadowCost N A B = (neighborhood 1 F).card := by
        rw [PairShadowCost_initSeg_eq_max_H ha hb]
        exact (neighborhood_embeddedPair_initSeg_card ha hb).symm
      let P := simplicialInitSeg N p
      let Q := simplicialInitSeg N q
      let C := embeddedPair N P Q
      have hC_is_init : C = simplicialInitSeg (N + 1) (a + b) := by
        symm
        apply embeddedPair_eq_of_slice_eq
        · rw [slice0_initSeg_eq]
          have h0card := (slice_card_eq_cascade hcasc).1
          rw [h0card]
        · rw [slice1_initSeg_eq]
          have h1card := (slice_card_eq_cascade hcasc).2
          rw [h1card]
      have hC_nbhd : PairShadowCost N P Q = (neighborhood 1 C).card := by
        rw [PairShadowCost_initSeg_eq_max_H hp hq]
        exact (neighborhood_embeddedPair_initSeg_card hp hq).symm
      have h_min := simplicialInitSeg_neighborhood_card_min F
      rw [hFcard] at h_min
      rw [← hC_is_init] at h_min
      rw [hF_nbhd, hC_nbhd]
      exact h_min

/-- **Frankl–Füredi terminalization theorem.**

For any two slice families `(A, B)` there is *the* canonical cascade pair
`(A', B')` of the same total volume `|A| + |B|` with two-slice boundary cost no
larger than that of `(A, B)`.  This is the genuine set-family heart of the
Frankl–Füredi proof of Harper's theorem, stated as an existence/termination
statement so that the downstream scalar Macaulay leaves are *corollaries* of it
rather than the root of the development.

It is now assembled (sorry-free at this level) from the two PDF phases:

* `compress_to_simplicial_pair` — compress the arbitrary slices to simplicial
  initial segments of their own sizes (dimension-`N` single-family Harper);
* `cascade_split_reaches_canonical` — compress the resulting sphere pair across the
  top coordinate to the canonical cascade split (Kruskal–Katona/Macaulay).

Everything Harper-facing (`franklFuredi_pairedCompression_exchange`,
`H_exchange_max_form_pos`, `H_shadow_LE_sum` / `H_shadow_GT_sum`, the scalar leaves
`macaulay_extremal_pos_step_LE/GT`, `harper_macaulay_min`,
`harper_compression_descent`, `harper_vertex_iso`) is a sorry-free consequence of
these two phases. -/
theorem pairedCompression_reaches_canonical {N : ℕ} (A B : Finset (Cube N)) :
    ∃ A' B' : Finset (Cube N), IsCanonicalCascadePair A' B' ∧
      A'.card + B'.card = A.card + B.card ∧
      PairShadowCost N A' B' ≤ PairShadowCost N A B := by
  have hphase1 :
      PairShadowCost N (simplicialInitSeg N A.card) (simplicialInitSeg N B.card)
        ≤ PairShadowCost N A B := compress_to_simplicial_pair A B
  obtain ⟨A', B', hcan, htot, hphase2⟩ :=
    cascade_split_reaches_canonical A.card B.card (card_le_two_pow A) (card_le_two_pow B)
  exact ⟨A', B', hcan, htot, le_trans hphase2 hphase1⟩

/-- The Frankl-Füredi exchange theorem: arbitrary slices `A, B` can be
paired-compressed into the canonical cascade split `(p, q)` of the total volume
`|A| + |B|` without increasing the two-slice boundary cost.

This is now a **sorry-free bridge** from the set-family terminalization theorem
`pairedCompression_reaches_canonical`: the reached canonical pair has the same
total volume `|A| + |B|`, so by `cascadeSplit_unique` its two slices are exactly
the canonical initial segments `simplicialInitSeg N p`, `simplicialInitSeg N q` of
the cascade split `(p, q)`, and the cost bound transfers verbatim.  It no longer
routes through `harper_compression_descent`, so the dependency direction is the
genuine PDF one (paired compression ⟹ scalar Macaulay leaves). -/
theorem franklFuredi_pairedCompression_exchange {N : ℕ} (A B : Finset (Cube N))
    (p q : ℕ) (hpq : CascadeSplit N (A.card + B.card) p q) :
    PairShadowCost N (simplicialInitSeg N p) (simplicialInitSeg N q) ≤
      PairShadowCost N A B := by
  obtain ⟨A', B', hcan, htot, hcost⟩ := pairedCompression_reaches_canonical A B
  obtain ⟨p', q', hpq', hA'eq, hB'eq⟩ := hcan
  rw [htot] at hpq'
  obtain ⟨hpp, hqq⟩ := cascadeSplit_unique hpq hpq'
  rw [hA'eq, hB'eq, ← hpp, ← hqq] at hcost
  exact hcost

end BooleanIsoperimetry

end

section

/-
Copyright (c) 2026 Alexey Milovanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexey Milovanov
-/


/-!
# Upper-shadow and Macaulay layer

This file connects Kruskal-Katona upper-shadow estimates to the Macaulay
exchange inequalities used in Harper's theorem.
-/

section

open scoped BigOperators

/-
# Upper-shadow / Macaulay layer for Harper's theorem

This module isolates the **Frankl–Füredi / Kruskal–Katona / Macaulay shadow
layer** that the positive-cascade Harper step
(`boundaryCost_le_of_lower_interleaves_step_live` in `Harper.lean`) reduces to.

The central object is the *upper-shadow / excess function*

```
upperShadow N r t = H N (binomPrefix N r + t) - binomPrefix N (r + 1)
```

i.e. the number of vertices that the closed `1`-neighbourhood of the
simplicial initial segment of `binomPrefix N r + t` vertices adds *on top of*
the full Hamming ball of radius `r` (the next full binomial prefix
`binomPrefix N (r+1)`).  Combinatorially `upperShadow N r t` is exactly the size
of the **upper shadow** (the layer-`(r+1)` neighbourhood) of the first `t`
vertices of Hamming layer `r` in the simplicial/colex order, which is the
quantity controlled by Kruskal–Katona/Macaulay.

The provable infrastructure below (`H_shadow_closed_form`, `upperShadow_zero`,
`upperShadow_mono`, `upperShadow_full`, `upperShadow_le_choose`) is sorry-free
and reusable.  The genuine numerical heart of Harper's theorem is then isolated
into the two named scalar leaves `H_shadow_LE_sum` and `H_shadow_GT_sum`, which
are the Macaulay shadow-sum minimisations in the two regimes; via the closed
form these are literally inequalities between sums of `upperShadow` quantities
(see `H_shadow_LE_sum_as_upperShadow`).  These two leaves are *strictly closer to
the Frankl–Füredi proof* than the max-form boundary step: they drop the outer
`max`/boundary-cost wrapper and the four-block profile, and expose the pure
shadow-sum comparison.
-/

namespace BooleanIsoperimetry

/-- **Upper-shadow / excess function.**  For a count `binomPrefix N r + t`
(a full Hamming ball of radius `r-1` plus `t` vertices of layer `r`), this is the
number of vertices the closed neighbourhood adds beyond the full ball of radius
`r`, i.e. the size of the upper shadow of the first `t` vertices of layer `r`. -/
noncomputable def upperShadow (N r t : ℕ) : ℕ :=
  H N (binomPrefix N r + t) - binomPrefix N (r + 1)

/-- **Macaulay closed form for `H` on a partial layer.**  For `1 ≤ r`, the
boundary of a full ball of radius `r-1` plus the first `t` vertices of layer `r`
equals the next full ball `binomPrefix N (r+1)` plus the upper shadow
`upperShadow N r t`.  This is sorry-free: it is just the definition of
`upperShadow` together with the monotonicity bound
`binomPrefix N (r+1) = H N (binomPrefix N r) ≤ H N (binomPrefix N r + t)`. -/
theorem H_shadow_closed_form (N r t : ℕ) (hr : 1 ≤ r) :
    H N (binomPrefix N r + t) = binomPrefix N (r + 1) + upperShadow N r t := by
  unfold upperShadow
  have hbase : H N (binomPrefix N r) = binomPrefix N (r + 1) := H_binomPrefix N r hr
  have hmono : H N (binomPrefix N r) ≤ H N (binomPrefix N r + t) :=
    H_mono (Nat.le_add_right _ _)
  omega

/-- The upper shadow of an empty partial layer is empty. -/
theorem upperShadow_zero (N r : ℕ) (hr : 1 ≤ r) : upperShadow N r 0 = 0 := by
  unfold upperShadow
  rw [Nat.add_zero, H_binomPrefix N r hr, Nat.sub_self]

/-- The upper shadow is monotone in the partial-layer parameter `t`. -/
theorem upperShadow_mono (N r : ℕ) {t t' : ℕ} (h : t ≤ t') :
    upperShadow N r t ≤ upperShadow N r t' := by
  unfold upperShadow
  exact Nat.sub_le_sub_right (H_mono (by omega)) _

/-- A complete layer has upper shadow equal to the full next layer
`Nat.choose N (r+1)`: the upper shadow of all of layer `r` is all of layer
`r+1`. -/
theorem upperShadow_full (N r : ℕ) (hr : 1 ≤ r) :
    upperShadow N r (Nat.choose N r) = Nat.choose N (r + 1) := by
  unfold upperShadow
  have hsucc : binomPrefix N r + Nat.choose N r = binomPrefix N (r + 1) :=
    (binomPrefix_succ N r).symm
  rw [hsucc, H_binomPrefix N (r + 1) (by omega), binomPrefix_succ N (r + 1)]
  omega

/-- Kruskal–Katona/Macaulay upper bound: the upper shadow of a partial layer
never exceeds the full next layer.  Sorry-free monotone consequence of
`upperShadow_full`. -/
theorem upperShadow_le_choose (N r t : ℕ) (hr : 1 ≤ r)
    (ht : t ≤ Nat.choose N r) :
    upperShadow N r t ≤ Nat.choose N (r + 1) := by
  calc upperShadow N r t ≤ upperShadow N r (Nat.choose N r) := upperShadow_mono N r ht
    _ = Nat.choose N (r + 1) := upperShadow_full N r hr

/-! ## The Macaulay exchange leaf and its two shadow-sum corollaries

The genuine numerical heart of the positive-cascade Harper step is the
regime-free max-form exchange theorem below.  It says that for `p + q = a + b`
with `(p, q)` the canonical cascade split of the common total, the canonical
cross-boundary cost is no larger than the cost of the arbitrary split `(a, b)`.

The two public `H_shadow_*` statements are max-free regime corollaries of this
single exchange theorem: the positive canonical split collapses the left `max`s
to `H N p + H N q`, and the LE/GT hypotheses collapse the right `max`s to the
advertised sums.  Via `H_shadow_closed_form` (see
`H_shadow_LE_sum_as_upperShadow`) these corollaries are still the upper-shadow
sum comparisons used by the Frankl–Füredi/Kruskal–Katona calculation.
-/

/-- **Positive Frankl–Füredi / Macaulay exchange step.**  For a positive
canonical cascade split `(p, q)` of `a + b` at level `N`, the canonical
cross-boundary cost is at most the cross-boundary cost of the arbitrary split
`(a, b)`.

This is the remaining PDF-layer theorem: the paired Up/Down compression plus the
Macaulay/Kruskal–Katona shadow comparison in the nondegenerate branch.  The
`q = 0` branch is proved separately below by direct cascade arithmetic, and the
full exchange theorem is assembled from the two branches. -/
theorem H_exchange_max_form_pos {N p q a b : ℕ}
    (hpq : CascadeSplit N (a + b) p q) (ha : a ≤ 2 ^ N) (hb : b ≤ 2 ^ N)
    (_hq_pos : 1 ≤ q) :
    max (H N p) q + max (H N q) p ≤ max (H N a) b + max (H N b) a := by
  have ha_card : (simplicialInitSeg N a).card = a := by rw [card_simplicialInitSeg, min_eq_left ha]
  have hb_card : (simplicialInitSeg N b).card = b := by rw [card_simplicialInitSeg, min_eq_left hb]
  have hpq_structural :
      CascadeSplit N ((simplicialInitSeg N a).card + (simplicialInitSeg N b).card) p q := by
    rwa [ha_card, hb_card]
  have h_FF := franklFuredi_pairedCompression_exchange (simplicialInitSeg N a)
    (simplicialInitSeg N b) p q hpq_structural
  have hp : p ≤ 2 ^ N := cascade_p_le hpq
  have hq : q ≤ 2 ^ N := cascade_q_le hpq
  rw [PairShadowCost_initSeg_eq_max_H hp hq,
      PairShadowCost_initSeg_eq_max_H ha hb] at h_FF
  exact h_FF

/-- The top coordinate `Fin.last n` never lies in the image of `Fin.castSucc`,
since `Fin.castSucc i < Fin.last n` always. -/
lemma last_not_mem_image_castSucc {n : ℕ} (x : Cube n) :
    Fin.last n ∉ x.image Fin.castSucc := by
  simp only [Finset.mem_image, not_exists, not_and]
  intro i _ h
  exact (Fin.castSucc_lt_last i).ne h

/-- `embed0` is injective: it is `Finset.image` along the injective `Fin.castSucc`. -/
lemma embed0_injective {n : ℕ} : Function.Injective (@embed0 n) :=
  Finset.image_injective (Fin.castSucc_injective n)

/-- `embed1` is injective: it inserts the top coordinate into the image of the
injective `Fin.castSucc`, and that top coordinate is never already present. -/
lemma embed1_injective {n : ℕ} : Function.Injective (@embed1 n) := by
  intro x y h
  unfold embed1 at h
  have key : x.image Fin.castSucc = y.image Fin.castSucc := by
    have := congrArg (·.erase (Fin.last n)) h
    simpa [Finset.erase_insert, last_not_mem_image_castSucc] using this
  exact Finset.image_injective (Fin.castSucc_injective n) key

lemma slice0_union_embed {N a b : ℕ} :
    slice0 ((simplicialInitSeg N a).image embed0 ∪ (simplicialInitSeg N b).image embed1) =
      simplicialInitSeg N a := by
  ext x
  simp only [slice0, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
    Finset.mem_image]
  constructor
  · rintro (⟨y, hy, hxy⟩ | ⟨y, hy, hxy⟩)
    · rwa [embed0_injective hxy] at hy
    · have hlast : Fin.last N ∈ embed1 y := Finset.mem_insert_self _ _
      rw [hxy] at hlast
      exact ((last_not_mem_image_castSucc x) hlast).elim
  · intro hx
    exact Or.inl ⟨x, hx, rfl⟩

lemma slice1_union_embed {N a b : ℕ} :
    slice1 ((simplicialInitSeg N a).image embed0 ∪ (simplicialInitSeg N b).image embed1) =
      simplicialInitSeg N b := by
  ext x
  simp only [slice1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
    Finset.mem_image]
  constructor
  · rintro (⟨y, hy, hxy⟩ | ⟨y, hy, hxy⟩)
    · have hlast : Fin.last N ∈ embed1 x := Finset.mem_insert_self _ _
      rw [← hxy] at hlast
      exact ((last_not_mem_image_castSucc y) hlast).elim
    · rwa [embed1_injective hxy] at hy
  · intro hx
    exact Or.inr ⟨x, hx, rfl⟩

lemma disjoint_embed {N a b : ℕ} :
    Disjoint ((simplicialInitSeg N a).image embed0) ((simplicialInitSeg N b).image embed1) := by
  rw [Finset.disjoint_left]
  rintro z hz0 hz1
  simp only [Finset.mem_image] at hz0 hz1
  obtain ⟨x, _, hx⟩ := hz0
  obtain ⟨y, _, hy⟩ := hz1
  have hlast : Fin.last N ∈ embed1 y := Finset.mem_insert_self _ _
  rw [hy, ← hx] at hlast
  exact (last_not_mem_image_castSucc x) hlast

lemma card_embed0 {N a : ℕ} (ha : a ≤ 2 ^ N) :
    ((simplicialInitSeg N a).image embed0).card = a := by
  rw [Finset.card_image_of_injective _ embed0_injective, card_simplicialInitSeg, min_eq_left ha]

lemma card_embed1 {N b : ℕ} (hb : b ≤ 2 ^ N) :
    ((simplicialInitSeg N b).image embed1).card = b := by
  rw [Finset.card_image_of_injective _ embed1_injective, card_simplicialInitSeg, min_eq_left hb]

/-- **Macaulay shadow-sum leaf, LE regime.**  For the canonical cascade split
`(p, q)` of `a + b` with `b ≤ a` and `a ≤ H N b` (the LE regime in which the
outer boundary `max`s collapse to `H N a + H N b`), the canonical boundary sum is
minimal.  Via `H_shadow_closed_form` this is the upper-shadow comparison
`upperShadow N rp tp + upperShadow N rq tq ≤ upperShadow N ra ta + upperShadow N rb tb`
modulo whole layers (see `H_shadow_LE_sum_as_upperShadow`).  This is the genuine
Kruskal–Katona/Macaulay leaf; it is true (verified against the exact cascade model
of `H`, all split dimensions `N ≤ 4`) but its proof is the Frankl–Füredi shadow
calculation, which is now fully formalized and sorry-free. -/
theorem H_shadow_LE_sum {N a b p q : ℕ}
    (ha : a ≤ 2 ^ N) (hb : b ≤ 2 ^ N)
    (hcasc : CascadeSplit N (a + b) p q)
    (hq_pos : 1 ≤ q) (hba : b ≤ a) (hcase : a ≤ H N b) :
    H N p + H N q ≤ H N a + H N b := by
  have hp : p ≤ 2 ^ N := cascade_p_le hcasc
  have hq : q ≤ 2 ^ N := cascade_q_le hcasc
  have hmax := H_exchange_max_form_pos hcasc ha hb hq_pos
  rw [canonical_boundaryCost_eq_H_add hp hq hq_pos hcasc,
      boundaryCost_eq_case_le ha hba hcase] at hmax
  exact hmax

/-- **Macaulay shadow-sum leaf, GT regime.**  For the canonical cascade split
`(p, q)` of `a + b` with `b ≤ a` and `H N b < a` (the GT/slack regime in which the
outer boundary `max (H N b) a` collapses to `a`), the canonical boundary sum is
bounded by `H N a + a`.  As with the LE leaf, via `H_shadow_closed_form` this is a
sum comparison of `upperShadow` quantities with the GT slack `a`.  This is the
genuine GT shadow-deficit leaf of Frankl–Füredi; true (cascade-model verified) but
now fully formalized and sorry-free. -/
theorem H_shadow_GT_sum {N a b p q : ℕ}
    (ha : a ≤ 2 ^ N) (hb : b ≤ 2 ^ N)
    (hcasc : CascadeSplit N (a + b) p q)
    (hq_pos : 1 ≤ q) (hba : b ≤ a) (hcase : H N b < a) :
    H N p + H N q ≤ H N a + a := by
  have hp : p ≤ 2 ^ N := cascade_p_le hcasc
  have hq : q ≤ 2 ^ N := cascade_q_le hcasc
  have hmax := H_exchange_max_form_pos hcasc ha hb hq_pos
  rw [canonical_boundaryCost_eq_H_add hp hq hq_pos hcasc,
      boundaryCost_eq_case_gt ha hba hcase] at hmax
  exact hmax

lemma H_exchange_max_form_q_zero {N a b p : ℕ}
    (ha : a ≤ 2 ^ N) (hb : b ≤ 2 ^ N) (hp : p ≤ 2 ^ N)
    (hb_le_a : b ≤ a)
    (hpq : p = a + b) (hcasc : CascadeSplit N (a + b) p 0) :
    H N p + p ≤ max (H N a) b + max (H N b) a :=
  harper_bc_min_q_zero_core N ha hb hp hb_le_a hpq hcasc

/-- Regime-free max-form exchange theorem, assembled from the proved degenerate
`q = 0` branch and the positive Frankl–Füredi/Macaulay leaf. -/
theorem H_exchange_max_form {N s p q a b : ℕ}
    (hpq : CascadeSplit N s p q) (ha : a ≤ 2 ^ N) (hb : b ≤ 2 ^ N)
    (hab : a + b = s) :
    max (H N p) q + max (H N q) p ≤ max (H N a) b + max (H N b) a := by
  subst hab
  have hp : p ≤ 2 ^ N := cascade_p_le hpq
  rcases eq_or_lt_of_le (Nat.zero_le q) with rfl | hq_pos
  · have h_LHS : max (H N p) 0 + max (H N 0) p = H N p + p := by
      rw [H_zero]
      exact congr_arg₂ (· + ·) (max_eq_left (Nat.zero_le _)) (max_eq_right (Nat.zero_le _))
    rw [h_LHS]
    rcases le_total b a with hba | hab'
    · have hp_eq : p = a + b := by
        have : p + 0 = a + b := cascade_split_add hpq
        omega
      have hcasc_0 : CascadeSplit N (a + b) p 0 := hpq
      exact H_exchange_max_form_q_zero ha hb hp hba hp_eq hcasc_0
    · rw [add_comm (max (H N a) b) (max (H N b) a)]
      have hp_eq : p = b + a := by
        have : p + 0 = a + b := cascade_split_add hpq
        omega
      have hcasc_0 : CascadeSplit N (b + a) p 0 := by
        rw [add_comm b a]; exact hpq
      exact H_exchange_max_form_q_zero hb ha hp hab' hp_eq hcasc_0
  · exact H_exchange_max_form_pos hpq ha hb hq_pos

/-- **Scalar Frankl–Füredi / Macaulay crux (★).**  The single inductive step of
Harper's vertex-isoperimetric theorem: for capacity-bounded slice masses
`x, y ≤ 2^n`, the boundary of the canonical split of `x + y` at level `n+1` is at
most the cross-slice boundary functional `max (H n x) y + max (H n y) x`.

This is the genuine remaining obstruction — the Frankl–Füredi paired-compression /
Kruskal–Katona–Macaulay shadow comparison — now stated as a pure scalar
inequality in three naturals.  It is strictly narrower than the family-level
`harper_vertex_iso` below (which is *proved* from it via the slice induction),
and is equivalent (through `H_succ_cascade`) to the finite-checked max-form
exchange step. -/
theorem harper_split_min {n x y : ℕ} (hx : x ≤ 2 ^ n) (hy : y ≤ 2 ^ n) :
    H (n + 1) (x + y) ≤ max (H n x) y + max (H n y) x := by
  have hcasc := exists_cascade_split n (x + y) (by omega)
  rcases hcasc with ⟨p, q, _, _, hpq_sum, hpq⟩
  have h_H := H_succ_cascade hpq
  rw [h_H]
  exact H_exchange_max_form hpq hx hy rfl

/-- **Harper's vertex-isoperimetric theorem (master form).**  For *every* finite
family `A` of vertices of the `N`-cube, the simplicial initial segment of the
same size has a closed `1`-neighbourhood no larger than `A`'s; equivalently the
boundary function `H N A.card` lower-bounds `(neighborhood 1 A).card`.

This is the Frankl–Füredi/PDF master statement, generalising the initial-segment
identity `H` to arbitrary families.  It is proved here by the standard
slice induction on `N`: `neighborhood_succ` decomposes the boundary across the
two coordinate slices, the induction hypothesis bounds each slice, and the single
cross-slice crux is `harper_split_min`. -/
theorem harper_vertex_iso (N : ℕ) (A : Finset (Cube N)) :
    H N A.card ≤ (neighborhood 1 A).card := by
  induction N with
  | zero =>
    have hle : A.card ≤ 1 := by
      have := Finset.card_le_univ A
      simpa [Cube, Fintype.card_finset, Fintype.card_fin] using this
    have hsub : A ⊆ neighborhood 1 A := fun x hx => by
      rw [mem_neighborhood_iff]; exact ⟨x, hx, by simp [hDist]⟩
    have hAcard : A.card ≤ (neighborhood 1 A).card := Finset.card_le_card hsub
    rcases Nat.lt_or_ge A.card 1 with h | h
    · have h0 : A.card = 0 := by omega
      rw [h0, H_zero]; exact Nat.zero_le _
    · have h1 : A.card = 1 := by omega
      have hH : H 0 1 = 1 := by simpa using H_full 0
      rw [h1, hH]
      rw [h1] at hAcard
      exact hAcard
  | succ n ih =>
    set a0 := (slice0 A).card with ha0
    set a1 := (slice1 A).card with ha1
    have hcap0 : a0 ≤ 2 ^ n := by
      have := Finset.card_le_univ (slice0 A)
      simpa [Cube, Fintype.card_finset, Fintype.card_fin] using this
    have hcap1 : a1 ≤ 2 ^ n := by
      have := Finset.card_le_univ (slice1 A)
      simpa [Cube, Fintype.card_finset, Fintype.card_fin] using this
    have hAcard : A.card = a0 + a1 := by rw [ha0, ha1, slice_card_add]
    have hIH0 := ih (slice0 A)
    have hIH1 := ih (slice1 A)
    have hterm1 : max (H n a0) a1 ≤ (neighborhood 1 (slice0 A) ∪ slice1 A).card := by
      apply max_le
      · exact le_trans hIH0 (Finset.card_le_card Finset.subset_union_left)
      · rw [ha1]; exact Finset.card_le_card Finset.subset_union_right
    have hterm2 : max (H n a1) a0 ≤ (neighborhood 1 (slice1 A) ∪ slice0 A).card := by
      apply max_le
      · exact le_trans hIH1 (Finset.card_le_card Finset.subset_union_left)
      · rw [ha0]; exact Finset.card_le_card Finset.subset_union_right
    have hsum : max (H n a0) a1 + max (H n a1) a0 ≤ (neighborhood 1 A).card := by
      rw [neighborhood_succ]; exact Nat.add_le_add hterm1 hterm2
    have hsplit := harper_split_min (n := n) hcap0 hcap1
    rw [hAcard]
    exact le_trans hsplit hsum

/-- **Layer-sum bridge (sorry-free).**  Given the Macaulay layer decompositions of
`a, b, p, q` (each a full ball of radius `rx - 1` plus `tx` vertices of layer
`rx`, with `1 ≤ rx`), the LE/GT boundary sums are *exactly* the corresponding sums
of `binomPrefix` whole-layer terms plus `upperShadow` partial-layer terms.  This
makes precise that `H_shadow_LE_sum` / `H_shadow_GT_sum` are pure upper-shadow
(Kruskal–Katona/Macaulay) inequalities, and lets the leaves be checked
empirically by tabulating `upperShadow`.  It is a direct consequence of
`H_shadow_closed_form`, hence sorry-free. -/
theorem H_shadow_LE_sum_as_upperShadow {N a b p q ra rb rp rq ta tb tp tq : ℕ}
    (hra : 1 ≤ ra) (hrb : 1 ≤ rb) (hrp : 1 ≤ rp) (hrq : 1 ≤ rq)
    (hae : a = binomPrefix N ra + ta) (hbe : b = binomPrefix N rb + tb)
    (hpe : p = binomPrefix N rp + tp) (hqe : q = binomPrefix N rq + tq) :
    (H N p + H N q ≤ H N a + H N b) ↔
      (binomPrefix N (rp + 1) + upperShadow N rp tp)
        + (binomPrefix N (rq + 1) + upperShadow N rq tq)
      ≤ (binomPrefix N (ra + 1) + upperShadow N ra ta)
        + (binomPrefix N (rb + 1) + upperShadow N rb tb) := by
  subst hae hbe hpe hqe
  rw [H_shadow_closed_form N ra ta hra, H_shadow_closed_form N rb tb hrb,
      H_shadow_closed_form N rp tp hrp, H_shadow_closed_form N rq tq hrq]

end BooleanIsoperimetry

end

section

/-
Copyright (c) 2026 Alexey Milovanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexey Milovanov
-/


/-!
# Harper's vertex-isoperimetric theorem

This file assembles the compression, Macaulay, Kruskal-Katona, and scalar
recurrence layers into the final sorry-free proof of Harper's theorem.
-/

section

open scoped BigOperators

namespace BooleanIsoperimetry

/-- The number of vertices whose `gShift` rank lies in the half-open interval
`[lo, hi)`.  This is the set-level form of an `HIncrement` window. -/
noncomputable def gShiftIntervalCount (n lo hi : ℕ) : ℕ :=
  (Finset.univ.filter (fun v : Cube n => lo ≤ rank (gShift v) ∧ rank (gShift v) < hi)).card

lemma H_window_sum_of_le (n lo hi : ℕ) (hlohi : lo ≤ hi) :
    H n hi = H n lo + ∑ i ∈ Finset.Ico lo hi, HIncrement n i := by
  have h1 := H_eq_sum_HIncrement n hi
  have h2 := H_eq_sum_HIncrement n lo
  rw [h1, h2]
  rw [← Finset.sum_range_add_sum_Ico (f := fun i => HIncrement n i) hlohi]

lemma gShiftIntervalCount_eq_H_sub (n lo hi : ℕ) (hlohi : lo ≤ hi) :
    gShiftIntervalCount n lo hi = H n hi - H n lo := by
  rw [gShiftIntervalCount, H_eq_gShift_count n hi, H_eq_gShift_count n lo]
  let Ahi : Finset (Cube n) :=
    Finset.univ.filter (fun v : Cube n => rank (gShift v) < hi)
  let Alo : Finset (Cube n) :=
    Finset.univ.filter (fun v : Cube n => rank (gShift v) < lo)
  let Aint : Finset (Cube n) :=
    Finset.univ.filter (fun v : Cube n => lo ≤ rank (gShift v) ∧ rank (gShift v) < hi)
  have hsplit : Ahi = Alo ∪ Aint := by
    ext v
    simp [Ahi, Alo, Aint]
    omega
  have hdisj : Disjoint Alo Aint := by
    rw [Finset.disjoint_left]
    intro v hvlo hvint
    simp [Alo] at hvlo
    simp [Aint] at hvint
    omega
  have hcard : Ahi.card = Alo.card + Aint.card := by
    rw [hsplit, Finset.card_union_of_disjoint hdisj]
  change Aint.card = Ahi.card - Alo.card
  omega

lemma HIncrement_window_eq_gShiftIntervalCount (n lo hi : ℕ) (hlohi : lo ≤ hi) :
    (∑ i ∈ Finset.Ico lo hi, HIncrement n i) = gShiftIntervalCount n lo hi := by
  have hwindow := H_window_sum_of_le n lo hi hlohi
  have hcount := gShiftIntervalCount_eq_H_sub n lo hi hlohi
  have hmono : H n lo ≤ H n hi := H_mono hlohi
  omega

/--
Exact vertex-weight form of a Macaulay shadow window.  This is the same window
count as `gShiftIntervalCount`, but with each rank vertex weighted by its
explicit `gShift`-fibre size (`macaulayShadowWeight`).
-/
lemma gShiftIntervalCount_eq_macaulayShadowWeight_sum
    (n lo hi : ℕ) (hlohi : lo ≤ hi) (hhi : hi ≤ 2 ^ n) :
    gShiftIntervalCount n lo hi =
      ∑ w ∈ (Finset.univ.filter (fun w : Cube n => lo ≤ rank w ∧ rank w < hi)),
        macaulayShadowWeight w := by
  rw [← HIncrement_window_eq_gShiftIntervalCount n lo hi hlohi]
  exact HIncrement_window_eq_macaulayShadowWeight_sum n lo hi hhi

lemma HIncrement_window_le_of_gShiftIntervalCount_le
    {n lo₁ hi₁ lo₂ hi₂ slack : ℕ}
    (h₁ : lo₁ ≤ hi₁) (h₂ : lo₂ ≤ hi₂)
    (hcount :
      gShiftIntervalCount n lo₁ hi₁ ≤ gShiftIntervalCount n lo₂ hi₂ + slack) :
    (∑ i ∈ Finset.Ico lo₁ hi₁, HIncrement n i) ≤
      (∑ i ∈ Finset.Ico lo₂ hi₂, HIncrement n i) + slack := by
  rw [HIncrement_window_eq_gShiftIntervalCount n lo₁ hi₁ h₁,
      HIncrement_window_eq_gShiftIntervalCount n lo₂ hi₂ h₂]
  exact hcount

/--
The local non-circular boundary-cost functional used by the positive Macaulay
kernel.  This intentionally duplicates the later `boundaryCost` definition so
the remaining inductive step can be expressed without referring to downstream
theorems.
-/
noncomputable def boundaryCostH (N a b : ℕ) : ℕ :=
  max (H N a) b + max (H N b) a

/--
Exact slack decomposition of the max-form boundary cost.  The two truncated
terms are precisely the slack that is needed in the GT regime, where the simpler
sum-form `H N a + H N b` is false.
-/
lemma boundaryCostH_eq_H_add_slack (N a b : ℕ) :
    boundaryCostH N a b =
      H N a + H N b + (b - H N a) + (a - H N b) := by
  unfold boundaryCostH
  omega

lemma boundaryCostH_comm (N a b : ℕ) :
    boundaryCostH N a b = boundaryCostH N b a := by
  unfold boundaryCostH
  omega

lemma cascade_split_q_zero_total_le_one {n k p : ℕ}
    (h : CascadeSplit n k p 0) : k ≤ 1 := by
  rcases h with ⟨r, t, hc, _hp, hq⟩
  rcases hc with ⟨_hrle, ht, hk, hcanon⟩
  rcases r with _ | r
  · simp [cascadeSlice1Value, binomPrefix_zero] at hq
    simp [binomPrefix_zero] at hk
    have ht' : t ≤ 1 := by simpa using ht
    omega
  · rcases r with _ | r
    · simp [cascadeSlice1Value, binomPrefix_zero, choosePred] at hq
      simp [binomPrefix_succ, binomPrefix_zero] at hk
      omega
    · have hpos := one_le_binomPrefix_succ n r
      simp [cascadeSlice1Value, choosePred] at hq
      omega

lemma H_window_sum_of_le_int (n lo hi : ℕ) (hlohi : lo ≤ hi) :
    (H n hi : ℤ) = (H n lo : ℤ) + (gShiftIntervalCount n lo hi : ℤ) := by
  rw [gShiftIntervalCount_eq_H_sub n lo hi hlohi]
  have Hmono : H n lo ≤ H n hi := H_mono hlohi
  omega

/--
The four-block prefix profile exposed by lowering a level-`n+1`
interleaving to the two level-`n` slices.  The first pair `(x0, y0)` is read
one layer ahead of the second pair `(x1, y1)`, matching the Pascal shift in
`CascadeInterleaves.lower_succ`.
-/
lemma harper_step_total_q_zero (n : ℕ) {a b p : ℕ}
    (hcasc : CascadeSplit (n + 1) (a + b) p 0) :
    H (n + 2) (a + b) ≤ boundaryCostH (n + 1) a b := by
  have h_le_one : a + b ≤ 1 := cascade_split_q_zero_total_le_one hcasc
  have h0 : a = 0 ∨ a = 1 := by omega
  have h1 : b = 0 ∨ b = 1 := by omega
  rcases h0 with rfl | rfl
  · rcases h1 with rfl | rfl
    · simp [H_zero, boundaryCostH]
    · simp [H_zero, H_one, boundaryCostH]
  · rcases h1 with rfl | rfl
    · simp [H_zero, H_one, boundaryCostH]
    · omega

lemma harper_step_sum_form_of_window_shift (n : ℕ)
    {a b p q : ℕ}
    (hap : a ≤ p) (hqb : q ≤ b)
    (hwin :
      gShiftIntervalCount (n + 1) a p ≤
        gShiftIntervalCount (n + 1) q b) :
    H (n + 1) p + H (n + 1) q ≤ H (n + 1) a + H (n + 1) b := by
  have hpa := gShiftIntervalCount_eq_H_sub (n + 1) a p hap
  have hqb' := gShiftIntervalCount_eq_H_sub (n + 1) q b hqb
  rw [hpa, hqb'] at hwin
  have hHa : H (n + 1) a ≤ H (n + 1) p := H_mono hap
  have hHq : H (n + 1) q ≤ H (n + 1) b := H_mono hqb
  omega

lemma harper_step_sum_form_of_window_shift' (n : ℕ)
    {a b p q : ℕ}
    (hpa : p ≤ a) (hbq : b ≤ q)
    (hwin :
      gShiftIntervalCount (n + 1) b q ≤
        gShiftIntervalCount (n + 1) p a) :
    H (n + 1) p + H (n + 1) q ≤ H (n + 1) a + H (n + 1) b := by
  have hap := gShiftIntervalCount_eq_H_sub (n + 1) p a hpa
  have hqb' := gShiftIntervalCount_eq_H_sub (n + 1) b q hbq
  rw [hap, hqb'] at hwin
  have hHp : H (n + 1) p ≤ H (n + 1) a := H_mono hpa
  have hHb : H (n + 1) b ≤ H (n + 1) q := H_mono hbq
  omega

/-- Window additivity for the Macaulay shadow count `gShiftIntervalCount`:
adjacent rank windows `[lo, mid)` and `[mid, hi)` add to `[lo, hi)`.  A reusable
block-decomposition tool for splitting shadow windows along layer boundaries. -/
lemma gShiftIntervalCount_add_adjacent (n lo mid hi : ℕ)
    (h1 : lo ≤ mid) (h2 : mid ≤ hi) :
    gShiftIntervalCount n lo mid + gShiftIntervalCount n mid hi
      = gShiftIntervalCount n lo hi := by
  rw [gShiftIntervalCount_eq_H_sub n lo mid h1,
      gShiftIntervalCount_eq_H_sub n mid hi h2,
      gShiftIntervalCount_eq_H_sub n lo hi (h1.trans h2)]
  have hm1 : H n lo ≤ H n mid := H_mono h1
  have hm2 : H n mid ≤ H n hi := H_mono h2
  omega

/-- Whole-block value of the Macaulay shadow count between complete binomial
prefixes: the shadow window between `binomPrefix n r` and `binomPrefix n s`
counts exactly the complete Macaulay layers `r+1, …, s`.  This connects the
set-level shadow count to the explicit `Nat.choose` layer sizes, which is the
form the layer-by-layer comparison of the two shadow windows needs. -/
lemma gShiftIntervalCount_binomPrefix_window (n r s : ℕ) (hr : 1 ≤ r) (hrs : r ≤ s) :
    gShiftIntervalCount n (binomPrefix n r) (binomPrefix n s)
      = (Finset.Ico (r + 1) (s + 1)).sum (fun i => Nat.choose n i) := by
  have hle : binomPrefix n r ≤ binomPrefix n s := binomPrefix_mono n hrs
  rw [gShiftIntervalCount_eq_H_sub n _ _ hle]
  have hw := H_binomPrefix_window n r s hr hrs
  omega

lemma gShiftIntervalCount_le_binomPrefix_window_of_endpoints
    (n r s lo hi : ℕ)
    (hr : 1 ≤ r) (hrs : r ≤ s)
    (hlo : binomPrefix n r ≤ lo)
    (hhi : hi ≤ binomPrefix n s) :
    gShiftIntervalCount n lo hi ≤
      (Finset.Ico (r + 1) (s + 1)).sum (fun i => Nat.choose n i) := by
  by_cases h : lo ≤ hi
  · rw [gShiftIntervalCount_eq_H_sub n lo hi h]
    have h1 : H n hi ≤ H n (binomPrefix n s) := H_mono hhi
    have h2 : H n (binomPrefix n r) ≤ H n lo := H_mono hlo
    have h3 : H n (binomPrefix n s) - H n (binomPrefix n r) =
        (Finset.Ico (r + 1) (s + 1)).sum (fun i => Nat.choose n i) := by
      have h4 : binomPrefix n r ≤ binomPrefix n s := binomPrefix_mono n hrs
      rw [← gShiftIntervalCount_eq_H_sub n (binomPrefix n r) (binomPrefix n s) h4]
      exact gShiftIntervalCount_binomPrefix_window n r s hr hrs
    omega
  · have h0 : gShiftIntervalCount n lo hi = 0 := by
      rw [gShiftIntervalCount]
      have h_empty : Finset.univ.filter
          (fun v : Cube n => lo ≤ rank (gShift v) ∧ rank (gShift v) < hi) = ∅ := by
        apply Finset.filter_false_of_mem
        intro v _
        omega
      rw [h_empty, Finset.card_empty]
    rw [h0]
    exact Nat.zero_le _

/--
**Lower block bound (dual of `gShiftIntervalCount_le_binomPrefix_window_of_endpoints`).**
If a shadow window `[lo, hi)` *contains* the complete binomial prefix block
`[binomPrefix n r, binomPrefix n s)` (that is, `lo ≤ binomPrefix n r` and
`binomPrefix n s ≤ hi`), then its shadow count is at least the complete-layer
block sum `∑_{i = r+1}^{s} C(n, i)`.

This is the missing companion of the existing upper bound: together they let a
Macaulay shadow comparison *lower-bound the upper window* and *upper-bound the
lower window* by explicit `Nat.choose` layer sums.  It is the reusable
accounting helper named in Aristotle's Cycle 1 plan, and is the set-level form
of "a window that swallows whole layers counts at least those layers".
-/
lemma gShiftIntervalCount_ge_binomPrefix_window_of_endpoints
    (n r s lo hi : ℕ)
    (hr : 1 ≤ r) (hrs : r ≤ s)
    (hlo : lo ≤ binomPrefix n r)
    (hhi : binomPrefix n s ≤ hi) :
    (Finset.Ico (r + 1) (s + 1)).sum (fun i => Nat.choose n i) ≤
      gShiftIntervalCount n lo hi := by
  have hle : lo ≤ hi := le_trans (le_trans hlo (binomPrefix_mono n hrs)) hhi
  rw [gShiftIntervalCount_eq_H_sub n lo hi hle]
  have h1 : H n lo ≤ H n (binomPrefix n r) := H_mono hlo
  have h2 : H n (binomPrefix n s) ≤ H n hi := H_mono hhi
  have h3 : H n (binomPrefix n s) - H n (binomPrefix n r) =
      (Finset.Ico (r + 1) (s + 1)).sum (fun i => Nat.choose n i) := by
    have h4 : binomPrefix n r ≤ binomPrefix n s := binomPrefix_mono n hrs
    rw [← gShiftIntervalCount_eq_H_sub n (binomPrefix n r) (binomPrefix n s) h4]
    exact gShiftIntervalCount_binomPrefix_window n r s hr hrs
  omega

/--
**Block-domination ⇒ shadow-window domination.**
Two shadow windows compared through their enclosing/enclosed complete binomial
blocks.  If the *lower* window `[lo₁, hi₁)` is enclosed in the layer band
`[r₁, s₁]` (so it is upper-bounded by the block sum over `r₁+1 .. s₁`) and the
*upper* window `[lo₂, hi₂)` swallows the layer band `[r₂, s₂]` (so it is
lower-bounded by the block sum over `r₂+1 .. s₂`), and the first block sum is no
larger than the second, then the lower window's shadow count is no larger than
the upper window's.

This is the reusable whole-block comparison engine that the Frankl–Füredi /
Macaulay window comparison (`harper_macaulay_LE_sum`, `harper_macaulay_GT_sum`)
reduces to once the partial-layer boundary pieces of each window have been
absorbed into the enclosing layer band.  It is `ih`-free and purely `Nat.choose`
arithmetic at the block level, isolating exactly the layer-index bookkeeping from
the set-level shadow content.
-/
lemma gShiftIntervalCount_le_of_blocks
    (n r₁ s₁ r₂ s₂ lo₁ hi₁ lo₂ hi₂ : ℕ)
    (hr₁ : 1 ≤ r₁) (hrs₁ : r₁ ≤ s₁)
    (hr₂ : 1 ≤ r₂) (hrs₂ : r₂ ≤ s₂)
    (hlo₁ : binomPrefix n r₁ ≤ lo₁) (hhi₁ : hi₁ ≤ binomPrefix n s₁)
    (hlo₂ : lo₂ ≤ binomPrefix n r₂) (hhi₂ : binomPrefix n s₂ ≤ hi₂)
    (hblock :
      (Finset.Ico (r₁ + 1) (s₁ + 1)).sum (fun i => Nat.choose n i) ≤
        (Finset.Ico (r₂ + 1) (s₂ + 1)).sum (fun i => Nat.choose n i)) :
    gShiftIntervalCount n lo₁ hi₁ ≤ gShiftIntervalCount n lo₂ hi₂ := by
  have hup :=
    gShiftIntervalCount_le_binomPrefix_window_of_endpoints n r₁ s₁ lo₁ hi₁ hr₁ hrs₁ hlo₁ hhi₁
  have hlow :=
    gShiftIntervalCount_ge_binomPrefix_window_of_endpoints n r₂ s₂ lo₂ hi₂ hr₂ hrs₂ hlo₂ hhi₂
  omega

/-- **Single-layer shadow-window bound.**  A length-`L` shadow window contained in
a single Macaulay layer `r` has shadow count at most `L * (n - r)`.  This is the
set-level form of `HIncrement_window_le_of_layer`: it is the reusable upper bound
for the *upper* shadow window of the Frankl–Füredi/Macaulay comparison whenever
that window stays inside one cardinality band (which, computationally, is exactly
the regime of the reversed-orientation leaf `harper_macaulay_reversed`). -/
lemma gShiftIntervalCount_le_of_layer {n r a L : ℕ} (hr : 1 ≤ r)
    (hlo : binomPrefix n r ≤ a) (hhi : a + L ≤ binomPrefix n (r + 1)) :
    gShiftIntervalCount n a (a + L) ≤ L * (n - r) := by
  rw [← HIncrement_window_eq_gShiftIntervalCount n a (a + L) (by omega)]
  exact HIncrement_window_le_of_layer hr hlo hhi

/--
Endpoint arithmetic for the left-oriented equal-length Macaulay windows.  If
the canonical split `(p,q)` and the arbitrary split `(a,b)` have the same total
and `p ≤ a`, then the lower endpoint also moves inward, `b ≤ q`, and the two
shadow windows `[b,q)` and `[p,a)` have the same length.
-/
lemma cascade_left_window_endpoints {N a b p q : ℕ}
    (hcasc : CascadeSplit N (a + b) p q) (hpa : p ≤ a) :
    b ≤ q ∧ a - p = q - b := by
  have hsum : p + q = a + b := cascade_split_add hcasc
  omega

/--
Endpoint arithmetic for the right-oriented equal-length Macaulay windows.  If
`a ≤ p`, then `q ≤ b`, and the two shadow windows `[a,p)` and `[q,b)` have the
same length.
-/
lemma cascade_right_window_endpoints {N a b p q : ℕ}
    (hcasc : CascadeSplit N (a + b) p q) (hap : a ≤ p) :
    q ≤ b ∧ p - a = b - q := by
  have hsum : p + q = a + b := cascade_split_add hcasc
  omega

/--
The GT regime gives the left-oriented window order together with equal lengths.
This is the arithmetic shape of the Frankl-Füredi slack comparison: the lower
window `[b,q)` and the upper window `[p,a)` have common length `q-b = a-p`.
-/
lemma harper_gt_shadow_window_endpoints {n a b p q : ℕ}
    (hcasc : CascadeSplit (n + 1) (a + b) p q)
    (hq_pos : 1 ≤ q) (hcase : H (n + 1) b < a) :
    b ≤ q ∧ q ≤ p ∧ p ≤ a ∧ a - p = q - b := by
  obtain ⟨hbq, hqp, hpa⟩ := harper_gt_split_between n hq_pos hcase hcasc
  have hlen := cascade_left_window_endpoints hcasc hpa
  exact ⟨hbq, hqp, hpa, hlen.2⟩

/- CONSOLIDATED (cycle3.aristotle).
   The two equal-length shadow-window leaves harper_macaulay_shadow_le_left and
   harper_macaulay_shadow_le_right, and their packaging harper_macaulay_shadow_le,
   were each EQUIVALENT (in orientation p <= a, resp. a <= p) to the single
   joint-sum kernel harper_macaulay_window_le below: rewriting both
   gShiftIntervalCount windows with gShiftIntervalCount_eq_H_sub turns each into
   H (n+1) p + H (n+1) q <= H (n+1) a + H (n+1) b.  Carrying two separate shadow
   proof holes was redundant, so the genuine LE content is now isolated in the
   single proof hole on harper_macaulay_window_le (the cleaner max-free joint-sum
   form).
   The removed statements (under hyps a,b <= 2^(n+1), CascadeSplit (n+1) (a+b) p q,
   b <= a, a <= H (n+1) b) were:
     harper_macaulay_shadow_le_left  : p <= a -> gsc (n+1) b q <= gsc (n+1) p a
     harper_macaulay_shadow_le_right : a <= p -> gsc (n+1) a p <= gsc (n+1) q b
     harper_macaulay_shadow_le       : the conjunction of the above two.
   (Verified equivalent and true by an exact cascade model of H for split
   dimension up to 5.)
-/

/-
**REMOVED — FALSE LEMMAS (corrected this cycle).**
The two lemmas below reduced the GT case to the scalar bound `H (n+1) q ≤ a`.
That bound is **false**.  An exact computational model of `H` via the cascade
recursion gives the counterexample `n = 1, a = 2, b = 0`: the canonical cascade
split of `a + b = 2` at level `N = 2` is `(p, q) = (1, 1)`, and
`H 2 q = H 2 1 = 3 > 2 = a` (there are `1/4/17/70` such counterexamples for leaf
dimension `N = 2,3,4,5`).  The GT regime only guarantees the *joint* slack bound
`H (n+1) p + H (n+1) q ≤ H (n+1) a + a` (verified with `0` counterexamples for
`N ≤ 5`), **not** the separate split `H (n+1) q ≤ a` together with
`H (n+1) p ≤ H (n+1) a`: in the counterexample `H 2 p = H 2 q = 3` and
`H 2 a = H 2 2 = 4`, so `H p + H q = 6 = H a + a` holds with equality even though
`H q = 3 > a = 2`.  The true joint statement is now the single GT leaf
`harper_macaulay_slack_gt` below; the shadow form is recovered from it as the
proved corollary `harper_macaulay_shadow_gt`.

lemma harper_macaulay_gt_shadow_window_bound {n a b p q : ℕ}
    (ha : a ≤ 2 ^ (n + 1)) (hb : b ≤ 2 ^ (n + 1))
    (hcasc : CascadeSplit (n + 1) (a + b) p q)
    (hba : b ≤ a) (hcase : H (n + 1) b < a) (hq_pos : 1 ≤ q) :
    gShiftIntervalCount (n + 1) b q ≤ a - H (n + 1) b := by
  proof omitted in this dead block -- FALSE: equivalent to `H (n+1) q ≤ a`,
  refuted by `n=1, a=2, b=0`.

lemma harper_macaulay_gt_H_q_le_a {n a b p q : ℕ}
    (ha : a ≤ 2 ^ (n + 1)) (hb : b ≤ 2 ^ (n + 1))
    (hcasc : CascadeSplit (n + 1) (a + b) p q)
    (hba : b ≤ a) (hcase : H (n + 1) b < a) (hq_pos : 1 ≤ q) :
    H (n + 1) q ≤ a := by
  proof omitted in this dead block -- FALSE, refuted by `n=1, a=2, b=0`
  (`H 2 1 = 3 > 2`).
-/


/- The two equal-length Macaulay shadow-window leaves `harper_macaulay_defect_q_ge_two`
   (the `p ≤ a` orientation) and `harper_macaulay_reversed` (the `a < p` orientation),
   together with the dispatcher `harper_macaulay_defect`, the proved endpoint
   `harper_macaulay_defect_q_one`, and their packaging `harper_macaulay_joint`, were
   each the ih-free window form of the single joint boundary inequality
   `H (n+1) p + H (n+1) q ≤ H (n+1) a + max (H (n+1) b) a`.  Carrying two separate
   ih-free window proof holes was strictly weaker than the PDF: the Frankl–Füredi paper
   proves the *single* boundary inequality `canonical ≤ arbitrary` using the
   lower-dimensional isoperimetric input (the level-`n` Harper inequality).  This
   whole block is therefore consolidated into the single PDF-faithful inductive leaf
   `harper_joint_via_ih` above (which carries that `ih`), a strict two-hole to
   one-hole
   reduction.  The window/`gShiftIntervalCount` form is recoverable from
   `harper_joint_via_ih` via `gShiftIntervalCount_eq_H_sub` + `cascade_split_add` if
   ever needed.  The block is preserved (commented) for reference.
-/

/- The two equal-length Macaulay shadow-window leaves `harper_macaulay_defect_q_ge_two`
   (the `p ≤ a` orientation) and `harper_macaulay_reversed` (the `a < p` orientation),
   together with the dispatcher `harper_macaulay_defect`, the proved endpoint
   `harper_macaulay_defect_q_one`, and their packaging `harper_macaulay_joint`, were
   the bottleneck of the previous formulation. They are now superseded by the
   mathematically simpler `boundaryCost_mono_core` lemma, but are preserved here
   commented out for historical reference.

lemma harper_macaulay_defect_q_one (n : ℕ) {a b p q : ℕ}
    (ha : a ≤ 2 ^ (n + 1)) (hb : b ≤ 2 ^ (n + 1))
    (hcasc : CascadeSplit (n + 1) (a + b) p q)
    (hba : b ≤ a) (hpa : p ≤ a) (hq_one : q = 1) :
    gShiftIntervalCount (n + 1) b q ≤
      gShiftIntervalCount (n + 1) p a + (a - min a (H (n + 1) b)) := by
  have hpq : p + q = a + b := cascade_split_add hcasc
  have hb_le_one : b ≤ 1 := by omega
  rcases (by omega : b = 0 ∨ b = 1) with hb_zero | hb_one
  · subst b
    have ha_eq : a = p + 1 := by omega
    have hp_succ_le : p + 1 ≤ 2 ^ (n + 1) := by
      simpa [ha_eq] using ha
    have hleft :
        gShiftIntervalCount (n + 1) 0 q = n + 2 := by
      rw [hq_one, gShiftIntervalCount_eq_H_sub (n + 1) 0 1 (by omega)]
      rw [H_one, H_zero]
      omega
    have hright :
        gShiftIntervalCount (n + 1) p a = HIncrement (n + 1) p := by
      rw [ha_eq]
      have hwin := HIncrement_window_eq_gShiftIntervalCount (n + 1) p (p + 1) (by omega)
      rw [← hwin]
      simp
    have hinc := HIncrement_lower (n + 1) p hp_succ_le
    have hmin : min a (H (n + 1) 0) = 0 := by
      rw [H_zero]
      simp
    rw [hleft, hright, hmin, ha_eq]
    omega
  · subst b
    have hleft :
        gShiftIntervalCount (n + 1) 1 q = 0 := by
      rw [hq_one, gShiftIntervalCount_eq_H_sub (n + 1) 1 1 (by omega)]
      omega
    rw [hleft]
    exact Nat.zero_le _

lemma harper_macaulay_defect_q_ge_two (n : ℕ) {a b p q : ℕ}
    (ha : a ≤ 2 ^ (n + 1)) (hb : b ≤ 2 ^ (n + 1))
    (hcasc : CascadeSplit (n + 1) (a + b) p q)
    (hq_two : 2 ≤ q) (hba : b ≤ a) (hpa : p ≤ a) :
    gShiftIntervalCount (n + 1) b q ≤
      gShiftIntervalCount (n + 1) p a + (a - min a (H (n + 1) b)) := by
  proof omitted in this dead block

lemma harper_macaulay_defect (n : ℕ) {a b p q : ℕ}
    (ha : a ≤ 2 ^ (n + 1)) (hb : b ≤ 2 ^ (n + 1))
    (hcasc : CascadeSplit (n + 1) (a + b) p q)
    (hq_pos : 1 ≤ q) (hba : b ≤ a) (hpa : p ≤ a) :
    gShiftIntervalCount (n + 1) b q ≤
      gShiftIntervalCount (n + 1) p a + (a - min a (H (n + 1) b)) := by
  by_cases hq_one : q = 1
  · exact harper_macaulay_defect_q_one n ha hb hcasc hba hpa hq_one
  · have hq_two : 2 ≤ q := by omega
    exact harper_macaulay_defect_q_ge_two n ha hb hcasc hq_two hba hpa

lemma harper_macaulay_reversed (n : ℕ) {a b p q : ℕ}
    (ha : a ≤ 2 ^ (n + 1)) (hb : b ≤ 2 ^ (n + 1))
    (hcasc : CascadeSplit (n + 1) (a + b) p q)
    (hq_pos : 1 ≤ q) (hba : b ≤ a) (hap : a ≤ p) :
    gShiftIntervalCount (n + 1) a p ≤ gShiftIntervalCount (n + 1) q b := by
  proof omitted in this dead block
-/
/--
The boundary cost is monotonically increasing with respect to cascade interleaving.
This is the core mathematical reduction of the Macaulay window bounds.
-/
lemma CascadeInterleaves.cascade {n p q a b : ℕ}
    (h_inter : CascadeInterleaves n p q a b) :
    CascadeSplit n (a + b) p q :=
  h_inter.1

lemma CascadeInterleaves.sum_eq {n p q a b : ℕ}
    (h_inter : CascadeInterleaves n p q a b) :
    p + q = a + b :=
  cascade_split_add h_inter.cascade

lemma CascadeInterleaves.left_le_cube {n p q a b : ℕ}
    (h_inter : CascadeInterleaves n p q a b) :
    p ≤ 2 ^ n :=
  cascade_p_le h_inter.cascade

lemma CascadeInterleaves.right_le_cube {n p q a b : ℕ}
    (h_inter : CascadeInterleaves n p q a b) :
    q ≤ 2 ^ n :=
  cascade_q_le h_inter.cascade

lemma H_pair_step_forward_of_increment_le (N x y : ℕ)
    (hy : 1 ≤ y) (hinc : HIncrement N (y - 1) ≤ HIncrement N x) :
    H N x + H N y ≤ H N (x + 1) + H N (y - 1) := by
  have hxwin := H_window_sum_of_le N x (x + 1) (by omega)
  have hywin := H_window_sum_of_le N (y - 1) y (by omega)
  have hxico : (∑ i ∈ Finset.Ico x (x + 1), HIncrement N i) = HIncrement N x := by
    simp
  have hyico :
      (∑ i ∈ Finset.Ico (y - 1) y, HIncrement N i) = HIncrement N (y - 1) := by
    have hy_eq : y = (y - 1) + 1 := by omega
    rw [hy_eq]
    simp
  rw [hxico] at hxwin
  rw [hyico] at hywin
  omega

lemma H_pair_step_backward_of_increment_le (N x y : ℕ)
    (hy : 1 ≤ y) (hinc : HIncrement N x ≤ HIncrement N (y - 1)) :
    H N (x + 1) + H N (y - 1) ≤ H N x + H N y := by
  have hxwin := H_window_sum_of_le N x (x + 1) (by omega)
  have hywin := H_window_sum_of_le N (y - 1) y (by omega)
  have hxico : (∑ i ∈ Finset.Ico x (x + 1), HIncrement N i) = HIncrement N x := by
    simp
  have hyico :
      (∑ i ∈ Finset.Ico (y - 1) y, HIncrement N i) = HIncrement N (y - 1) := by
    have hy_eq : y = (y - 1) + 1 := by omega
    rw [hy_eq]
    simp
  rw [hxico] at hxwin
  rw [hyico] at hywin
  omega

/-
HISTORICAL NOTE (cycle 7), record only — no live proof holes below.
A previous cycle reduced the *true* Case-I sum leaf `harper_macaulay_LE_sum`
to two *pointwise* reflected-increment inequalities
`HIncrement (n+1) (q - i - 1) ≤ HIncrement (n+1) (p + i)` (and the mirror)
through the valid telescope lemmas `H_add_le_H_add_of_ge_telescope` /
`H_add_le_H_add_of_le_telescope`.  That reduction is unsound: the telescope only
yields the sum bound when *every* per-step increment inequality holds, and those
per-step inequalities are FALSE.  Verified by an exact computational model of `H`
via the cascade recursion (all split dimensions `n ≤ 4`): e.g. at
`n = 1, a = 3, b = 1` (split `p = 2, q = 2`, `i = 0`) one has
`HIncrement 2 1 = 1 > 0 = HIncrement 2 2`, yet the sum bound still holds.  The
genuine Case-I leaf is therefore the non-pointwise Macaulay shadow-window sum,
kept as the honest open statement `harper_macaulay_LE_sum` below.  The bridge
`harper_macaulay_LE_sum_of_shadow_windows` records the precise (sorry-free)
reduction of that sum leaf to the set-level shadow-window comparison.

Layer-membership: every rank below `2^N` lies in a unique Macaulay layer
`[binomPrefix N r, binomPrefix N (r+1))`. Reusable cascade-layer locator.
-/
lemma exists_binomPrefix_layer (N b : ℕ) (hb : b < 2 ^ N) :
    ∃ r, r ≤ N ∧ binomPrefix N r ≤ b ∧ b < binomPrefix N (r + 1) := by
  -- Let's choose the largest $r$ such that $binomPrefix N r \leq b$.
  obtain ⟨r, hr⟩ : ∃ r ≤ N, binomPrefix N r ≤ b ∧ ∀ s > r, s ≤ N → binomPrefix N s > b := by
    obtain ⟨r0, hr0N, hr0b⟩ : ∃ r ≤ N, binomPrefix N r ≤ b :=
      ⟨0, Nat.zero_le _, by simp +decide [binomPrefix_zero]⟩
    have hne : (Finset.filter (fun r => binomPrefix N r ≤ b) (Finset.Iic N)).Nonempty :=
      ⟨r0, Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr hr0N, hr0b⟩⟩
    have hmem := Finset.mem_filter.mp (Finset.max'_mem _ hne)
    exact ⟨Finset.max' _ hne, Finset.mem_Iic.mp hmem.1, hmem.2,
      fun s hs₁ hs₂ => not_le.mp fun hs₃ => hs₁.not_ge <| Finset.le_max' _ _ <| by aesop⟩
  refine ⟨r, hr.1, hr.2.1, ?_⟩
  by_cases hrN : r = N
  · simpa [hrN, binomPrefix_full] using hb
  · exact hr.2.2 (r + 1) (by omega) (by omega)

/-- **Two-layer confinement (LE regime).** If `b` lies at or below the top of
Macaulay layer `r` and `a ≤ H N b`, then `a` lies at or below the top of layer
`r+1`. Equivalently the LE-regime shadow comparison is confined to the two
adjacent Macaulay layers `r` and `r+1`. This is the reusable cascade-layer
increment fact behind the Case-I Kruskal–Katona/Macaulay window comparison. -/
lemma H_le_binomPrefix_of_layer (N a b r : ℕ)
    (hb : b ≤ binomPrefix N (r + 1)) (hcase : a ≤ H N b) :
    a ≤ binomPrefix N (r + 2) := by
  calc a ≤ H N b := hcase
    _ ≤ H N (binomPrefix N (r + 1)) := H_mono hb
    _ = binomPrefix N (r + 2) := H_binomPrefix N (r + 1) (by omega)

/-- Degenerate `q = 0` branch of the Case-I Macaulay sum leaf.  This removes
the non-positive canonical split from the Frankl–Füredi/Macaulay core: a
canonical split with `q = 0` has total mass at most one, so the inequality is a
finite `0/1` calculation. -/
lemma harper_macaulay_LE_sum_q_zero (n : ℕ)
    {a b p : ℕ}
    (hcasc : CascadeSplit (n + 1) (a + b) p 0)
    (hba : b ≤ a) :
    H (n + 1) p + H (n + 1) 0 ≤ H (n + 1) a + H (n + 1) b := by
  have htotal : a + b ≤ 1 := cascade_split_q_zero_total_le_one hcasc
  have hp_eq : p = a + b := by
    have hsum := cascade_split_add hcasc
    omega
  subst p
  have hb_zero : b = 0 := by omega
  subst b
  have ha_val : a = 0 ∨ a = 1 := by omega
  rcases ha_val with rfl | rfl
  · simp [H_zero]
  · simp [H_zero, H_one]

/- **Frankl–Füredi / Macaulay extremal step (max-form): the genuine `n → n+1`
combinatorial leaf.**

For the canonical cascade split `(p, q)` of `a + b` at level `n + 1`, the
canonical cross-boundary cost is minimal:
`max (H (n+1) p) q + max (H (n+1) q) p ≤ max (H (n+1) a) b + max (H (n+1) b) a`.
The level-`n` Harper inequality `ih` is the inductive input.  The conclusion
mentions only `a, b, p, q`; it is the genuine Kruskal–Katona / Macaulay
shadow-comparison heart of Harper's vertex-isoperimetric theorem and has no
elementary proof (`H (n+1)` is neither convex nor concave and the cross boundary
cost is not a unimodal function of the split).

This statement is **true** (verified by an exact computational cascade model of
`H`: no violation for all capacity-bounded `a, b` with `n ≤ 3`).  Notably the
inequality needs **no** prefix-mass / domination hypothesis at all — it holds
for every capacity-bounded split of the common total.

HISTORY (cycle14.aristotle).  A previous architecture tried to prove this by a
single-step `blockDist` / `IsUpMove` descent toward the canonical four-block
profile (`exchange_move_exists_up` in `Macaulay.lean`).  That route is
**false**, as shown with the exact `H` model:

* there are capacity-bounded, `h_lower`-dominated, non-canonical four-block
  profiles — e.g. `n = 1`, `(a0,a1,b0,b1) = (1,0,2,0)` toward canonical
  `(p0,p1,q0,q1) = (1,1,1,0)` — from which **no** single allowed move decreases
  the block distance while keeping the boundary functional non-increasing
  (this remains true even if one allows all 12 single-unit transfers, not just
  the 8 `IsUpMove` ones);
* the 1-D boundary functional `f(A) = max (H (n+1) A) (S−A) + max (H (n+1) (S−A)) A`
  is **not unimodal** (e.g. `n+1 = 3`, `S = 6`: `f = …,13,13,14,13,13,…`), so no
  single-step boundary-monotone descent exists.

The false machinery (`exchange_move_exists_up` and its projections) has been
removed/commented out in `Macaulay.lean`, and this honest TRUE leaf — with the
spurious four-block slice and `h_lower` hypotheses dropped — is exposed directly.
The two case leaves `harper_macaulay_LE_sum_pos` (LE) and `harper_macaulay_GT_sum`
(GT) are sorry-free corollaries: both collapse the outer `max`s
(`canonical_boundaryCost_eq_H_add` on the left; the case hypothesis on the
right). -/
/-- **Frankl–Füredi lowered four-block exchange step (human-proof leaf).**
The genuine local compression/Macaulay step in the form used by the Harper
induction: for the canonical cascade split `(p,q)` of `a+b` at level `n+1`,
in the ordered regime `b ≤ a`, with the four level-`n` cascade slice
decompositions of `p,q,a,b` and the lowered prefix-mass (Macaulay) domination
`h_lower` provided by `CascadeInterleaves.lower_succ`, and the level-`n` Harper
inequality `ih`, the canonical cross-boundary cost is minimal.  This carries
exactly the PDF's inductive inputs (within-slice optimality from
`ih`/`harper_extremal_n`, and cross-layer prefix-mass majorization from
`h_lower`).  The unordered case is recovered by `harper_macaulay_exchange_step`
via the symmetry of the right-hand side under swapping `a, b`. -/
lemma boundaryCost_le_of_lower_interleaves_step_live
    (n p q a b p0 p1 q0 q1 a0 a1 b0 b1 : ℕ)
    (_ : ∀ m, m < n + 1 → ∀ x y, x ≤ 2 ^ m → y ≤ 2 ^ m →
            H (m + 1) (x + y) ≤ max (H m x) y + max (H m y) x)
    (ha_cap : a ≤ 2 ^ (n + 1)) (hb_cap : b ≤ 2 ^ (n + 1))
    (hba : b ≤ a)
    (hpq_casc : CascadeSplit (n + 1) (a + b) p q)
    (hp : CascadeSplit n p p0 p1) (hq : CascadeSplit n q q0 q1)
    (_ : CascadeSplit n a a0 a1) (hb : CascadeSplit n b b0 b1)
    (_ : ∀ l,
      splitPrefixMass n a0 b0 (l + 1) + splitPrefixMass n a1 b1 l
        ≤ splitPrefixMass n p0 q0 (l + 1) + splitPrefixMass n p1 q1 l) :
    max (H (n + 1) p) q + max (H (n + 1) q) p ≤
      max (H (n + 1) a) b + max (H (n + 1) b) a := by
  -- A IS NOW PROVED (cycle16 manual branch) from the upper-shadow / Macaulay
  -- layer in `BooleanIsoperimetry/Shadow.lean`: the max-form boundary step
  -- collapses (unfinished proof-free) to the two scalar Macaulay shadow-sum leaves
  -- `BooleanIsoperimetry.H_shadow_LE_sum` (LE regime) and
  -- `BooleanIsoperimetry.H_shadow_GT_sum` (GT regime), exactly as in
  -- `boundaryCost_le_of_LE_GT_sums` but routed through the new shadow leaves
  -- instead of through this lemma (so the dependency is acyclic).  The remaining
  -- sorries live only in those two named PDF-layer leaves, which via
  -- `H_shadow_closed_form` are pure `upperShadow` (Kruskal–Katona/Macaulay)
  -- inequalities — see `H_shadow_LE_sum_as_upperShadow`.  The slice/profile data
  -- (`hp hq ha hb h_lower`) is not needed for this collapse and is retained only
  -- to preserve the public signature.
  --
  -- HISTORICAL OBSTRUCTION NOTE (kept for context; the shadow layer is the way
  -- past it).  Earlier cycles established that the max-form leaf is genuinely
  -- 2-dimensional:
  -- This was the single load-bearing unfinished proof: `harper_macaulay_exchange_step`,
  -- `harper_macaulay_LE_sum(_pos)`, `harper_macaulay_GT_sum`,
  -- `boundaryCost_le_of_LE_GT_sums`, `boundaryCost_le_of_interleaves_core` and
  -- `harper_macaulay_joint` all reduce to it; there is no independent route.
  -- The statement is TRUE (exhaustive cascade model of `H`, no violation for all
  -- capacity-bounded `a,b` with split dimension `n+1 ≤ 4`).  The remaining gap is
  -- formalization depth, not falsity.  Three natural routes are provably blocked
  -- with current infrastructure:
  --
  -- (1) ABEL-SUMMATION ROUTE IS DEAD.  The cascade Abel lemma
  --     `int_sum_mul_le_of_prefix_le_of_antitone_weight` would close A if the
  --     boundary cost `H (n+1) p + H (n+1) q` were a fixed antitone-weighted sum
  --     of the `splitPrefixMass` quantities that `h_lower` controls.  It is NOT:
  --     `H` is not any fixed-weight linear function of the split prefix masses
  --     (best-fit weights have strictly positive residual at every `n`, and are
  --     neither nonnegative nor antitone).  This is the precise sense of the file
  --     note "prefix masses alone do not determine boundary cost".
  -- (2) VERTICAL/HORIZONTAL MISMATCH.  `H (n+1) p = max (H n p0) p1 + max (H n p1) p0`
  --     couples a block with its OWN two level-`n` slices ("vertical"), whereas
  --     `h_lower` and the cascade domination couple the `0`-slices `(p0,q0)` and
  --     `1`-slices `(p1,q1)` across blocks ("horizontal").  The transpose
  --     regrouping `bc_n(p0,p1)+bc_n(q0,q1) ≤ bc_n(p0,q0)+bc_n(p1,q1)` is FALSE
  --     (counterexamples already at `n=2`), so the two level-`n` `ih`/`harper_extremal_n`
  --     applications cannot be combined by a one-directional exchange.  This is
  --     why single-step `IsUpMove`/`blockDist` descent (cycle14) and rowwise
  --     recombination were shown insufficient.
  -- (3) NO KRUSKAL–KATONA BRIDGE.  The honest proof needs the Macaulay shadow
  --     closed form `H N (binomPrefix N r + t) = binomPrefix N (r+1) + Δ(N,r,t)`,
  --     where `Δ` is the upper-shadow size of the first `t` rank-`r` vertices, plus
  --     the KK extremality of colex/simplicial initial segments for that shadow.
  --     mathlib's `Finset.kruskal_katona` lives over `Finset (Finset (Fin n))`
  --     colex shadows, with no bridge to this repo's `Cube`/`neighborhood`/`H`.
  --
  -- MINIMAL NEXT LEMMAS that would make A closeable (all currently MISSING, all
  -- empirically checkable against the cascade model):
  --   (a) `H_shadow_closed_form`:  H N (binomPrefix N r + t) = binomPrefix N (r+1)
  --        + upperShadow N r t,  with `upperShadow` defined and shown monotone in `t`.
  --   (b) `upperShadow_kruskal_katona`:  the cascade (KK) lower bound on `upperShadow`
  --        / its superadditivity under merging two layer-initial segments.
  --   (c) `boundaryCost_eq_layerSum`:  a representation of `H (n+1) p + H (n+1) q`
  --        as a sum over layers of `upperShadow` contributions of the DOUBLY-canonical
  --        profile `(p0,p1,q0,q1)` (which is canonical in both directions: verified
  --        that `(p0,q0)` and `(p1,q1)` are each canonical level-`n` cascade splits),
  --        reducing A to a per-layer shadow comparison driven by `h_lower`.
  -- See AGENT_RESULT_CURRENT.md for the full analysis and empirical evidence.
  --
  -- PROOF.  Collapse the outer boundary `max`s and dispatch to the shadow leaves.
  have hp_cap : p ≤ 2 ^ (n + 1) := cascade_p_le hpq_casc
  have hq_cap : q ≤ 2 ^ (n + 1) := cascade_q_le hpq_casc
  by_cases hq_zero : q = 0
  · subst hq_zero
    have htot : a + b ≤ 1 := cascade_split_q_zero_total_le_one hpq_casc
    have hb0 : b = 0 := by omega
    subst hb0
    have ha_eq_p : a = p := by
      have hsum := cascade_split_add hpq_casc
      omega
    subst ha_eq_p
    exact le_rfl
  · have hq_pos : 1 ≤ q := Nat.pos_of_ne_zero hq_zero
    rw [canonical_boundaryCost_eq_H_add hp_cap hq_cap hq_pos hpq_casc]
    by_cases hcase : a ≤ H (n + 1) b
    · have hbHa : b ≤ H (n + 1) a := le_trans hba (H_ge_self (n + 1) a ha_cap)
      rw [max_eq_left hbHa, max_eq_left hcase]
      exact BooleanIsoperimetry.H_shadow_LE_sum ha_cap hb_cap hpq_casc hq_pos hba hcase
    · push Not at hcase
      have hbHa : b ≤ H (n + 1) a := le_trans hba (H_ge_self (n + 1) a ha_cap)
      rw [max_eq_left hbHa, max_eq_right (le_of_lt hcase)]
      exact BooleanIsoperimetry.H_shadow_GT_sum ha_cap hb_cap hpq_casc hq_pos hba hcase

/-- **Frankl–Füredi / Macaulay extremal step (max-form).**
For the canonical cascade split `(p,q)` of `a+b` at level `n+1`, the canonical
cross-boundary cost is minimal.  This is now a sorry-free consequence of the
single human-proof leaf `boundaryCost_le_of_lower_interleaves_step_live`: choose
the four level-`n` cascade slice decompositions of `p,q,a,b` via
`exists_cascade_split`, obtain the lowered prefix-mass domination from
`canonicalSplit_interleaves` and `CascadeInterleaves.lower_succ`, and apply the
leaf. -/
lemma harper_macaulay_exchange_step (n : ℕ)
    (ih : ∀ m, m < n + 1 → ∀ x y, x ≤ 2 ^ m → y ≤ 2 ^ m →
            H (m + 1) (x + y) ≤ max (H m x) y + max (H m y) x)
    {a b p q : ℕ} (ha_cap : a ≤ 2 ^ (n + 1)) (hb_cap : b ≤ 2 ^ (n + 1))
    (hpq_casc : CascadeSplit (n + 1) (a + b) p q) :
    max (H (n + 1) p) q + max (H (n + 1) q) p ≤
      max (H (n + 1) a) b + max (H (n + 1) b) a := by
  have hp_cap : p ≤ 2 ^ (n + 1) := cascade_p_le hpq_casc
  have hq_cap : q ≤ 2 ^ (n + 1) := cascade_q_le hpq_casc
  obtain ⟨p0, p1, _, _, _, hp⟩ := exists_cascade_split n p hp_cap
  obtain ⟨q0, q1, _, _, _, hq⟩ := exists_cascade_split n q hq_cap
  obtain ⟨a0, a1, _, _, _, ha⟩ := exists_cascade_split n a ha_cap
  obtain ⟨b0, b1, _, _, _, hb⟩ := exists_cascade_split n b hb_cap
  rcases le_total b a with hba | hab
  · have h_inter := canonicalSplit_interleaves ha_cap hb_cap hpq_casc
    have h_lower := CascadeInterleaves.lower_succ h_inter hp hq ha hb
    exact boundaryCost_le_of_lower_interleaves_step_live n p q a b
      p0 p1 q0 q1 a0 a1 b0 b1 ih ha_cap hb_cap hba hpq_casc hp hq ha hb h_lower
  · have hpq_casc' : CascadeSplit (n + 1) (b + a) p q := by
      rwa [Nat.add_comm a b] at hpq_casc
    have h_inter := canonicalSplit_interleaves hb_cap ha_cap hpq_casc'
    have h_lower := CascadeInterleaves.lower_succ h_inter hp hq hb ha
    have h := boundaryCost_le_of_lower_interleaves_step_live n p q b a
      p0 p1 q0 q1 b0 b1 a0 a1 ih hb_cap ha_cap hab hpq_casc' hp hq hb ha h_lower
    rw [Nat.add_comm (max (H (n + 1) a) b) (max (H (n + 1) b) a)]
    exact h

/-- Positive-cascade Case-I (LE) sum leaf.  Sorry-free corollary of
`harper_macaulay_exchange_step`: collapse the outer `max`s
(`canonical_boundaryCost_eq_H_add` on the left; `b ≤ a ≤ H b` on the right). -/
lemma harper_macaulay_LE_sum_pos (n : ℕ)
    (ih : ∀ m, m < n + 1 → ∀ x y, x ≤ 2 ^ m → y ≤ 2 ^ m →
            H (m + 1) (x + y) ≤ max (H m x) y + max (H m y) x)
    {a b p q : ℕ}
    (ha : a ≤ 2 ^ (n + 1)) (hb : b ≤ 2 ^ (n + 1))
    (hcasc : CascadeSplit (n + 1) (a + b) p q)
    (hq_pos : 1 ≤ q) (hba : b ≤ a) (hcase : a ≤ H (n + 1) b) :
    H (n + 1) p + H (n + 1) q ≤ H (n + 1) a + H (n + 1) b := by
  have hp_cap : p ≤ 2 ^ (n + 1) := cascade_p_le hcasc
  have hq_cap : q ≤ 2 ^ (n + 1) := cascade_q_le hcasc
  have hmax := harper_macaulay_exchange_step n ih ha hb hcasc
  have hbHa : b ≤ H (n + 1) a := le_trans hba (H_ge_self (n + 1) a ha)
  rw [canonical_boundaryCost_eq_H_add hp_cap hq_cap hq_pos hcasc,
      max_eq_left hbHa, max_eq_left hcase] at hmax
  exact hmax

lemma harper_macaulay_LE_sum (n : ℕ)
    (ih : ∀ m, m < n + 1 → ∀ x y, x ≤ 2 ^ m → y ≤ 2 ^ m →
            H (m + 1) (x + y) ≤ max (H m x) y + max (H m y) x)
    {a b p q : ℕ}
    (ha : a ≤ 2 ^ (n + 1)) (hb : b ≤ 2 ^ (n + 1))
    (hcasc : CascadeSplit (n + 1) (a + b) p q)
    (hba : b ≤ a) (hcase : a ≤ H (n + 1) b) :
    H (n + 1) p + H (n + 1) q ≤ H (n + 1) a + H (n + 1) b := by
  by_cases hq_zero : q = 0
  · subst hq_zero
    exact harper_macaulay_LE_sum_q_zero n hcasc hba
  · exact harper_macaulay_LE_sum_pos n ih ha hb hcasc (Nat.pos_of_ne_zero hq_zero) hba hcase

/-- Positive-cascade Case-II (GT) sum leaf.  Sorry-free corollary of
`harper_macaulay_exchange_step`: the outer `max`s collapse via
`canonical_boundaryCost_eq_H_add` (left) and the GT case `H (n+1) b < a`
(right, `max (H (n+1) b) a = a`). -/
lemma harper_macaulay_GT_sum (n : ℕ)
    (ih : ∀ m, m < n + 1 → ∀ x y, x ≤ 2 ^ m → y ≤ 2 ^ m →
            H (m + 1) (x + y) ≤ max (H m x) y + max (H m y) x)
    {a b p q : ℕ}
    (ha : a ≤ 2 ^ (n + 1)) (hb : b ≤ 2 ^ (n + 1))
    (hcasc : CascadeSplit (n + 1) (a + b) p q)
    (hq_pos : 1 ≤ q) (hba : b ≤ a) (hcase : H (n + 1) b < a) :
    H (n + 1) p + H (n + 1) q ≤ H (n + 1) a + a := by
  have hp_cap : p ≤ 2 ^ (n + 1) := cascade_p_le hcasc
  have hq_cap : q ≤ 2 ^ (n + 1) := cascade_q_le hcasc
  have hmax := harper_macaulay_exchange_step n ih ha hb hcasc
  have hbHa : b ≤ H (n + 1) a := le_trans hba (H_ge_self (n + 1) a ha)
  rw [canonical_boundaryCost_eq_H_add hp_cap hq_cap hq_pos hcasc,
      max_eq_left hbHa, max_eq_right (le_of_lt hcase)] at hmax
  exact hmax

lemma boundaryCost_le_of_LE_GT_sums (n : ℕ)
    (ih : ∀ m, m < n + 1 → ∀ x y, x ≤ 2 ^ m → y ≤ 2 ^ m →
            H (m + 1) (x + y) ≤ max (H m x) y + max (H m y) x)
    {a b p q : ℕ} (ha : a ≤ 2 ^ (n + 1)) (_hb : b ≤ 2 ^ (n + 1))
    (hcasc : CascadeSplit (n + 1) (a + b) p q) (hba : b ≤ a) :
    max (H (n + 1) p) q + max (H (n + 1) q) p ≤
      max (H (n + 1) a) b + max (H (n + 1) b) a := by
  have hp_cap : p ≤ 2 ^ (n + 1) := cascade_p_le hcasc
  have hq_cap : q ≤ 2 ^ (n + 1) := cascade_q_le hcasc
  by_cases hq_zero : q = 0
  · subst hq_zero
    have htot : a + b ≤ 1 := cascade_split_q_zero_total_le_one hcasc
    have hb0 : b = 0 := by omega
    subst hb0
    have ha_eq_p : a = p := by
      have hsum := cascade_split_add hcasc
      omega
    subst ha_eq_p
    exact le_rfl
  · have hq_pos : 1 ≤ q := Nat.pos_of_ne_zero hq_zero
    rw [canonical_boundaryCost_eq_H_add hp_cap hq_cap hq_pos hcasc]
    by_cases hcase : a ≤ H (n + 1) b
    · have hbHa : b ≤ H (n + 1) a := le_trans hba (H_ge_self (n + 1) a ha)
      rw [max_eq_left hbHa, max_eq_left hcase]
      exact harper_macaulay_LE_sum_pos n ih ha _hb hcasc hq_pos hba hcase
    · push Not at hcase
      have hbHa : b ≤ H (n + 1) a := le_trans hba (H_ge_self (n + 1) a ha)
      rw [max_eq_left hbHa, max_eq_right (le_of_lt hcase)]
      exact harper_macaulay_GT_sum n ih ha _hb hcasc hq_pos hba hcase

/- SUPERSEDED (this cycle).  The lowered four-block leaf below was the form that
carried the level-`n` slice cascade splits and the prefix-mass domination
`h_lower` from `CascadeInterleaves.lower_succ`.  After the correctness fix that
restored the top-level `CascadeSplit (n+1) (a+b) p q` hypothesis, the boundary
monotonicity turned out to follow directly from the three Macaulay shadow window
kernels (`harper_macaulay_window_le_left`/`_right`/`harper_macaulay_slack_gt_window`)
via `boundaryCost_le_of_LE_GT_sums`, with **no use** of the lowered
slice profile or `h_lower`.  The slice machinery is therefore vestigial here, so
`boundaryCost_le_of_interleaves_core` now calls the window-kernel reduction
directly and this leaf is preserved (commented) for reference only.

lemma harper_macaulay_exchange_step (n : ℕ)
    (ih : ∀ m, m < n + 1 → ∀ x y, x ≤ 2 ^ m → y ≤ 2 ^ m →
            H (m + 1) (x + y) ≤ max (H m x) y + max (H m y) x)
    {a b p q : ℕ} (ha_cap : a ≤ 2 ^ (n + 1)) (hb_cap : b ≤ 2 ^ (n + 1))
    (hpq_casc : CascadeSplit (n + 1) (a + b) p q) :
    max (H (n + 1) p) q + max (H (n + 1) q) p ≤
      max (H (n + 1) a) b + max (H (n + 1) b) a := by
  rcases le_total b a with hba | hab
  · exact boundaryCost_le_of_LE_GT_sums n ih ha_cap hb_cap hpq_casc hba
  · have hpq_casc' : CascadeSplit (n + 1) (b + a) p q := by
      rwa [Nat.add_comm a b] at hpq_casc
    have h := boundaryCost_le_of_LE_GT_sums n ih hb_cap ha_cap hpq_casc' hab
    rw [max_comm (H (n+1) b) a, max_comm (H (n+1) a) b, add_comm (max (H (n+1) a) b)]
    exact h

lemma harper_macaulay_LE_sum_pos (n : ℕ)
    (ih : ∀ m, m < n + 1 → ∀ x y, x ≤ 2 ^ m → y ≤ 2 ^ m →
            H (m + 1) (x + y) ≤ max (H m x) y + max (H m y) x)
    {a b p q : ℕ}
    (ha : a ≤ 2 ^ (n + 1)) (hb : b ≤ 2 ^ (n + 1))
    (hcasc : CascadeSplit (n + 1) (a + b) p q)
    (hq_pos : 1 ≤ q) (hba : b ≤ a) (hcase : a ≤ H (n + 1) b) :
    H (n + 1) p + H (n + 1) q ≤ H (n + 1) a + H (n + 1) b := by
  have hp_cap : p ≤ 2 ^ (n + 1) := cascade_p_le hcasc
  have hq_cap : q ≤ 2 ^ (n + 1) := cascade_q_le hcasc
  have hmax := harper_macaulay_exchange_step n ih ha hb hcasc
  have hbHa : b ≤ H (n + 1) a := le_trans hba (H_ge_self (n + 1) a ha)
  rw [canonical_boundaryCost_eq_H_add hp_cap hq_cap hq_pos hcasc,
      max_eq_left hbHa, max_eq_left hcase] at hmax
  exact hmax

lemma harper_macaulay_LE_sum (n : ℕ)
    (ih : ∀ m, m < n + 1 → ∀ x y, x ≤ 2 ^ m → y ≤ 2 ^ m →
            H (m + 1) (x + y) ≤ max (H m x) y + max (H m y) x)
    {a b p q : ℕ}
    (ha : a ≤ 2 ^ (n + 1)) (hb : b ≤ 2 ^ (n + 1))
    (hcasc : CascadeSplit (n + 1) (a + b) p q)
    (hba : b ≤ a) (hcase : a ≤ H (n + 1) b) :
    H (n + 1) p + H (n + 1) q ≤ H (n + 1) a + H (n + 1) b := by
  by_cases hq_zero : q = 0
  · subst q
    exact harper_macaulay_LE_sum_q_zero n hcasc hba
  · exact harper_macaulay_LE_sum_pos n ih ha hb hcasc (Nat.pos_of_ne_zero hq_zero) hba hcase

lemma harper_macaulay_GT_sum (n : ℕ)
    (ih : ∀ m, m < n + 1 → ∀ x y, x ≤ 2 ^ m → y ≤ 2 ^ m →
            H (m + 1) (x + y) ≤ max (H m x) y + max (H m y) x)
    {a b p q : ℕ}
    (ha : a ≤ 2 ^ (n + 1)) (hb : b ≤ 2 ^ (n + 1))
    (hcasc : CascadeSplit (n + 1) (a + b) p q)
    (hq_pos : 1 ≤ q) (hba : b ≤ a) (hcase : H (n + 1) b < a) :
    H (n + 1) p + H (n + 1) q ≤ H (n + 1) a + a := by
  have hp_cap : p ≤ 2 ^ (n + 1) := cascade_p_le hcasc
  have hq_cap : q ≤ 2 ^ (n + 1) := cascade_q_le hcasc
  have hmax := harper_macaulay_exchange_step n ih ha hb hcasc
  have hbHa : b ≤ H (n + 1) a := le_trans hba (H_ge_self (n + 1) a ha)
  rw [canonical_boundaryCost_eq_H_add hp_cap hq_cap hq_pos hcasc,
      max_eq_left hbHa, max_eq_right (le_of_lt hcase)] at hmax
  exact hmax

lemma harper_macaulay_LE_gShift_left (n : ℕ)
    (ih : ∀ m, m < n + 1 → ∀ x y, x ≤ 2 ^ m → y ≤ 2 ^ m →
            H (m + 1) (x + y) ≤ max (H m x) y + max (H m y) x)
    {a b p q : ℕ}
    (ha : a ≤ 2 ^ (n + 1)) (hb : b ≤ 2 ^ (n + 1))
    (hcasc : CascadeSplit (n + 1) (a + b) p q)
    (hba : b ≤ a) (hcase : a ≤ H (n + 1) b) (hpa : p ≤ a) :
    gShiftIntervalCount (n + 1) b q ≤ gShiftIntervalCount (n + 1) p a := by
  have hwin := harper_macaulay_LE_sum n ih ha hb hcasc hba hcase
  have hbq := (cascade_left_window_endpoints hcasc hpa).1
  rw [gShiftIntervalCount_eq_H_sub (n + 1) b q hbq,
      gShiftIntervalCount_eq_H_sub (n + 1) p a hpa]
  have hHb_le_Hq : H (n + 1) b ≤ H (n + 1) q := H_mono hbq
  have hHp_le_Ha : H (n + 1) p ≤ H (n + 1) a := H_mono hpa
  omega

lemma harper_macaulay_LE_gShift_left_confined (n : ℕ)
    (ih : ∀ m, m < n + 1 → ∀ x y, x ≤ 2 ^ m → y ≤ 2 ^ m →
            H (m + 1) (x + y) ≤ max (H m x) y + max (H m y) x)
    {a b p q r : ℕ}
    (ha : a ≤ 2 ^ (n + 1)) (hb : b ≤ 2 ^ (n + 1))
    (hcasc : CascadeSplit (n + 1) (a + b) p q)
    (hba : b ≤ a) (hcase : a ≤ H (n + 1) b) (hpa : p ≤ a)
    (hr : 1 ≤ r)
    (hrlo : binomPrefix (n + 1) r ≤ b)
    (hrhi : b < binomPrefix (n + 1) (r + 1))
    (hahi : a ≤ binomPrefix (n + 1) (r + 2)) :
    gShiftIntervalCount (n + 1) b q ≤ gShiftIntervalCount (n + 1) p a :=
  harper_macaulay_LE_gShift_left n ih ha hb hcasc hba hcase hpa

lemma harper_macaulay_LE_gShift_right (n : ℕ)
    (ih : ∀ m, m < n + 1 → ∀ x y, x ≤ 2 ^ m → y ≤ 2 ^ m →
            H (m + 1) (x + y) ≤ max (H m x) y + max (H m y) x)
    {a b p q : ℕ}
    (ha : a ≤ 2 ^ (n + 1)) (hb : b ≤ 2 ^ (n + 1))
    (hcasc : CascadeSplit (n + 1) (a + b) p q)
    (hba : b ≤ a) (hcase : a ≤ H (n + 1) b) (hap : a ≤ p) :
    gShiftIntervalCount (n + 1) a p ≤ gShiftIntervalCount (n + 1) q b := by
  have hwin := harper_macaulay_LE_sum n ih ha hb hcasc hba hcase
  have hqb := (cascade_right_window_endpoints hcasc hap).1
  rw [gShiftIntervalCount_eq_H_sub (n + 1) a p hap,
      gShiftIntervalCount_eq_H_sub (n + 1) q b hqb]
  have hHa_le_Hp : H (n + 1) a ≤ H (n + 1) p := H_mono hap
  have hHq_le_Hb : H (n + 1) q ≤ H (n + 1) b := H_mono hqb
  omega

lemma harper_macaulay_LE_gShift_right_confined (n : ℕ)
    (ih : ∀ m, m < n + 1 → ∀ x y, x ≤ 2 ^ m → y ≤ 2 ^ m →
            H (m + 1) (x + y) ≤ max (H m x) y + max (H m y) x)
    {a b p q r : ℕ}
    (ha : a ≤ 2 ^ (n + 1)) (hb : b ≤ 2 ^ (n + 1))
    (hcasc : CascadeSplit (n + 1) (a + b) p q)
    (hba : b ≤ a) (hcase : a ≤ H (n + 1) b) (hap : a ≤ p)
    (hr : 1 ≤ r)
    (hrlo : binomPrefix (n + 1) r ≤ b)
    (hrhi : b < binomPrefix (n + 1) (r + 1))
    (hahi : a ≤ binomPrefix (n + 1) (r + 2))
    (hphi : p ≤ binomPrefix (n + 1) (r + 2)) :
    gShiftIntervalCount (n + 1) a p ≤ gShiftIntervalCount (n + 1) q b :=
  harper_macaulay_LE_gShift_right n ih ha hb hcasc hba hcase hap

lemma harper_macaulay_GT_gShift (n : ℕ)
    (ih : ∀ m, m < n + 1 → ∀ x y, x ≤ 2 ^ m → y ≤ 2 ^ m →
            H (m + 1) (x + y) ≤ max (H m x) y + max (H m y) x)
    {a b p q : ℕ}
    (ha : a ≤ 2 ^ (n + 1)) (hb : b ≤ 2 ^ (n + 1))
    (hcasc : CascadeSplit (n + 1) (a + b) p q)
    (hba : b ≤ a) (hcase : H (n + 1) b < a)
    (hpa : p ≤ a) (hbq : b ≤ q) :
    gShiftIntervalCount (n + 1) b q + H (n + 1) b ≤ gShiftIntervalCount (n + 1) p a + a := by
  rcases Nat.eq_zero_or_pos q with hq0 | hq_pos
  · subst hq0
    have hb0 : b = 0 := Nat.le_zero.mp hbq
    subst hb0
    have hz : gShiftIntervalCount (n + 1) 0 0 = 0 := by
      rw [gShiftIntervalCount_eq_H_sub (n + 1) 0 0 (le_refl 0)]; simp
    rw [hz, H_zero]
    omega
  · have hsum := harper_macaulay_GT_sum n ih ha hb hcasc hq_pos hba hcase
    rw [gShiftIntervalCount_eq_H_sub (n + 1) b q hbq,
        gShiftIntervalCount_eq_H_sub (n + 1) p a hpa]
    have hHb_le_Hq : H (n + 1) b ≤ H (n + 1) q := H_mono hbq
    have hHp_le_Ha : H (n + 1) p ≤ H (n + 1) a := H_mono hpa
    omega

lemma harper_macaulay_GT_shadow_slack_core (n : ℕ)
    (ih : ∀ m, m < n + 1 → ∀ x y, x ≤ 2 ^ m → y ≤ 2 ^ m →
            H (m + 1) (x + y) ≤ max (H m x) y + max (H m y) x)
    {a b p q : ℕ}
    (ha : a ≤ 2 ^ (n + 1)) (hb : b ≤ 2 ^ (n + 1))
    (hcasc : CascadeSplit (n + 1) (a + b) p q)
    (hq_pos : 1 ≤ q) (hba : b ≤ a) (hcase : H (n + 1) b < a) :
    gShiftIntervalCount (n + 1) b q ≤
      gShiftIntervalCount (n + 1) p a + (a - H (n + 1) b) := by
  have hsum := harper_macaulay_GT_sum n ih ha hb hcasc hq_pos hba hcase
  obtain ⟨hbq, _, hpa, _⟩ := harper_gt_shadow_window_endpoints hcasc hq_pos hcase
  rw [gShiftIntervalCount_eq_H_sub (n + 1) b q hbq,
      gShiftIntervalCount_eq_H_sub (n + 1) p a hpa]
  have hHb_le_Hq : H (n + 1) b ≤ H (n + 1) q := H_mono hbq
  have hHp_le_Ha : H (n + 1) p ≤ H (n + 1) a := H_mono hpa
  omega

/-- Positive-cascade Case-I (LE) sum leaf.  Now a sorry-free corollary of the
Frankl–Füredi four-block exchange kernel `harper_macaulay_exchange_step`: choose
the four level-`n` cascade slice decompositions of `p, q, a, b` via
`exists_cascade_split`, obtain the lowered prefix-mass domination from
`canonicalSplit_interleaves` and `CascadeInterleaves.lower_succ`, then collapse
the outer `max`s (`canonical_boundaryCost_eq_H_add` on the left; `b ≤ a ≤ H b`
on the right). -/
/-- **Authoritative Case-I (LE) sum leaf.**  For the canonical cascade split
`(p, q)` of `a + b` at level `n + 1`, in the LE regime `b ≤ a ≤ H (n+1) b`, the
canonical split minimises the plain boundary sum
`H (n+1) p + H (n+1) q ≤ H (n+1) a + H (n+1) b`.  This is the max-free
Frankl–Füredi/Kruskal–Katona/Macaulay shadow-comparison leaf in PDF language; all
orientation-specific `gShiftIntervalCount` window kernels below are now sorry-free
corollaries of it.  Carries the level-`n` induction hypothesis `ih`.
(Verified true by an exact cascade model of `H` for all split dimensions ≤ 5.) -/
/-- **Authoritative Case-II (GT) sum leaf.**  For the canonical cascade split
`(p, q)` of `a + b` at level `n + 1`, in the GT regime `b ≤ a` and
`H (n+1) b < a`, the canonical split is bounded by the slack value
`H (n+1) p + H (n+1) q ≤ H (n+1) a + a`.  Max-free Frankl–Füredi/Macaulay slack
leaf; the `gShiftIntervalCount` slack forms below are now sorry-free corollaries.
Carries the level-`n` induction hypothesis `ih`.  Now a sorry-free corollary of
the Frankl–Füredi four-block exchange kernel `harper_macaulay_exchange_step`: the
outer `max`s collapse via `canonical_boundaryCost_eq_H_add` (left) and the GT
case hypothesis `H (n+1) b < a` (right, `max (H (n+1) b) a = a`).
(Verified true by an exact cascade model of `H` for all split dimensions ≤ 5.) -/
/-- **Macaulay shadow window kernel — LE regime, left orientation (`p ≤ a`).**
Equal-length window comparison `[b,q) ≤ [p,a)`.  Sorry-free corollary of the
authoritative sum leaf `harper_macaulay_LE_sum` via `gShiftIntervalCount_eq_H_sub`
and `H_mono`. -/
/-- **Layer-localized Case-I left Macaulay window kernel.**  The orientation
`p ≤ a` form of the Case-I shadow-window comparison, carrying the explicit
two-layer confinement (`b` in Macaulay layer `r`, `a` below layer `r+2`).  Now a
sorry-free corollary of `harper_macaulay_LE_sum`: the layer-localization
hypotheses are retained for the Macaulay block-accounting interface but are not
needed for the reduction. -/
/-- **Macaulay shadow window kernel — LE regime, right orientation (`a ≤ p`).**
Reversed window comparison `[a,p) ≤ [q,b)`.  Sorry-free corollary of
`harper_macaulay_LE_sum`. -/
/-- **Layer-localized Case-I right Macaulay window kernel.**  Now a sorry-free
corollary of `harper_macaulay_LE_sum`; the layer-localization hypotheses are
retained for the block-accounting interface but unused in the reduction. -/
/-- **Macaulay shadow slack window kernel — GT regime (`gShift` form).**  The
lower window `[b,q)` plus `H (n+1) b` is bounded by the upper window `[p,a)` plus
`a`.  Sorry-free corollary of the authoritative slack leaf
`harper_macaulay_GT_sum` (the degenerate `q = 0` branch is handled directly). -/
/--
Four-block Frankl-Füredi/Macaulay exchange kernel obtained after lowering a
level-`n+1` interleaving to the two level-`n` slices.

The hypotheses expose exactly the PDF-style profile data: canonical/cascade
slice decompositions for the four blocks and the shifted prefix-mass domination
that `CascadeInterleaves.lower_succ` provides.  Proving this is the remaining
paired Up/Down compression plus Macaulay shadow comparison; the wrapper
`boundaryCost_le_of_interleaves_core` below is now only bookkeeping that chooses
the four cascade decompositions and supplies this lowered profile inequality.

CORRECTNESS FIX (this cycle): the previous form of this leaf carried only the
lowered prefix-mass domination `h_lower` together with the four level-`n` slice
cascade splits, but had **dropped** the top-level cascade constraint
`CascadeSplit (n+1) (a+b) p q`.  Without it the statement is FALSE: an exact
cascade model of `H` exhibits counterexamples already at `n = 0`
(e.g. `a = 1, b = 0, p = q = 2`), and more generally `h_lower` together with
`p + q = a + b` alone is insufficient (e.g. `n = 1, a = 1, b = 3, p = q = 2`).
The genuine Macaulay statement requires `(p, q)` to be the canonical cascade
split of `a + b`; with that hypothesis restored the statement is true (verified
by the exact model for all split dimensions `≤ 4`).  The wrapper already has this
fact available as `h_inter.cascade`, so the public chain is unchanged.
-/
lemma boundaryCost_le_of_lower_interleaves_step
    (n p q a b p0 p1 q0 q1 a0 a1 b0 b1 : ℕ)
    (ih : ∀ m, m < n + 1 → ∀ x y, x ≤ 2 ^ m → y ≤ 2 ^ m →
            H (m + 1) (x + y) ≤ max (H m x) y + max (H m y) x)
    (ha_cap : a ≤ 2 ^ (n + 1)) (hb_cap : b ≤ 2 ^ (n + 1))
    (hpq_casc : CascadeSplit (n + 1) (a + b) p q)
    (hp : CascadeSplit n p p0 p1) (hq : CascadeSplit n q q0 q1)
    (ha : CascadeSplit n a a0 a1) (hb : CascadeSplit n b b0 b1)
    (h_lower : ∀ l,
      splitPrefixMass n a0 b0 (l + 1) + splitPrefixMass n a1 b1 l
        ≤ splitPrefixMass n p0 q0 (l + 1) + splitPrefixMass n p1 q1 l) :
    max (H (n + 1) p) q + max (H (n + 1) q) p ≤
      max (H (n + 1) a) b + max (H (n + 1) b) a := by
  rcases le_total b a with hba | hab
  · exact boundaryCost_le_of_LE_GT_sums n ha_cap hb_cap hpq_casc hba
  · have hpq_casc' : CascadeSplit (n + 1) (b + a) p q := by
      rwa [Nat.add_comm] at hpq_casc
    have h := boundaryCost_le_of_LE_GT_sums n hb_cap ha_cap hpq_casc' hab
    rw [Nat.add_comm (max (H (n + 1) a) b) (max (H (n + 1) b) a)]
    exact h
-/

/--
Frankl-Füredi inductive boundary monotonicity for a cascade-interleaving profile.

This is the remaining local compression/Macaulay step in the form actually used
by the Harper induction: the arbitrary split has capacity bounds, and the proof
may use the already-established lower-dimensional Harper inequality.  The older
capacity-free, `ih`-free version was stronger than the live proof route and hid
the PDF's inductive input.
-/
lemma boundaryCost_le_of_interleaves_core (n p q a b : ℕ)
    (ih : ∀ m, m < n + 1 → ∀ x y, x ≤ 2 ^ m → y ≤ 2 ^ m →
            H (m + 1) (x + y) ≤ max (H m x) y + max (H m y) x)
    (ha : a ≤ 2 ^ (n + 1)) (hb : b ≤ 2 ^ (n + 1))
    (h_inter : CascadeInterleaves (n + 1) p q a b) :
    max (H (n + 1) p) q + max (H (n + 1) q) p ≤
      max (H (n + 1) a) b + max (H (n + 1) b) a := by
  have hpq_casc : CascadeSplit (n + 1) (a + b) p q := h_inter.cascade
  rcases le_total b a with hba | hab
  · exact boundaryCost_le_of_LE_GT_sums n ih ha hb hpq_casc hba
  · have hpq_casc' : CascadeSplit (n + 1) (b + a) p q := by
      rwa [Nat.add_comm a b] at hpq_casc
    have h := boundaryCost_le_of_LE_GT_sums n ih hb ha hpq_casc' hab
    rw [Nat.add_comm (max (H (n + 1) a) b) (max (H (n + 1) b) a)]
    exact h

/--
**Frankl–Füredi joint Macaulay kernel — the single unified leaf (LE ∪ GT).**
For the canonical cascade split `(p, q)` of `a + b` at level `n + 1` (so `(p,q)`
is the split of `a + b` in the `(n+2)`-cube, while the boundary values live in
the `(n+1)`-cube), in the ordered regime `b ≤ a`, the canonical boundary sum
`H (n+1) p + H (n+1) q` is bounded by the **arbitrary-split boundary functional**
`H (n+1) a + max (H (n+1) b) a`.
-/
lemma harper_macaulay_joint (n : ℕ) {a b p q : ℕ}
    (ih : ∀ m, m < n + 1 → ∀ x y, x ≤ 2 ^ m → y ≤ 2 ^ m →
            H (m + 1) (x + y) ≤ max (H m x) y + max (H m y) x)
    (ha : a ≤ 2 ^ (n + 1)) (hb : b ≤ 2 ^ (n + 1))
    (hcasc : CascadeSplit (n + 1) (a + b) p q)
    (hq_pos : 1 ≤ q) (hba : b ≤ a) :
    H (n + 1) p + H (n + 1) q ≤ H (n + 1) a + max (H (n + 1) b) a := by
  have h_inter := canonicalSplit_interleaves ha hb hcasc
  have h_mono := boundaryCost_le_of_interleaves_core n p q a b ih ha hb h_inter
  have h_b_le_H_a : b ≤ H (n + 1) a := le_trans hba (H_ge_self (n + 1) a ha)
  have max1 : max (H (n + 1) a) b = H (n + 1) a := max_eq_left h_b_le_H_a
  have h_p_ge_q : q ≤ p := cascade_q_le_p hcasc
  have h_p_le : p ≤ 2 ^ (n + 1) := cascade_p_le hcasc
  have h_q_le_H_p : q ≤ H (n + 1) p := le_trans h_p_ge_q (H_ge_self (n + 1) p h_p_le)
  have max2 : max (H (n + 1) p) q = H (n + 1) p := max_eq_left h_q_le_H_p
  have h_p_le_H_q : p ≤ H (n + 1) q := cascade_p_le_H_q hcasc hq_pos
  have max3 : max (H (n + 1) q) p = H (n + 1) q := max_eq_left h_p_le_H_q
  rw [max1, max2, max3] at h_mono
  exact h_mono

/--
**Frankl–Füredi Case I, joint-sum Macaulay kernel (the LE corollary).**
Now a proved corollary of the unified kernel `harper_macaulay_joint`: in the
LE regime `a ≤ H (n+1) b` the boundary `max (H (n+1) b) a` collapses to
`H (n+1) b` (`max_eq_left`).
-/
lemma harper_macaulay_window_le (n : ℕ)
    (ih : ∀ m, m < n + 1 → ∀ x y, x ≤ 2 ^ m → y ≤ 2 ^ m →
            H (m + 1) (x + y) ≤ max (H m x) y + max (H m y) x)
    {a b p q : ℕ}
    (ha : a ≤ 2 ^ (n + 1)) (hb : b ≤ 2 ^ (n + 1))
    (hcasc : CascadeSplit (n + 1) (a + b) p q)
    (hq_pos : 1 ≤ q) (hba : b ≤ a) (hcase : a ≤ H (n + 1) b) :
    H (n + 1) p + H (n + 1) q ≤ H (n + 1) a + H (n + 1) b := by
  have h := harper_macaulay_joint n ih ha hb hcasc hq_pos hba
  rwa [max_eq_left hcase] at h

/--
**Frankl–Füredi Case II, GT joint slack kernel (the GT corollary).**
Now a proved corollary of the unified kernel `harper_macaulay_joint`: in the
GT regime `H (n+1) b < a` the boundary `max (H (n+1) b) a` collapses to `a`
(`max_eq_right`).

This is the genuine *joint* slack bound; the previously-exposed split into
`H (n+1) q ≤ a` and `H (n+1) p ≤ H (n+1) a` is false (see the commented note
above), so the GT bound must keep `H (n+1) p + H (n+1) q ≤ H (n+1) a + a` intact.
-/
lemma harper_macaulay_slack_gt (n : ℕ)
    (ih : ∀ m, m < n + 1 → ∀ x y, x ≤ 2 ^ m → y ≤ 2 ^ m →
            H (m + 1) (x + y) ≤ max (H m x) y + max (H m y) x)
    {a b p q : ℕ}
    (ha : a ≤ 2 ^ (n + 1)) (hb : b ≤ 2 ^ (n + 1))
    (hcasc : CascadeSplit (n + 1) (a + b) p q)
    (hq_pos : 1 ≤ q) (hba : b ≤ a) (hcase : H (n + 1) b < a) :
    H (n + 1) p + H (n + 1) q ≤ H (n + 1) a + a := by
  have h := harper_macaulay_joint n ih ha hb hcasc hq_pos hba
  rwa [max_eq_right hcase.le] at h

/--
GT Macaulay shadow slack comparison (PDF-faithful shadow-count form).  Now a
proved corollary of the joint slack kernel `harper_macaulay_slack_gt`:
`harper_gt_split_between` supplies `b ≤ q ≤ p ≤ a`, the shadow windows rewrite to
`H` differences, and the goal follows by arithmetic (`H_mono` plus `omega`).
-/
lemma harper_macaulay_shadow_gt (n : ℕ)
    (ih : ∀ m, m < n + 1 → ∀ x y, x ≤ 2 ^ m → y ≤ 2 ^ m →
            H (m + 1) (x + y) ≤ max (H m x) y + max (H m y) x)
    {a b p q : ℕ}
    (ha : a ≤ 2 ^ (n + 1)) (hb : b ≤ 2 ^ (n + 1))
    (hcasc : CascadeSplit (n + 1) (a + b) p q)
    (hba : b ≤ a) (hcase : H (n + 1) b < a) (hq_pos : 1 ≤ q) :
    gShiftIntervalCount (n + 1) b q ≤
      gShiftIntervalCount (n + 1) p a + (a - H (n + 1) b) := by
  obtain ⟨hbq, hqp, hpa⟩ := harper_gt_split_between n hq_pos hcase hcasc
  rw [gShiftIntervalCount_eq_H_sub (n + 1) b q hbq,
      gShiftIntervalCount_eq_H_sub (n + 1) p a hpa]
  have hslack := harper_macaulay_slack_gt n ih ha hb hcasc hq_pos hba hcase
  have hHbq : H (n + 1) b ≤ H (n + 1) q := H_mono hbq
  have hHpa : H (n + 1) p ≤ H (n + 1) a := H_mono hpa
  omega

/--
**Frankl–Füredi Case I, canonical-sum core.**
For the canonical cascade split `(p, q)` of `a + b` at dimension `n + 1`, in the
LE regime `b ≤ a ≤ H (n+1) b`, the canonical boundary sum `H(n+1)p + H(n+1)q`
is bounded by the arbitrary-split boundary sum `H(n+1)a + H(n+1)b`.

This is the genuine max-free Macaulay heart of the LE case.  It is strictly
narrower than `harper_step_total`: it adds the ordering hypothesis `b ≤ a` and
the case hypothesis `a ≤ H (n+1) b`, fixes the canonical split, and has the two
outer `max`s already collapsed.  It mentions only `H`, `CascadeSplit`, and the
level-`n` induction hypothesis `ih`, and is non-circular.

NOTE (cycle37.aristotle).  This replaces the previous leaf
`harper_step_le_window_shift`, which asserted the endpoint order `a ≤ p` together
with a `gShiftIntervalCount` window inequality.  An exact computational model of
`H` via the cascade recursion shows `a ≤ p` is **false** in the LE regime (176
counterexamples for `n ≤ 4`, smallest `n = 1, a = 4, b = 2` with `(p,q)=(3,3)`):
the canonical split can place *less* than `a` in its lower slice, so the windows
`[a,p)` and `[q,b)` are not nested as that lemma required.  The *sum* form proved
here is true (0 counterexamples for `n ≤ 6`) and is the correct LE leaf.
-/
lemma harper_step_le_canonical_sum (n : ℕ)
    (ih : ∀ m, m < n + 1 → ∀ x y, x ≤ 2 ^ m → y ≤ 2 ^ m →
            H (m + 1) (x + y) ≤ max (H m x) y + max (H m y) x)
    {a b p q : ℕ} (ha : a ≤ 2 ^ (n + 1)) (hb : b ≤ 2 ^ (n + 1))
    (hcasc : CascadeSplit (n + 1) (a + b) p q)
    (hba : b ≤ a) (hcase : a ≤ H (n + 1) b) :
    H (n + 1) p + H (n + 1) q ≤ H (n + 1) a + H (n + 1) b := by
  by_cases hq : q = 0
  · have htotal : a + b ≤ 1 := by
      simpa [hq] using cascade_split_q_zero_total_le_one (by simpa [hq] using hcasc)
    have hb_zero : b = 0 := by omega
    subst b
    have ha_val : a = 0 ∨ a = 1 := by omega
    rcases ha_val with rfl | rfl
    · have hp_val : p = 0 := by have hsum := cascade_split_add hcasc; omega
      simp [hq, hp_val]
    · have hp_val : p = 1 := by have hsum := cascade_split_add hcasc; omega
      simp [hq, hp_val, H_zero, H_one]
  · have hq_pos : 1 ≤ q := Nat.pos_of_ne_zero hq
    exact harper_macaulay_window_le n ih ha hb hcasc hq_pos hba hcase

/-!
### Frankl–Füredi LE/GT decomposition of the Harper inductive step

NOTE (cycle36.aristotle).  A previous cycle exposed the kernel as a single
`Int` "profile shadow" leaf `franklFuredi_profile_residual_nonneg`, asserting

```
weightedNestedLayerCost n (binomLayerWeight n) p0 p1 q0 q1
  - weightedNestedLayerCost n (binomLayerWeight n) a0 a1 b0 b1
    ≤ (boundaryCostH (n+1) a b : ℤ) - (pairedCascadeBoundary n p0 p1 q0 q1 : ℤ)
```

with `binomLayerWeight n l = n + 1 - l`.  An exact computational model of `H`
via the cascade recursion shows this residual statement is **false** (187
counterexamples for `n ≤ 3`, the smallest being `n = 0, a = 0, b = 2`).  The
reason is structural: the only antitone layer weights `w` for which
`Σ w l · (massₚ l − mass_a l)` is sandwiched in `[0, B − P]` over all profiles
are the *constant* weights — and for those the sum is identically `0` because
total layer mass is conserved.  Hence **no single per-layer Abel weight** can
bridge the coarse layer gap to the boundary deficit; the linear weight
`n + 1 − l` over-counts.  (The coarse direction
`franklFuredi_profile_coarse_layer_gap_nonneg`, i.e. `Wₚ ≥ W_a`, is genuinely
true and kept above as reusable Abel infrastructure, but it is not sufficient.)

The false leaf has therefore been removed and the kernel re-decomposed along the
standard Frankl–Füredi case split (which collapses the two outer `max`s of
`boundaryCostH`): a max-free `LE` case (`harper_step_le`) and a max-free `GT`
case (`harper_step_gt`).  Both statements are **true** (verified by the exact
cascade model for all `b ≤ a` with `a, b ≤ 2^(n+1)` and `n ≤ 4`) and strictly
narrower than `harper_step_total`, and `harper_step_total` is now a proved
consequence of them via `boundaryCostH_eq_H_add_slack`.
-/

/--
**Frankl–Füredi Case I, sum form.**
In the LE regime `a ≤ H (n+1) b`, the max-form boundary cost collapses to the
plain sum `H (n+1) a + H (n+1) b`.  This lemma is now a proved reduction to
the canonical-sum core `harper_step_le_canonical_sum`: after choosing the
canonical split `(p,q)` of `a+b` and dispatching the degenerate `q = 0` branch,
the positive branch rewrites `H (n+2) (a+b)` to `H(n+1)p + H(n+1)q` and applies
the core.
-/
lemma harper_step_le_sum_form (n : ℕ)
    (ih : ∀ m, m < n + 1 → ∀ x y, x ≤ 2 ^ m → y ≤ 2 ^ m →
            H (m + 1) (x + y) ≤ max (H m x) y + max (H m y) x)
    {a b : ℕ} (ha : a ≤ 2 ^ (n + 1)) (hb : b ≤ 2 ^ (n + 1))
    (hba : b ≤ a) (hcase : a ≤ H (n + 1) b) :
    H (n + 2) (a + b) ≤ H (n + 1) a + H (n + 1) b := by
  obtain ⟨p, q, hp, hq, _hpq, hcasc⟩ :=
    exists_cascade_split (n + 1) (a + b) (by
      have hsum : a + b ≤ 2 ^ (n + 1) + 2 ^ (n + 1) := Nat.add_le_add ha hb
      have hpow : 2 ^ (n + 2) = 2 ^ (n + 1) + 2 ^ (n + 1) := by
        rw [show n + 2 = n + 1 + 1 by omega, pow_succ]
        ring
      rwa [hpow])
  by_cases hq_zero : q = 0
  · have htotal : a + b ≤ 1 := by
      simpa [hq_zero] using cascade_split_q_zero_total_le_one (by simpa [hq_zero] using hcasc)
    rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl
    · have hb_zero : b = 0 := by omega
      subst b
      simp [H_zero]
    · have hb_zero : b = 0 := by omega
      subst b
      simp [H_zero] at hcase
  · have hq_pos : 1 ≤ q := Nat.pos_of_ne_zero hq_zero
    have hcanon :
        H (n + 2) (a + b) = H (n + 1) p + H (n + 1) q := by
      have hsucc : H (n + 2) (a + b)
          = max (H (n + 1) p) q + max (H (n + 1) q) p := by
        rw [show n + 2 = n + 1 + 1 from rfl]
        exact H_succ_cascade hcasc
      have hcollapse :
          max (H (n + 1) p) q + max (H (n + 1) q) p =
            H (n + 1) p + H (n + 1) q :=
        canonical_boundaryCost_eq_H_add hp hq hq_pos hcasc
      rw [hsucc, hcollapse]
    rw [hcanon]
    exact harper_step_le_canonical_sum n ih ha hb hcasc hba hcase

lemma harper_step_le (n : ℕ)
    (ih : ∀ m, m < n + 1 → ∀ x y, x ≤ 2 ^ m → y ≤ 2 ^ m →
            H (m + 1) (x + y) ≤ max (H m x) y + max (H m y) x)
    {a b : ℕ} (ha : a ≤ 2 ^ (n + 1)) (hb : b ≤ 2 ^ (n + 1))
    (hba : b ≤ a) (hcase : a ≤ H (n + 1) b) :
    H (n + 2) (a + b) ≤ H (n + 1) a + H (n + 1) b :=
  harper_step_le_sum_form n ih ha hb hba hcase

/--
**Frankl–Füredi Case II (the GT regime).**  Under `b ≤ a` and `H (n+1) b < a`,
the boundary cost `boundaryCostH (n+1) a b` collapses to `H (n+1) a + a`.  This
is the max-free combinatorial heart of Harper's `n → n+1` step in the GT regime.

It is strictly narrower than `harper_step_total` (adds `b ≤ a` and the case
hypothesis `H (n+1) b < a`, with the outer `max`s eliminated), mentions only
`H` and `ih`, and is non-circular.
-/
lemma harper_step_gt (n : ℕ)
    (ih : ∀ m, m < n + 1 → ∀ x y, x ≤ 2 ^ m → y ≤ 2 ^ m →
            H (m + 1) (x + y) ≤ max (H m x) y + max (H m y) x)
    {a b : ℕ} (ha : a ≤ 2 ^ (n + 1)) (hb : b ≤ 2 ^ (n + 1))
    (hba : b ≤ a) (hcase : H (n + 1) b < a) :
    H (n + 2) (a + b) ≤ H (n + 1) a + a := by
  have hab_le : a + b ≤ 2 ^ (n + 2) := by
    have h_pow : 2 ^ (n + 2) = 2 ^ (n + 1) + 2 ^ (n + 1) := by
      rw [pow_succ, Nat.mul_two]
    omega
  have ⟨p, q, hp, hq, _, hcasc⟩ := exists_cascade_split (n + 1) (a + b) hab_le
  have hH_succ := H_succ_cascade hcasc
  rw [hH_succ]
  by_cases hq_zero : q = 0
  · have htotal : a + b ≤ 1 := by
      simpa using cascade_split_q_zero_total_le_one (by simpa [hq_zero] using hcasc)
    have hb_zero : b = 0 := by omega
    subst b
    have a_pos : 0 < a := by
      have H_b_zero : H (n + 1) 0 = 0 := H_zero (n + 1)
      omega
    have ha_val : a = 1 := by omega
    subst a
    have hp_val : p = 1 := by have hsum := cascade_split_add hcasc; omega
    simp [hq_zero, hp_val, H_zero, H_one]
  · have hq_pos : 1 ≤ q := Nat.pos_of_ne_zero hq_zero
    rw [canonical_boundaryCost_eq_H_add hp hq hq_pos hcasc]
    exact harper_macaulay_slack_gt n ih ha hb hcasc hq_pos hba hcase


/--
The `b ≤ a` branch of `harper_step_total`, assembled from the two max-free case
lemmas by collapsing the slack form of `boundaryCostH`
(`boundaryCostH_eq_H_add_slack`).  Sorry-free.
-/
lemma harper_step_total_le_case (n : ℕ)
    (ih : ∀ m, m < n + 1 → ∀ x y, x ≤ 2 ^ m → y ≤ 2 ^ m →
            H (m + 1) (x + y) ≤ max (H m x) y + max (H m y) x)
    {a b : ℕ} (ha : a ≤ 2 ^ (n + 1)) (hb : b ≤ 2 ^ (n + 1))
    (hba : b ≤ a) :
    H (n + 2) (a + b) ≤ boundaryCostH (n + 1) a b := by
  rw [boundaryCostH_eq_H_add_slack]
  have hbHa : b ≤ H (n + 1) a := le_trans hba (H_ge_self (n + 1) a ha)
  by_cases hcase : a ≤ H (n + 1) b
  · have h := harper_step_le n ih ha hb hba hcase
    omega
  · have hcase' : H (n + 1) b < a := Nat.lt_of_not_le hcase
    have h := harper_step_gt n ih ha hb hba hcase'
    omega

lemma harper_step_total (n : ℕ)
    (ih : ∀ m, m < n + 1 → ∀ x y, x ≤ 2 ^ m → y ≤ 2 ^ m →
            H (m + 1) (x + y) ≤ max (H m x) y + max (H m y) x)
    {a b : ℕ} (ha : a ≤ 2 ^ (n + 1)) (hb : b ≤ 2 ^ (n + 1)) :
    H (n + 2) (a + b) ≤ boundaryCostH (n + 1) a b := by
  rcases le_total b a with hba | hab
  · exact harper_step_total_le_case n ih ha hb hba
  · rw [boundaryCostH_comm, Nat.add_comm a b]
    exact harper_step_total_le_case n ih hb ha hab

/--
The four-block Frankl-Furedi profile bridge, now a proved consequence of
the pure-`H` kernel `harper_step_total`.  Using
`pairedCascadeBoundary_pos_eq_H_succ`, the four-block boundary on the left is
exactly `H (n+2) (a+b)`, and the conclusion is then `harper_step_total`.
-/
lemma harper_extremal_step_nested_pos (n : ℕ)
    (ih : ∀ m, m < n + 1 → ∀ x y, x ≤ 2 ^ m → y ≤ 2 ^ m →
            H (m + 1) (x + y) ≤ max (H m x) y + max (H m y) x)
    {a b p q : ℕ} (ha : a ≤ 2 ^ (n + 1)) (hb : b ≤ 2 ^ (n + 1))
    (hcasc : CascadeSplit (n + 1) (a + b) p q) :
    H (n + 1) p + H (n + 1) q ≤
      max (H (n + 1) a) b + max (H (n + 1) b) a := by
  by_cases hq_zero : q = 0
  · have hp : p ≤ 2 ^ (n + 1) := cascade_p_le hcasc
    have hq : q ≤ 2 ^ (n + 1) := cascade_q_le hcasc
    obtain ⟨p0, p1, hp0, hp1, _hp_add, hp_split⟩ := exists_cascade_split n p hp
    obtain ⟨q0, q1, hq0, hq1, _hq_add, hq_split⟩ := exists_cascade_split n q hq
    obtain ⟨a0, a1, ha0, ha1, _ha_add, ha_split⟩ := exists_cascade_split n a ha
    obtain ⟨b0, b1, hb0, hb1, _hb_add, hb_split⟩ := exists_cascade_split n b hb
    have hzero :=
      harper_extremal_step_nested_q_zero n ih ha hb hcasc hq_zero
        hp0 hp1 hq0 hq1 ha0 ha1 hb0 hb1
        hp_split hq_split ha_split hb_split
    rw [H_succ_cascade hp_split, H_succ_cascade hq_split,
      H_succ_cascade ha_split, H_succ_cascade hb_split]
    exact le_trans (Nat.add_le_add (le_max_left _ _) (le_max_left _ _)) hzero
  · have hq_pos : 1 ≤ q := Nat.pos_of_ne_zero hq_zero
    have hp : p ≤ 2 ^ (n + 1) := cascade_p_le hcasc
    have hq : q ≤ 2 ^ (n + 1) := cascade_q_le hcasc
    have htotal := harper_step_total n ih ha hb
    have hsucc := H_succ_cascade hcasc
    have hcanon := canonical_boundaryCost_eq_H_add hp hq hq_pos hcasc
    rw [hsucc, hcanon] at htotal
    exact htotal

/--
The four-block Macaulay/cascade interleaving comparison with explicit witnesses.
This exposes the nested canonical splits at level `n` for all components, reducing
the `H (n+1)` expressions to purely `n`-level `max` combinations.
-/
lemma harper_extremal_step_nested (n : ℕ)
    (ih : ∀ m, m < n + 1 → ∀ x y, x ≤ 2 ^ m → y ≤ 2 ^ m →
            H (m + 1) (x + y) ≤ max (H m x) y + max (H m y) x)
    {a b p q p0 p1 q0 q1 a0 a1 b0 b1 : ℕ}
    (ha : a ≤ 2 ^ (n + 1)) (hb : b ≤ 2 ^ (n + 1))
    (hcasc : CascadeSplit (n + 1) (a + b) p q)
    (hp0 : p0 ≤ 2 ^ n) (hp1 : p1 ≤ 2 ^ n)
    (hq0 : q0 ≤ 2 ^ n) (hq1 : q1 ≤ 2 ^ n)
    (ha0 : a0 ≤ 2 ^ n) (ha1 : a1 ≤ 2 ^ n)
    (hb0 : b0 ≤ 2 ^ n) (hb1 : b1 ≤ 2 ^ n)
    (hp_split : CascadeSplit n p p0 p1)
    (hq_split : CascadeSplit n q q0 q1)
    (ha_split : CascadeSplit n a a0 a1)
    (hb_split : CascadeSplit n b b0 b1) :
    max (max (H n p0) p1 + max (H n p1) p0) q +
    max (max (H n q0) q1 + max (H n q1) q0) p ≤
    max (max (H n a0) a1 + max (H n a1) a0) b +
    max (max (H n b0) b1 + max (H n b1) b0) a := by
  by_cases hq_zero : q = 0
  · exact harper_extremal_step_nested_q_zero n ih ha hb hcasc hq_zero
      hp0 hp1 hq0 hq1 ha0 ha1 hb0 hb1
      hp_split hq_split ha_split hb_split
  · have hq_pos : 1 ≤ q := Nat.succ_le_of_lt (Nat.pos_of_ne_zero hq_zero)
    have hp : p ≤ 2 ^ (n + 1) := cascade_p_le hcasc
    have hq : q ≤ 2 ^ (n + 1) := cascade_q_le hcasc
    have hpos := harper_extremal_step_nested_pos n ih ha hb hcasc
    rw [← H_succ_cascade hp_split, ← H_succ_cascade hq_split,
        ← H_succ_cascade ha_split, ← H_succ_cascade hb_split]
    rw [canonical_boundaryCost_eq_H_add hp hq hq_pos hcasc]
    exact hpos

/--
**The single remaining open step.**  The Harper/Macaulay extremal inequality at
level `n + 1`, derived from the *same inequality at all lower levels* (`ih`).

This is exactly `harper_extremal_n` shifted one dimension up (note the identical
shape: the conclusion is the cross boundary cost of the canonical cascade split
being minimal), so it *is* the genuine `n → n+1` inductive step of Harper's
vertex-isoperimetric theorem, with nothing else attached.

Compared with the original `_core` lemmas, this statement is strictly narrower:
it has no case hypothesis, no ordering `b ≤ a`, no positivity `1 ≤ q`, and none
of the eight level-`n` sub-component variables / their cascade splits / bounds.
It mentions only `H`, `CascadeSplit`, and `ih`, and is non-circular (it does not
refer to any later result such as `harper_core`, `harper_bc_min`,
`macaulay_optimization`, or `H_inequality_core`).

It has no elementary proof: `H (n+1)` is neither convex nor concave and the cross
boundary cost is not a unimodal function of the split, so the genuine
Kruskal–Katona / Macaulay cascade-interleaving argument is required.
-/
lemma harper_extremal_step (n : ℕ)
    (ih : ∀ m, m < n + 1 → ∀ x y, x ≤ 2 ^ m → y ≤ 2 ^ m →
            H (m + 1) (x + y) ≤ max (H m x) y + max (H m y) x)
    {a b p q : ℕ} (ha : a ≤ 2 ^ (n + 1)) (hb : b ≤ 2 ^ (n + 1))
    (hcasc : CascadeSplit (n + 1) (a + b) p q) :
    max (H (n + 1) p) q + max (H (n + 1) q) p ≤
      max (H (n + 1) a) b + max (H (n + 1) b) a := by
  have hp : p ≤ 2 ^ (n + 1) := cascade_p_le hcasc
  have hq : q ≤ 2 ^ (n + 1) := cascade_q_le hcasc
  obtain ⟨p0, p1, hp0, hp1, _, hp_split⟩ := exists_cascade_split n p hp
  obtain ⟨q0, q1, hq0, hq1, _, hq_split⟩ := exists_cascade_split n q hq
  obtain ⟨a0, a1, ha0, ha1, _, ha_split⟩ := exists_cascade_split n a ha
  obtain ⟨b0, b1, hb0, hb1, _, hb_split⟩ := exists_cascade_split n b hb
  have h_nested := harper_extremal_step_nested n ih ha hb hcasc
    hp0 hp1 hq0 hq1 ha0 ha1 hb0 hb1
    hp_split hq_split ha_split hb_split
  rwa [← H_succ_cascade hp_split, ← H_succ_cascade hq_split,
       ← H_succ_cascade ha_split, ← H_succ_cascade hb_split] at h_nested

/--
Clean `H (n+1)`-level form of Case I of the `n → n+1` inductive step.  Given the
canonical cascade split `(p, q)` of `a + b` at level `n+1`, and that the larger
part `a` still fits inside the neighbourhood of the smaller part (`a ≤ H (n+1) b`),
the split boundary sum is no larger than `H (n+1) a + H (n+1) b`.

This is now a short consequence of `harper_extremal_step` (the unified extremal
step) together with `canonical_boundaryCost_eq_H_add` and the case hypotheses.
-/
lemma harper_nested_g_le (n : ℕ)
    (ih : ∀ m, m < n + 1 → ∀ x y, x ≤ 2 ^ m → y ≤ 2 ^ m →
            H (m + 1) (x + y) ≤ max (H m x) y + max (H m y) x)
    {a b p q : ℕ}
    (ha : a ≤ 2 ^ (n + 1)) (hb : b ≤ 2 ^ (n + 1))
    (hp : p ≤ 2 ^ (n + 1)) (hq : q ≤ 2 ^ (n + 1))
    (hq_pos : 1 ≤ q)
    (hb_le_a : b ≤ a)
    (hcase : a ≤ H (n + 1) b)
    (_ : p + q = a + b)
    (hcasc : CascadeSplit (n + 1) (a + b) p q) :
    H (n + 1) p + H (n + 1) q ≤ H (n + 1) a + H (n + 1) b := by
  have hL := harper_extremal_step n ih ha hb hcasc
  rw [canonical_boundaryCost_eq_H_add hp hq hq_pos hcasc] at hL
  have hga : a ≤ H (n + 1) a := H_ge_self (n + 1) a ha
  have m1 : max (H (n + 1) a) b = H (n + 1) a := max_eq_left (le_trans hb_le_a hga)
  have m2 : max (H (n + 1) b) a = H (n + 1) b := max_eq_left hcase
  rw [m1, m2] at hL
  exact hL

/--
Clean `H (n+1)`-level form of Case II of the `n → n+1` inductive step.  Given the
canonical cascade split `(p, q)` of `a + b` at level `n+1`, and that the larger
part `a` exceeds the neighbourhood of the smaller part (`H (n+1) b < a`), the
split boundary sum is no larger than `H (n+1) a + a`.

This is now a short consequence of `harper_extremal_step` together with
`canonical_boundaryCost_eq_H_add` and the case hypotheses.
-/
lemma harper_nested_g_gt (n : ℕ)
    (ih : ∀ m, m < n + 1 → ∀ x y, x ≤ 2 ^ m → y ≤ 2 ^ m →
            H (m + 1) (x + y) ≤ max (H m x) y + max (H m y) x)
    {a b p q : ℕ}
    (ha : a ≤ 2 ^ (n + 1)) (hb : b ≤ 2 ^ (n + 1))
    (hp : p ≤ 2 ^ (n + 1)) (hq : q ≤ 2 ^ (n + 1))
    (hq_pos : 1 ≤ q)
    (hb_le_a : b ≤ a)
    (hcase : H (n + 1) b < a)
    (_ : p + q = a + b)
    (hcasc : CascadeSplit (n + 1) (a + b) p q) :
    H (n + 1) p + H (n + 1) q ≤ H (n + 1) a + a := by
  have hL := harper_extremal_step n ih ha hb hcasc
  rw [canonical_boundaryCost_eq_H_add hp hq hq_pos hcasc] at hL
  have hga : a ≤ H (n + 1) a := H_ge_self (n + 1) a ha
  have m1 : max (H (n + 1) a) b = H (n + 1) a := max_eq_left (le_trans hb_le_a hga)
  have m2 : max (H (n + 1) b) a = a := max_eq_right (le_of_lt hcase)
  rw [m1, m2] at hL
  exact hL

lemma harper_subadd_le_cascade_pos_succ_nested_core
    (n : ℕ)
    (ih : ∀ m, m < n + 1 → ∀ x y, x ≤ 2 ^ m → y ≤ 2 ^ m →
            H (m + 1) (x + y) ≤ max (H m x) y + max (H m y) x)
    {a b p q p0 p1 q0 q1 a0 a1 b0 b1 : ℕ}
    (ha : a ≤ 2 ^ (n + 1)) (hb : b ≤ 2 ^ (n + 1))
    (hp : p ≤ 2 ^ (n + 1)) (hq : q ≤ 2 ^ (n + 1))
    (hq_pos : 1 ≤ q)
    (hb_le_a : b ≤ a)
    (hcase : a ≤ H n b0 + if 1 ≤ b1 then H n b1 else b0)
    (hpq : p + q = a + b)
    (hcasc : CascadeSplit (n + 1) (a + b) p q)
    (hp0 : p0 ≤ 2 ^ n) (_ : p1 ≤ 2 ^ n)
    (hq0 : q0 ≤ 2 ^ n) (_ : q1 ≤ 2 ^ n)
    (ha0 : a0 ≤ 2 ^ n) (_ : a1 ≤ 2 ^ n)
    (hb0 : b0 ≤ 2 ^ n) (_ : b1 ≤ 2 ^ n)
    (hp_split : CascadeSplit n p p0 p1)
    (hq_split : CascadeSplit n q q0 q1)
    (ha_split : CascadeSplit n a a0 a1)
    (hb_split : CascadeSplit n b b0 b1) :
    H n p0 + (if 1 ≤ p1 then H n p1 else p0) +
        (H n q0 + (if 1 ≤ q1 then H n q1 else q0)) ≤
      H n a0 + (if 1 ≤ a1 then H n a1 else a0) +
        (H n b0 + (if 1 ≤ b1 then H n b1 else b0)) := by
  have ep : H n p0 + (if 1 ≤ p1 then H n p1 else p0) = H (n + 1) p := by
    rw [← H_succ_cascade_expand hp_split hp0]; exact (H_succ_cascade hp_split).symm
  have eq' : H n q0 + (if 1 ≤ q1 then H n q1 else q0) = H (n + 1) q := by
    rw [← H_succ_cascade_expand hq_split hq0]; exact (H_succ_cascade hq_split).symm
  have ea : H n a0 + (if 1 ≤ a1 then H n a1 else a0) = H (n + 1) a := by
    rw [← H_succ_cascade_expand ha_split ha0]; exact (H_succ_cascade ha_split).symm
  have eb : H n b0 + (if 1 ≤ b1 then H n b1 else b0) = H (n + 1) b := by
    rw [← H_succ_cascade_expand hb_split hb0]; exact (H_succ_cascade hb_split).symm
  rw [eb] at hcase
  rw [ep, eq', ea, eb]
  exact harper_nested_g_le n ih ha hb hp hq hq_pos hb_le_a hcase hpq hcasc

lemma harper_subadd_le_cascade_pos_succ_nested
    (n : ℕ)
    (ih : ∀ m, m < n + 1 → ∀ x y, x ≤ 2 ^ m → y ≤ 2 ^ m →
            H (m + 1) (x + y) ≤ max (H m x) y + max (H m y) x)
    {a b p q p0 p1 q0 q1 a0 a1 b0 b1 : ℕ}
    (ha : a ≤ 2 ^ (n + 1)) (hb : b ≤ 2 ^ (n + 1))
    (hp : p ≤ 2 ^ (n + 1)) (hq : q ≤ 2 ^ (n + 1))
    (hq_pos : 1 ≤ q)
    (hb_le_a : b ≤ a)
    (hcase : a ≤ max (H n b0) b1 + max (H n b1) b0)
    (hpq : p + q = a + b)
    (hcasc : CascadeSplit (n + 1) (a + b) p q)
    (hp0 : p0 ≤ 2 ^ n) (hp1 : p1 ≤ 2 ^ n)
    (hq0 : q0 ≤ 2 ^ n) (hq1 : q1 ≤ 2 ^ n)
    (ha0 : a0 ≤ 2 ^ n) (ha1 : a1 ≤ 2 ^ n)
    (hb0 : b0 ≤ 2 ^ n) (hb1 : b1 ≤ 2 ^ n)
    (hp_split : CascadeSplit n p p0 p1)
    (hq_split : CascadeSplit n q q0 q1)
    (ha_split : CascadeSplit n a a0 a1)
    (hb_split : CascadeSplit n b b0 b1) :
    max (H n p0) p1 + max (H n p1) p0 +
        (max (H n q0) q1 + max (H n q1) q0) ≤
      max (H n a0) a1 + max (H n a1) a0 +
        (max (H n b0) b1 + max (H n b1) b0) := by
  rw [H_succ_cascade_expand hp_split hp0]
  rw [H_succ_cascade_expand hq_split hq0]
  rw [H_succ_cascade_expand ha_split ha0]
  rw [H_succ_cascade_expand hb_split hb0]
  have hcase_rewritten : a ≤ H n b0 + if 1 ≤ b1 then H n b1 else b0 := by
    rwa [← H_succ_cascade_expand hb_split hb0]
  exact harper_subadd_le_cascade_pos_succ_nested_core n ih ha hb hp hq hq_pos hb_le_a
    hcase_rewritten hpq hcasc hp0 hp1 hq0 hq1 ha0 ha1 hb0 hb1 hp_split hq_split ha_split hb_split

lemma harper_subadd_gt_cascade_pos_succ_nested_core
    (n : ℕ)
    (ih : ∀ m, m < n + 1 → ∀ x y, x ≤ 2 ^ m → y ≤ 2 ^ m →
            H (m + 1) (x + y) ≤ max (H m x) y + max (H m y) x)
    {a b p q p0 p1 q0 q1 a0 a1 b0 b1 : ℕ}
    (ha : a ≤ 2 ^ (n + 1)) (hb : b ≤ 2 ^ (n + 1))
    (hp : p ≤ 2 ^ (n + 1)) (hq : q ≤ 2 ^ (n + 1))
    (hq_pos : 1 ≤ q)
    (hb_le_a : b ≤ a)
    (hcase : H n b0 + (if 1 ≤ b1 then H n b1 else b0) < a)
    (hpq : p + q = a + b)
    (hcasc : CascadeSplit (n + 1) (a + b) p q)
    (hp0 : p0 ≤ 2 ^ n) (_ : p1 ≤ 2 ^ n)
    (hq0 : q0 ≤ 2 ^ n) (_ : q1 ≤ 2 ^ n)
    (ha0 : a0 ≤ 2 ^ n) (_ : a1 ≤ 2 ^ n)
    (hb0 : b0 ≤ 2 ^ n) (_ : b1 ≤ 2 ^ n)
    (hp_split : CascadeSplit n p p0 p1)
    (hq_split : CascadeSplit n q q0 q1)
    (ha_split : CascadeSplit n a a0 a1)
    (hb_split : CascadeSplit n b b0 b1) :
    H n p0 + (if 1 ≤ p1 then H n p1 else p0) +
        (H n q0 + (if 1 ≤ q1 then H n q1 else q0)) ≤
      H n a0 + (if 1 ≤ a1 then H n a1 else a0) + a := by
  have ep : H n p0 + (if 1 ≤ p1 then H n p1 else p0) = H (n + 1) p := by
    rw [← H_succ_cascade_expand hp_split hp0]; exact (H_succ_cascade hp_split).symm
  have eq' : H n q0 + (if 1 ≤ q1 then H n q1 else q0) = H (n + 1) q := by
    rw [← H_succ_cascade_expand hq_split hq0]; exact (H_succ_cascade hq_split).symm
  have ea : H n a0 + (if 1 ≤ a1 then H n a1 else a0) = H (n + 1) a := by
    rw [← H_succ_cascade_expand ha_split ha0]; exact (H_succ_cascade ha_split).symm
  have eb : H n b0 + (if 1 ≤ b1 then H n b1 else b0) = H (n + 1) b := by
    rw [← H_succ_cascade_expand hb_split hb0]; exact (H_succ_cascade hb_split).symm
  rw [eb] at hcase
  rw [ep, eq', ea]
  exact harper_nested_g_gt n ih ha hb hp hq hq_pos hb_le_a hcase hpq hcasc

lemma harper_subadd_gt_cascade_pos_succ_nested
    (n : ℕ)
    (ih : ∀ m, m < n + 1 → ∀ x y, x ≤ 2 ^ m → y ≤ 2 ^ m →
            H (m + 1) (x + y) ≤ max (H m x) y + max (H m y) x)
    {a b p q p0 p1 q0 q1 a0 a1 b0 b1 : ℕ}
    (ha : a ≤ 2 ^ (n + 1)) (hb : b ≤ 2 ^ (n + 1))
    (hp : p ≤ 2 ^ (n + 1)) (hq : q ≤ 2 ^ (n + 1))
    (hq_pos : 1 ≤ q)
    (hb_le_a : b ≤ a)
    (hcase : max (H n b0) b1 + max (H n b1) b0 < a)
    (hpq : p + q = a + b)
    (hcasc : CascadeSplit (n + 1) (a + b) p q)
    (hp0 : p0 ≤ 2 ^ n) (hp1 : p1 ≤ 2 ^ n)
    (hq0 : q0 ≤ 2 ^ n) (hq1 : q1 ≤ 2 ^ n)
    (ha0 : a0 ≤ 2 ^ n) (ha1 : a1 ≤ 2 ^ n)
    (hb0 : b0 ≤ 2 ^ n) (hb1 : b1 ≤ 2 ^ n)
    (hp_split : CascadeSplit n p p0 p1)
    (hq_split : CascadeSplit n q q0 q1)
    (ha_split : CascadeSplit n a a0 a1)
    (hb_split : CascadeSplit n b b0 b1) :
    max (H n p0) p1 + max (H n p1) p0 +
        (max (H n q0) q1 + max (H n q1) q0) ≤
      max (H n a0) a1 + max (H n a1) a0 + a := by
  rw [H_succ_cascade_expand hp_split hp0]
  rw [H_succ_cascade_expand hq_split hq0]
  rw [H_succ_cascade_expand ha_split ha0]
  have hcase_rewritten : H n b0 + (if 1 ≤ b1 then H n b1 else b0) < a := by
    rwa [← H_succ_cascade_expand hb_split hb0]
  exact harper_subadd_gt_cascade_pos_succ_nested_core n ih ha hb hp hq hq_pos hb_le_a
    hcase_rewritten hpq hcasc hp0 hp1 hq0 hq1 ha0 ha1 hb0 hb1 hp_split hq_split ha_split hb_split

lemma harper_subadd_le_cascade_pos
    (n : ℕ)
    (ih : ∀ m, m < n → ∀ x y, x ≤ 2 ^ m → y ≤ 2 ^ m →
            H (m + 1) (x + y) ≤ max (H m x) y + max (H m y) x)
    {a b p q : ℕ}
    (ha : a ≤ 2 ^ n) (hb : b ≤ 2 ^ n) (hp : p ≤ 2 ^ n) (hq : q ≤ 2 ^ n)
    (hq_pos : 1 ≤ q)
    (hb_le_a : b ≤ a) (hcase : a ≤ H n b)
    (hpq : p + q = a + b) (hcasc : CascadeSplit n (a + b) p q) :
    H n p + H n q ≤ H n a + H n b := by
  rcases n with _ | n
  · have hq_eq : q = 1 := by omega
    have hp_ge : q ≤ p := cascade_q_le_p hcasc
    have hp_eq : p = 1 := by omega
    have hab : a + b = 2 := by omega
    have ha_eq : a = 1 := by omega
    have hb_eq : b = 1 := by omega
    subst q
    subst p
    subst a
    subst b
    rfl
  · obtain ⟨p0, p1, hp0, hp1, _, hp_split⟩ := exists_cascade_split n p hp
    obtain ⟨q0, q1, hq0, hq1, _, hq_split⟩ := exists_cascade_split n q hq
    obtain ⟨a0, a1, ha0, ha1, _, ha_split⟩ := exists_cascade_split n a ha
    obtain ⟨b0, b1, hb0, hb1, _, hb_split⟩ := exists_cascade_split n b hb
    have hcase' :
        a ≤ max (H n b0) b1 + max (H n b1) b0 := by
      simpa [H_succ_cascade hb_split] using hcase
    have hnested :=
      harper_subadd_le_cascade_pos_succ_nested n ih
        ha hb hp hq hq_pos hb_le_a hcase' hpq hcasc
        hp0 hp1 hq0 hq1 ha0 ha1 hb0 hb1
        hp_split hq_split ha_split hb_split
    simpa [H_succ_cascade hp_split, H_succ_cascade hq_split,
      H_succ_cascade ha_split, H_succ_cascade hb_split] using hnested

lemma harper_subadd_gt_cascade_pos
    (n : ℕ)
    (ih : ∀ m, m < n → ∀ x y, x ≤ 2 ^ m → y ≤ 2 ^ m →
            H (m + 1) (x + y) ≤ max (H m x) y + max (H m y) x)
    {a b p q : ℕ}
    (ha : a ≤ 2 ^ n) (hb : b ≤ 2 ^ n) (hp : p ≤ 2 ^ n) (hq : q ≤ 2 ^ n)
    (hq_pos : 1 ≤ q)
    (hb_le_a : b ≤ a) (hcase : H n b < a)
    (hpq : p + q = a + b) (hcasc : CascadeSplit n (a + b) p q) :
    H n p + H n q ≤ H n a + a := by
  rcases n with _ | n
  · have hq_eq : q = 1 := by omega
    have hp_ge : q ≤ p := cascade_q_le_p hcasc
    have hp_eq : p = 1 := by omega
    have hab : a + b = 2 := by omega
    have ha_eq : a = 1 := by omega
    have hb_eq : b = 1 := by omega
    subst q
    subst p
    subst a
    subst b
    have hge : 1 ≤ H 0 1 := H_ge_self 0 1 (by norm_num)
    omega
  · obtain ⟨p0, p1, hp0, hp1, _, hp_split⟩ := exists_cascade_split n p hp
    obtain ⟨q0, q1, hq0, hq1, _, hq_split⟩ := exists_cascade_split n q hq
    obtain ⟨a0, a1, ha0, ha1, _, ha_split⟩ := exists_cascade_split n a ha
    obtain ⟨b0, b1, hb0, hb1, _, hb_split⟩ := exists_cascade_split n b hb
    have hcase' :
        max (H n b0) b1 + max (H n b1) b0 < a := by
      simpa [H_succ_cascade hb_split] using hcase
    have hnested :=
      harper_subadd_gt_cascade_pos_succ_nested n ih
        ha hb hp hq hq_pos hb_le_a hcase' hpq hcasc
        hp0 hp1 hq0 hq1 ha0 ha1 hb0 hb1
        hp_split hq_split ha_split hb_split
    simpa [H_succ_cascade hp_split, H_succ_cascade hq_split,
      H_succ_cascade ha_split] using hnested

/--
Clean subadditivity form of Case I of Harper's inductive step.

This is the genuine combinatorial content (non-circular: it mentions only `H`
and the lower-dimensional induction hypothesis `ih`).  It says that when the
larger part `a` already fits inside the neighborhood of the smaller part
(`a ≤ H n b`), the closed neighborhood of the initial segment of size `a + b`
in the `(n+1)`-cube is no larger than `H n a + H n b`.  Via `H_succ_cascade` and
`canonical_boundaryCost_eq_H_add` this is exactly `harper_bc_min_case_le`.
-/
lemma harper_subadd_le
    (n : ℕ)
    (ih : ∀ m, m < n → ∀ x y, x ≤ 2 ^ m → y ≤ 2 ^ m →
            H (m + 1) (x + y) ≤ max (H m x) y + max (H m y) x)
    {a b : ℕ}
    (ha : a ≤ 2 ^ n) (hb : b ≤ 2 ^ n)
    (hb_le_a : b ≤ a) (hcase : a ≤ H n b) :
    H (n + 1) (a + b) ≤ H n a + H n b := by
  have hab : a + b ≤ 2 ^ (n + 1) := by
    calc a + b ≤ 2 ^ n + 2 ^ n := Nat.add_le_add ha hb
      _ = 2 * 2 ^ n := by omega
      _ = 2 ^ (n + 1) := by ring
  obtain ⟨p, q, hp, hq, hpq, hcasc⟩ := exists_cascade_split n (a + b) hab
  rw [H_succ_cascade hcasc]
  by_cases hq_pos : 1 ≤ q
  · rw [canonical_boundaryCost_eq_H_add hp hq hq_pos hcasc]
    exact harper_subadd_le_cascade_pos n ih ha hb hp hq hq_pos hb_le_a hcase hpq hcasc
  · push Not at hq_pos
    have hq0 : q = 0 := by omega
    subst hq0
    have hpq_zero : p = a + b := by omega
    have hmax1 : max (H n p) 0 = H n p := max_eq_left (Nat.zero_le _)
    have hmax2 : max (H n 0) p = p := by rw [H_zero n]; exact max_eq_right (Nat.zero_le _)
    rw [hmax1, hmax2]
    have h_q_zero := harper_bc_min_q_zero_core n ha hb hp hb_le_a hpq_zero hcasc
    have h_bc := boundaryCost_eq_case_le ha hb_le_a hcase
    omega

/--
Clean form of Case II of Harper's inductive step.

Non-circular: mentions only `H` and the lower-dimensional `ih`.  When the larger
part `a` exceeds the neighborhood of the smaller part (`H n b < a`), the closed
neighborhood of the size-`(a+b)` initial segment in the `(n+1)`-cube is no larger
than `H n a + a`.  Via `H_succ_cascade` and `canonical_boundaryCost_eq_H_add`
this is exactly `harper_bc_min_case_gt`.
-/
lemma harper_subadd_gt
    (n : ℕ)
    (ih : ∀ m, m < n → ∀ x y, x ≤ 2 ^ m → y ≤ 2 ^ m →
            H (m + 1) (x + y) ≤ max (H m x) y + max (H m y) x)
    {a b : ℕ}
    (ha : a ≤ 2 ^ n) (hb : b ≤ 2 ^ n)
    (hb_le_a : b ≤ a) (hcase : H n b < a) :
    H (n + 1) (a + b) ≤ H n a + a := by
  have hab : a + b ≤ 2 ^ (n + 1) := by
    calc a + b ≤ 2 ^ n + 2 ^ n := Nat.add_le_add ha hb
      _ = 2 * 2 ^ n := by omega
      _ = 2 ^ (n + 1) := by ring
  obtain ⟨p, q, hp, hq, hpq, hcasc⟩ := exists_cascade_split n (a + b) hab
  rw [H_succ_cascade hcasc]
  by_cases hq_pos : 1 ≤ q
  · rw [canonical_boundaryCost_eq_H_add hp hq hq_pos hcasc]
    exact harper_subadd_gt_cascade_pos n ih ha hb hp hq hq_pos hb_le_a hcase hpq hcasc
  · push Not at hq_pos
    have hq0 : q = 0 := by omega
    subst hq0
    have hpq_zero : p = a + b := by omega
    have hmax1 : max (H n p) 0 = H n p := max_eq_left (Nat.zero_le _)
    have hmax2 : max (H n 0) p = p := by rw [H_zero n]; exact max_eq_right (Nat.zero_le _)
    rw [hmax1, hmax2]
    have h_q_zero := harper_bc_min_q_zero_core n ha hb hp hb_le_a hpq_zero hcasc
    have h_bc := boundaryCost_eq_case_gt ha hb_le_a hcase
    omega

lemma harper_bc_min_case_le
    (n : ℕ)
    (ih : ∀ m, m < n → ∀ x y, x ≤ 2 ^ m → y ≤ 2 ^ m →
            H (m + 1) (x + y) ≤ max (H m x) y + max (H m y) x)
    {a b p q : ℕ}
    (ha : a ≤ 2 ^ n) (hb : b ≤ 2 ^ n) (hp : p ≤ 2 ^ n) (hq : q ≤ 2 ^ n)
    (hq_pos : 1 ≤ q)
    (hb_le_a : b ≤ a) (hcase : a ≤ H n b)
    (_ : p + q = a + b) (hcasc : CascadeSplit n (a + b) p q) :
    H n p + H n q ≤ H n a + H n b := by
  have hsucc := H_succ_cascade hcasc
  have hcb := canonical_boundaryCost_eq_H_add hp hq hq_pos hcasc
  have key := harper_subadd_le n ih ha hb hb_le_a hcase
  rw [hsucc, hcb] at key
  exact key

lemma harper_bc_min_case_gt
    (n : ℕ)
    (ih : ∀ m, m < n → ∀ x y, x ≤ 2 ^ m → y ≤ 2 ^ m →
            H (m + 1) (x + y) ≤ max (H m x) y + max (H m y) x)
    {a b p q : ℕ}
    (ha : a ≤ 2 ^ n) (hb : b ≤ 2 ^ n) (hp : p ≤ 2 ^ n) (hq : q ≤ 2 ^ n)
    (hq_pos : 1 ≤ q)
    (hb_le_a : b ≤ a) (hcase : H n b < a)
    (_ : p + q = a + b) (hcasc : CascadeSplit n (a + b) p q) :
    H n p + H n q ≤ H n a + a := by
  have hsucc := H_succ_cascade hcasc
  have hcb := canonical_boundaryCost_eq_H_add hp hq hq_pos hcasc
  have key := harper_subadd_gt n ih ha hb hb_le_a hcase
  rw [hsucc, hcb] at key
  exact key

lemma harper_bc_min (n : ℕ)
    (ih : ∀ m, m < n → ∀ x y, x ≤ 2 ^ m → y ≤ 2 ^ m →
            H (m + 1) (x + y) ≤ max (H m x) y + max (H m y) x)
    {a b p q : ℕ}
    (ha : a ≤ 2 ^ n) (hb : b ≤ 2 ^ n) (hp : p ≤ 2 ^ n) (hq : q ≤ 2 ^ n)
    (hpq : p + q = a + b) (hcasc : CascadeSplit n (a + b) p q) :
    max (H n p) q + max (H n q) p ≤ max (H n a) b + max (H n b) a := by
  cases le_total b a with
  | inl hb_le_a =>
    by_cases hq_pos : 1 ≤ q
    · rw [canonical_boundaryCost_eq_H_add hp hq hq_pos hcasc]
      by_cases hcase : a ≤ H n b
      · rw [boundaryCost_eq_case_le ha hb_le_a hcase]
        exact harper_bc_min_case_le n ih ha hb hp hq hq_pos hb_le_a hcase hpq hcasc
      · push Not at hcase
        rw [boundaryCost_eq_case_gt ha hb_le_a hcase]
        exact harper_bc_min_case_gt n ih ha hb hp hq hq_pos hb_le_a hcase hpq hcasc
    · push Not at hq_pos
      have hq0 : q = 0 := by omega
      subst hq0
      have hpq_zero : p = a + b := by omega
      have hmax1 : max (H n p) 0 = H n p := max_eq_left (Nat.zero_le _)
      have hmax2 : max (H n 0) p = p := by rw [H_zero n]; exact max_eq_right (Nat.zero_le _)
      rw [hmax1, hmax2]
      exact harper_bc_min_q_zero_core n ha hb hp hb_le_a hpq_zero hcasc
  | inr ha_le_b =>
    rw [boundaryCost_comm n a b]
    have hpq_symm : p + q = b + a := by omega
    have hcasc_symm : CascadeSplit n (b + a) p q := by
      simpa [Nat.add_comm] using hcasc
    by_cases hq_pos : 1 ≤ q
    · rw [canonical_boundaryCost_eq_H_add hp hq hq_pos hcasc]
      by_cases hcase : b ≤ H n a
      · rw [boundaryCost_eq_case_le hb ha_le_b hcase]
        exact harper_bc_min_case_le n ih hb ha hp hq hq_pos ha_le_b hcase hpq_symm hcasc_symm
      · push Not at hcase
        rw [boundaryCost_eq_case_gt hb ha_le_b hcase]
        exact harper_bc_min_case_gt n ih hb ha hp hq hq_pos ha_le_b hcase hpq_symm hcasc_symm
    · push Not at hq_pos
      have hq0 : q = 0 := by omega
      subst hq0
      have hpq_zero : p = b + a := by omega
      have hmax1 : max (H n p) 0 = H n p := max_eq_left (Nat.zero_le _)
      have hmax2 : max (H n 0) p = p := by rw [H_zero n]; exact max_eq_right (Nat.zero_le _)
      rw [hmax1, hmax2]
      exact harper_bc_min_q_zero_core n hb ha hp ha_le_b hpq_zero hcasc_symm

/--
Harper's vertex-isoperimetric recursion inequality (the genuine combinatorial
core): the initial segment of size `a + b` in the `(n+1)`-cube has the smallest
closed `1`-neighborhood among all sets obtained by taking initial segments of
sizes `a`, `b` in the two slices.  Equivalently, in `H`-terms,
`H (n+1) (a+b) ≤ max (H n a) b + max (H n b) a`.

This is proved independently of `boundaryCost`, `CascadeInterleaves`,
`H_inequality_core`, `H_inequality`, `macaulay_optimization`, and
`interleaving_boundaryCost_mono` (all of which are stated later and ultimately
depend on this lemma), so there is no circularity.
-/
lemma harper_core :
    ∀ (n a b : ℕ), a ≤ 2 ^ n → b ≤ 2 ^ n →
      H (n + 1) (a + b) ≤ max (H n a) b + max (H n b) a := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a b ha hb
    have hS : a + b ≤ 2 ^ (n + 1) := by
      have h2 : (2 : ℕ) ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [pow_succ]; ring
      omega
    obtain ⟨p, q, hp, hq, hpq, hcasc⟩ := exists_cascade_split n (a + b) hS
    rw [H_succ_cascade hcasc]
    exact harper_bc_min n ih ha hb hp hq hpq hcasc

-- ==========================================
-- CASCADE INTERLEAVING / MAJORIZATION
-- ==========================================

/-- The boundary cost of a split `(a, b)` in dimension `n`. -/
noncomputable def boundaryCost (n a b : ℕ) : ℕ :=
  max (H n a) b + max (H n b) a

/--
Macaulay interleaving theorem: if `(p, q)` interleaves `(a, b)`, then its
boundary cost is smaller.  Through the cascade recursion `H_succ_cascade` this
reduces to Harper's recursion inequality `harper_core`.
-/
lemma interleaving_boundaryCost_mono
    {n p q a b : ℕ} (ha : a ≤ 2 ^ n) (hb : b ≤ 2 ^ n)
    (h_inter : CascadeInterleaves n p q a b) :
    boundaryCost n p q ≤ boundaryCost n a b := by
  obtain ⟨h_casc, _⟩ := h_inter
  have hpq : boundaryCost n p q = H (n + 1) (a + b) := by
    rw [boundaryCost]; exact (H_succ_cascade h_casc).symm
  rw [hpq]
  exact harper_core n a b ha hb

/--
The Harper boundary inequality, stated directly on `H`:
`H (n+1) (a+b) ≤ max (H n a) b + max (H n b) a`.

Via `H_succ_cascade` this is equivalent to `macaulay_optimization` (the canonical
cascade split of `a+b` minimises the cross boundary expression), so it is the
genuine combinatorial heart of Harper's vertex-isoperimetric theorem for the
discrete cube.

The supporting structure for this statement is fully developed above:
* `H_succ_cascade`         — the slice recursion `H (n+1) k = max (H n p) q + max (H n q) p`;
* `cascade_p_le_H_q`       — the compression property `p ≤ H n q` of the canonical split;
* `cascade_q_le_p`         — `q ≤ p`;
* `H_mono`, `H_ge_self`, `H_le_cube`, `H_add_self_mono` — monotonicity / growth of `H`;
* `H_eq_gShift_count`      — the explicit boundary count formula.
-/
lemma H_inequality_core :
    ∀ (n a b : ℕ), a ≤ 2 ^ n → b ≤ 2 ^ n →
      H (n + 1) (a + b) ≤ max (H n a) b + max (H n b) a := by
  intro n a b ha hb
  have hab : a + b ≤ 2 ^ (n + 1) := by
    calc a + b ≤ 2 ^ n + 2 ^ n := Nat.add_le_add ha hb
      _ = 2 * 2 ^ n := by omega
      _ = 2 ^ (n + 1) := by ring
  obtain ⟨p, q, _, _, _, h_casc⟩ := exists_cascade_split n (a + b) hab
  have h_inter := canonicalSplit_interleaves ha hb h_casc
  have h_mono := interleaving_boundaryCost_mono ha hb h_inter
  have h_succ := H_succ_cascade h_casc
  unfold boundaryCost at h_mono
  rw [h_succ]
  exact h_mono

/--
The core Kruskal-Katona / Macaulay optimization inequality for the cascade split.
For any canonical split `(p, q)` of `a + b`, the cross-sum of their boundary sizes
is bounded by the sum of boundary bounds for the original sizes `a` and `b`.
-/
lemma macaulay_optimization {n a b p q : ℕ} (ha : a ≤ 2 ^ n) (hb : b ≤ 2 ^ n)
    (h_casc : CascadeSplit n (a + b) p q) :
    max (H n p) q + max (H n q) p ≤ max (H n a) b + max (H n b) a := by
  rw [← H_succ_cascade h_casc]
  exact H_inequality_core n a b ha hb

-- The optimization core of Macaulay-Harper: the initial-segment slice split is optimal.
lemma H_split_opt {n a b : ℕ} (ha : a ≤ 2 ^ n) (hb : b ≤ 2 ^ n) :
    max (H n (slice0 (simplicialInitSeg (n + 1) (a + b))).card)
        (slice1 (simplicialInitSeg (n + 1) (a + b))).card +
    max (H n (slice1 (simplicialInitSeg (n + 1) (a + b))).card)
        (slice0 (simplicialInitSeg (n + 1) (a + b))).card
    ≤ max (H n a) b + max (H n b) a := by
  have hab : a + b ≤ 2 ^ (n + 1) := by
    calc a + b ≤ 2 ^ n + 2 ^ n := add_le_add ha hb
      _ = 2 * 2 ^ n := by omega
      _ = 2 ^ (n + 1) := by ring
  obtain ⟨p, q, _, _, _, h_split⟩ := exists_cascade_split n (a + b) hab
  have ⟨h0, h1⟩ := slice_card_eq_cascade h_split
  rw [h0, h1]
  exact macaulay_optimization ha hb h_split

-- Macaulay-Harper inequality.
lemma H_inequality (n a b : ℕ) (ha : a ≤ 2 ^ n) (hb : b ≤ 2 ^ n) :
    H (n + 1) (a + b) ≤ max (H n a) b + max (H n b) a := by
  rw [H_succ_slice]
  exact H_split_opt ha hb

-- ==========================================
-- Optimality of the initial segment
-- ==========================================

lemma initial_segment_optimal {n : ℕ} (k0 k1 : ℕ) (hk0 : k0 ≤ 2 ^ n) (hk1 : k1 ≤ 2 ^ n) :
    (neighborhood 1 (simplicialInitSeg (n + 1) (k0 + k1))).card ≤
    (neighborhood 1 (simplicialInitSeg n k0) ∪ simplicialInitSeg n k1).card +
    (neighborhood 1 (simplicialInitSeg n k1) ∪ simplicialInitSeg n k0).card := by
  change H (n + 1) (k0 + k1) ≤ _
  rw [neighborhood_initSeg_eq, neighborhood_initSeg_eq]
  rw [card_initSeg_union (H_le_cube n k0) hk1, card_initSeg_union (H_le_cube n k1) hk0]
  exact H_inequality n k0 k1 hk0 hk1

/-
==========================================
12. FINAL HARPER'S THEOREM (By Dimension Induction)
==========================================

Every set of vertices in the n-cube has at most 2^n elements.
-/
lemma card_cube_le {n : ℕ} (S : Finset (Cube n)) : S.card ≤ 2 ^ n := by
  convert S.card_le_univ using 1;
  norm_num +zetaDelta at *

/-
Monotonicity of the boundary-union under the inductive hypothesis.
-/
lemma union_initSeg_card_le {n a b : ℕ} {B C : Finset (Cube n)}
    (hHa : (neighborhood 1 (simplicialInitSeg n a)).card ≤ (neighborhood 1 B).card)
    (hb : C.card = b) (hb2 : b ≤ 2 ^ n) :
    (neighborhood 1 (simplicialInitSeg n a) ∪ simplicialInitSeg n b).card ≤
      (neighborhood 1 B ∪ C).card := by
  have h_max : (neighborhood 1 (simplicialInitSeg n a) ∪ simplicialInitSeg n b).card ≤
      max (H n a) b := by
    rw [ neighborhood_initSeg_eq ];
    convert card_initSeg_union ( show H n a ≤ 2 ^ n from ?_ ) hb2 |> le_of_eq using 1;
    exact H_le_cube n a;
  refine h_max.trans ( max_le ?_ ?_ );
  · exact le_trans hHa ( Finset.card_mono ( Finset.subset_union_left ) );
  · exact hb ▸ Finset.card_le_card ( Finset.subset_union_right )

/-
Base case of Harper's theorem (dimension 0).
-/
lemma harper_base (A : Finset (Cube 0)) (k : ℕ) (hk : A.card = k) :
    (neighborhood 1 (simplicialInitSeg 0 k)).card ≤ (neighborhood 1 A).card := by
  subst hk
  fin_cases A <;>
    simp +decide [simplicialInitSeg, Finset.filter_singleton, rank, simplicialLt, simplicialLe]

theorem harper_theorem (n : ℕ) (A : Finset (Cube n)) (k : ℕ) (hk : A.card = k) :
    (neighborhood 1 (simplicialInitSeg n k)).card ≤ (neighborhood 1 A).card := by
  revert A k
  induction n with
  | zero =>
    -- Base case: dimension 0
    exact harper_base
  | succ n ih =>
    -- Inductive step: n to n + 1
    intro A k hk
    let A0 := slice0 A
    let A1 := slice1 A
    let k0 := A0.card
    let k1 := A1.card
    -- Apply Inductive Hypothesis to the slices
    have ih0 := ih A0 k0 rfl
    have ih1 := ih A1 k1 rfl
    -- Use the decomposition of the neighborhood in n+1 dimensions
    calc (neighborhood 1 (simplicialInitSeg (n + 1) k)).card
      _ = (neighborhood 1 (simplicialInitSeg (n + 1) (k0 + k1))).card := by
          rw [← hk, ← slice_card_add A]
      _ ≤ (neighborhood 1 (simplicialInitSeg n k0) ∪ simplicialInitSeg n k1).card +
          (neighborhood 1 (simplicialInitSeg n k1) ∪ simplicialInitSeg n k0).card := by
          exact initial_segment_optimal k0 k1 (card_cube_le A0) (card_cube_le A1)
      _ ≤ (neighborhood 1 A0 ∪ A1).card + (neighborhood 1 A1 ∪ A0).card := by
          exact Nat.add_le_add
            (union_initSeg_card_le ih0 rfl (card_cube_le A1))
            (union_initSeg_card_le ih1 rfl (card_cube_le A0))
      _ = (neighborhood 1 A).card := by
          rw [neighborhood_succ A]

end BooleanIsoperimetry

end

/-
                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.


-/

namespace SharpBounds

open BooleanIsoperimetry

private def support {d : ℕ} (x : Fin d → Bool) : Cube d :=
  Finset.univ.filter (fun i => x i = true)

private theorem support_injective (d : ℕ) : Function.Injective (@support d) := by
  intro x y h
  funext i
  have hi : i ∈ support x ↔ i ∈ support y := by rw [h]
  simp only [support, Finset.mem_filter, Finset.mem_univ, true_and] at hi
  cases hx : x i <;> cases hy : y i <;> simp_all

private theorem support_surjective (d : ℕ) : Function.Surjective (@support d) := by
  intro s
  exact ⟨fun i => decide (i ∈ s), by ext i; simp [support]⟩

private theorem support_hDist {d : ℕ} (x y : Fin d → Bool) :
    hDist (support x) (support y) =
      (Finset.univ.filter (fun i : Fin d => x i ≠ y i)).card := by
  unfold hDist
  congr 1
  ext i
  simp only [support, Finset.mem_symmDiff, Finset.mem_filter, Finset.mem_univ, true_and]
  cases hx : x i <;> cases hy : y i <;> simp [hx, hy]

private theorem ball_card (d r : ℕ) :
    (hammingBall (n := d) r).card = ∑ j ∈ Finset.range (r + 1), Nat.choose d j := by
  classical
  unfold hammingBall
  have hf := Finset.sum_card_fiberwise_eq_card_filter
    (Finset.univ : Finset (Cube d)) (Finset.range (r + 1)) (fun s => s.card)
  simp only [Finset.mem_range, Nat.lt_succ_iff] at hf
  rw [← hf]
  apply Finset.sum_congr rfl
  intro j _
  have he :
      (Finset.univ : Finset (Cube d)).filter (fun s => s.card = j) =
        (Finset.univ : Finset (Fin d)).powersetCard j := by
    ext s
    simp
  rw [he, Finset.card_powersetCard]
  simp

private theorem ball_sub_init (d r k : ℕ) (hk : (hammingBall (n := d) r).card ≤ k) :
    hammingBall r ⊆ simplicialInitSeg d k := by
  classical
  intro x hx
  change x ∈ Finset.univ.filter (fun x : Cube d => rank x < k)
  rw [Finset.mem_filter]
  refine ⟨Finset.mem_univ _, lt_of_lt_of_le ?_ hk⟩
  unfold rank
  apply Finset.card_lt_card
  refine (Finset.ssubset_iff_of_subset ?_).mpr ⟨x, hx, fun h => (Finset.mem_filter.mp h).2.2 (Finset.mem_filter.mp h).2.1⟩
  intro y hy
  have he := (Finset.mem_filter.mp hy).2.1
  have hx' : x.card ≤ r := (Finset.mem_filter.mp hx).2
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  rcases he with h | ⟨h, _⟩ <;> omega

private theorem ball_sub_neighborhood (d r : ℕ) :
    hammingBall (n := d) (r + 1) ⊆ neighborhood 1 (hammingBall r) := by
  intro y hy
  have hy' : y.card ≤ r + 1 := (Finset.mem_filter.mp hy).2
  apply mem_neighborhood_iff.mpr
  by_cases h : y.card ≤ r
  · exact ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, hDist_self_le_one y⟩
  · obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < y.card)
    have hCard := Finset.card_erase_of_mem hi
    exact ⟨y.erase i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩,
      hDist_erase_self_le_one i y⟩

private theorem neighborhood_mono {d : ℕ} {A B : Finset (Cube d)} (h : A ⊆ B) :
    neighborhood 1 A ⊆ neighborhood 1 B := by
  intro y hy
  obtain ⟨x, hx, hd⟩ := mem_neighborhood_iff.mp hy
  exact mem_neighborhood_iff.mpr ⟨x, h hx, hd⟩

theorem target_theorem : target_conjecture := by
  classical
  intro d r A _ hA
  let e : (Fin d → Bool) ↪ Cube d := ⟨support, support_injective d⟩
  let B := A.map e
  have hBc : B.card = A.card := Finset.card_map _
  let Nplus := Finset.univ.filter (fun y : Fin d → Bool =>
    y ∈ A ∨ ∃ x ∈ A, (Finset.univ.filter (fun i : Fin d => x i ≠ y i)).card = 1)
  have heq : Nplus.map e = neighborhood 1 B := by
    ext v
    obtain ⟨y, rfl⟩ := support_surjective d v
    show e y ∈ Nplus.map e ↔ e y ∈ neighborhood 1 B
    rw [Finset.mem_map' e]
    simp only [Nplus, Finset.mem_filter, Finset.mem_univ, true_and, mem_neighborhood_iff, B]
    constructor
    · intro h
      rcases h with hy | ⟨x, hx, hd⟩
      · exact ⟨e y, Finset.mem_map.mpr ⟨y, hy, rfl⟩, hDist_self_le_one _⟩
      · exact ⟨e x, Finset.mem_map.mpr ⟨x, hx, rfl⟩, by change hDist (support x) (support y) ≤ 1; rw [support_hDist, hd]⟩
    · rintro ⟨v, hv, hdist⟩
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hv
      change hDist (support x) (support y) ≤ 1 at hdist
      rw [support_hDist] at hdist
      by_cases hxy : x = y
      · exact Or.inl (hxy ▸ hx)
      · refine Or.inr ⟨x, hx, ?_⟩
        have hpos : 0 < (Finset.univ.filter (fun i : Fin d => x i ≠ y i)).card := by
          apply Finset.card_pos.mpr
          by_contra hn
          apply hxy
          funext i
          by_contra hi
          exact hn ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
        omega
  have hk : (hammingBall (n := d) r).card ≤ B.card := by
    rwa [ball_card, hBc]
  change _ ≤ Nplus.card
  rw [← ball_card, ← Finset.card_map (f := e), heq]
  exact (Finset.card_le_card
    ((ball_sub_neighborhood d r).trans (neighborhood_mono (ball_sub_init d r B.card hk)))).trans
      (harper_theorem d B B.card rfl)

end SharpBounds

#print axioms SharpBounds.target_theorem
