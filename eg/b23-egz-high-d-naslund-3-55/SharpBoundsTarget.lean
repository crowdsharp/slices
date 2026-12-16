import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Combinatorics.Additive.AP.Three.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Data.Nat.Cast.Order.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.TypeStar


open Finset Filter
open scoped Classical Topology

namespace SharpBounds

/- @donor: zmod-three-cap-set-to-sequence | Transfer cap-set cardinality bounds to zero-sum triples in sequences. -/
private theorem triple_self_eq_zero {d : ℕ} (a : Fin d → ZMod 3) : a + a + a = 0 := by
  ext j
  change a j + a j + a j = 0
  calc
    _ = (3 : ZMod 3) * a j := by ring
    _ = 0 := by rw [show (3 : ZMod 3) = 0 by decide, zero_mul]

private theorem nsmul_three_eq_zero {d : ℕ} (a : Fin d → ZMod 3) : 3 • a = 0 := by
  simpa only [three_nsmul, add_assoc] using triple_self_eq_zero a

private theorem image_threeAPFree_of_no_triple {d m : ℕ} (s : Fin m → (Fin d → ZMod 3))
    (hno : ¬ ∃ I : Finset (Fin m), I.card = 3 ∧ (∑ i ∈ I, s i) = 0) :
    ThreeAPFree (↑(univ.image s) : Set (Fin d → ZMod 3)) := by
  intro x hx y hy z hz hprog
  have hsum : x + z + y = 0 := by rw [hprog, triple_self_eq_zero]
  by_contra hxy
  have hyz : y ≠ z := by
    intro hyz
    subst z
    apply hxy
    apply add_right_cancel (b := y + y)
    rw [← add_assoc, hsum, ← add_assoc, triple_self_eq_zero]
  have hxz : x ≠ z := by
    intro hxz
    have h2 : x + x = y + y := by simpa only [← hxz] using hprog
    have hnx : x + x = -x := eq_neg_iff_add_eq_zero.2 (triple_self_eq_zero x)
    have hny : y + y = -y := eq_neg_iff_add_eq_zero.2 (triple_self_eq_zero y)
    exact hxy (neg_injective (hnx.symm.trans (h2.trans hny)))
  obtain ⟨i, _, rfl⟩ := mem_image.1 (mem_coe.1 hx)
  obtain ⟨j, _, rfl⟩ := mem_image.1 (mem_coe.1 hy)
  obtain ⟨k, _, rfl⟩ := mem_image.1 (mem_coe.1 hz)
  have hij : i ≠ j := fun h => hxy (congrArg s h)
  have hik : i ≠ k := fun h => hxz (congrArg s h)
  have hkj : k ≠ j := fun h => hyz (congrArg s h.symm)
  apply hno
  refine ⟨{i, k, j}, by simp [hij, hik, hkj], ?_⟩
  simp [hij, hik, hkj, ← add_assoc, hsum]

private theorem card_le_twice_image_of_no_triple {d m : ℕ} (s : Fin m → (Fin d → ZMod 3))
    (hno : ¬ ∃ I : Finset (Fin m), I.card = 3 ∧ (∑ i ∈ I, s i) = 0) :
    m ≤ 2 * (univ.image s).card := by
  classical
  have hfiber (a : Fin d → ZMod 3) : ((univ : Finset (Fin m)).filter (fun i => s i = a)).card ≤ 2 := by
    by_contra! h
    obtain ⟨I, hI, hc⟩ := exists_subset_card_eq (by omega :
      3 ≤ ((univ : Finset (Fin m)).filter (fun i => s i = a)).card)
    apply hno
    refine ⟨I, hc, ?_⟩
    calc
      ∑ i ∈ I, s i = ∑ _i ∈ I, a := sum_congr rfl fun i hi => (mem_filter.1 (hI hi)).2
      _ = 0 := by rw [sum_const, hc]; exact nsmul_three_eq_zero a
  calc
    m = (univ : Finset (Fin m)).card := by simp
    _ = ∑ a ∈ univ.image s, ((univ : Finset (Fin m)).filter (fun i => s i = a)).card :=
      card_eq_sum_card_fiberwise (fun _ h => mem_image_of_mem _ h)
    _ ≤ ∑ _a ∈ univ.image s, 2 := sum_le_sum fun a _ => hfiber a
    _ = _ := by simp [Nat.mul_comm]

/-- A sequence avoiding zero-sum triples uses every cap-set point at most twice. -/
theorem triple_of_cap_bound {r : ℝ}
    (hcap : ∀ {d : ℕ} {A : Finset (Fin d → ZMod 3)}, ThreeAPFree (A : Set (Fin d → ZMod 3)) →
      (A.card : ℝ) ≤ 3 * r ^ d)
    {d m : ℕ} (hm : 6 * r ^ d < (m : ℝ)) (s : Fin m → (Fin d → ZMod 3)) :
    ∃ I : Finset (Fin m), I.card = 3 ∧ (∑ i ∈ I, s i) = 0 := by
  classical
  by_contra hno
  have hA := hcap (image_threeAPFree_of_no_triple s hno)
  have hc : (m : ℝ) ≤ 2 * ((univ.image s).card : ℝ) := by
    exact_mod_cast card_le_twice_image_of_no_triple s hno
  linarith

example (s : Fin 19 → (Fin 1 → ZMod 3)) :
    ∃ I : Finset (Fin 19), I.card = 3 ∧ (∑ i ∈ I, s i) = 0 := by
  refine triple_of_cap_bound (r := 3) ?_ (by norm_num) s
  intro d A _
  have hnat : A.card ≤ 3 ^ d := by
    simpa only [Fintype.card_fun, ZMod.card, Fintype.card_fin] using card_le_univ A
  have hreal : (A.card : ℝ) ≤ (3 : ℝ) ^ d := by exact_mod_cast hnat
  have hpow : 0 ≤ (3 : ℝ) ^ d := by positivity
  linarith
/- @end_donor -/

/-- Airtight Mathlib-bound spec: Naslund (2020) exponential base `C` for the high-dimensional
    Erdős-Ginzburg-Ziv constant `s(ℤ_3^d) ≤ C^d` (Naslund 2020 broke `3^d` to `2.756^d` via slice rank!). -/
def B23EgzHighDNaslund355Bound (C : ℝ) : Prop :=
  ∃ d0 : ℕ, 1 ≤ d0 ∧ ∀ d : ℕ, d0 ≤ d →
    let m : ℕ := Nat.ceil (C ^ d)
    ∀ s : Fin m → (Fin d → ZMod 3),
      ∃ I : Finset (Fin m), I.card = 3 ∧ (∑ i ∈ I, s i) = 0

theorem egz_eventual_of_cap_bound {r C : ℝ} (hr : 0 < r) (hC : r < C)
    (hcap : ∀ {d : ℕ} {A : Finset (Fin d → ZMod 3)}, ThreeAPFree (A : Set (Fin d → ZMod 3)) →
      (A.card : ℝ) ≤ 3 * r ^ d) :
    B23EgzHighDNaslund355Bound C := by
  have hC0 := hr.trans hC
  have hg : Tendsto (fun d : ℕ => (6 : ℝ) * (r / C) ^ d) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      ((div_lt_one hC0).2 hC)).const_mul (6 : ℝ)
  obtain ⟨d0, hd0⟩ := eventually_atTop.1
    (hg.eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1)))
  refine ⟨max 1 d0, le_max_left _ _, fun d hd s => ?_⟩
  have h := hd0 d ((le_max_right _ _).trans hd)
  change (6 : ℝ) * (r / C) ^ d < 1 at h
  rw [div_pow, ← mul_div_assoc] at h
  have hh : 6 * r ^ d < C ^ d := by
    simpa only [one_mul] using (div_lt_iff₀ (pow_pos hC0 _)).1 h
  exact triple_of_cap_bound hcap (hh.trans_le (Nat.le_ceil _)) s

end SharpBounds













/-
CSLib Frontier cap-set proof by Samuel Schlesinger, Apache-2.0.
Original revision: 475f7e0432519773d2c0640a8f48506afcaa7f35.
https://github.com/cslib-community/cslib-frontier
Adaptations for Lean 4.36 bundle the proof and sharpen its rational weight.
-/

/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

-- upstream: candidate



/-!
# Tao's slice-rank method, Ellenberg–Gijswijt & Croot–Lev–Pach cap sets, and Naslund–Sawin bounds

Pure-algebraic, zero-`Real`, zero-`Complex` (`assert_not_exists Real`, `assert_not_exists Complex`)
formalization of Tao's polynomial slice-rank method and its flagship exponential upper and lower
bounds in additive and extremal combinatorics:

1. **Tao's all-field, all-arity diagonal slice-rank theorem** (`hasOrderSliceRankLe_diagonal_iff`,
   after T. Tao, 2016): over every field `F` (including `ZMod 2` and infinite fields) and every
   arity `k ≥ 2`, a hyperdiagonal `k`-tensor on a finite type `A` has slice rank at most `r` if and
   only if `Fintype.card A ≤ r`, proved via a support-maximizing kernel vector lemma
   (`exists_ortho_card_support_ge`).
2. **Tri-colored sum-free and Ellenberg–Gijswijt cap-set bounds**
   (`card_tricoloredSumFree_le_lowDeg`, `tricoloredSumFree_pow_mul_le_all_prime`,
   `card_threeAPFree_le_lowDeg`, `card_threeAPFree_zmod3_cube_le`,
   `card_threeAPFree_all_odd_prime_le`, after Blasiak et al., 2017, and Ellenberg and Gijswijt,
   2017): stated directly on Mathlib's `ThreeAPFree`, giving `m ≤ 3 * lowDegMonomialCount p n` and
   `20 ^ n * m ≤ 3 * (19 * p) ^ n` for every prime `p ≥ 2`; `#A ≤ 3 * lowDegMonomialCount p n` and
   `25 ^ n * #A ≤ 3 * (23 * p) ^ n` for every odd prime `p`; division-free
   `5625 ^ n * #A ^ 3 ≤ 27 * 117649 ^ n` on `(ZMod 3)^n` (`(117649 / 5625)^(1/3) ≈ 2.7552 < 3`);
   and an explicit `20`-element cap set `pellegrinoCap4` in `(ZMod 3)^4` (realizing the maximum cap
   size `20` proved for `PG(4, 3)` by Pellegrino, 1970, as the punctured isotropic cone of an
   elliptic quadric in `AG(4, 3)`) whose elementary coordinate-product powers
   (`exists_threeAPFree_prodConcat`) yield cap sets of size `20 ^ m > 2 ^ (4 * m)` in
   `(ZMod 3)^(4 * m)` (base `20^(1/4) ≈ 2.1147`, whereas generalized product-cap extensions of Edel,
   2004 reach `≈ 2.2174`).
3. **Croot–Lev–Pach exponential `3`-AP-free bound on `(ZMod 4)^n`**
   (`card_zmodFour_threeAPFree_le`, `card_zmodFour_threeAPFree_cube_le`,
   `exists_zmodFour_threeAPFree_six_pow`, after Croot, Lev, and Pach, 2017):
   `#A ≤ 3 * 2 ^ n * ∑ j ∈ range (n / 3 + 1), n.choose j` and
   `#A ^ 3 ≤ 27 * 54 ^ n` (`54 < 64`, achieving base `54^(1/3) ≈ 3.7798 < 4` via the rational-free
   degree split `k = ⌊2 * n / 3⌋`, compared with Croot–Lev–Pach's real-optimized `4^0.926`), paired
   with explicit `3`-AP-free sets of size `6 ^ m > 2 ^ (2 * m)` in `(ZMod 4)^(2 * m)`.
4. **Naslund–Sawin exponential `3`-sunflower-free set-family bounds**
   (`card_uniform_threeSunflowerFree_le`, `card_uniform_threeSunflowerFree_cube_le`,
   `card_threeSunflowerFree_cube_le`, `exists_uniform_threeSunflowerFree_pow`,
   `exists_threeSunflowerFree_three_pow`, after Naslund and Sawin, 2017): stated directly on
   `¬ Cslib.ContainsSunflower 3 ℱ`, giving `4 ^ n * #ℱ ^ 3 ≤ 27 * 27 ^ n` on uniform families and
   `4 ^ n * #ℱ ^ 3 ≤ 27 * (n + 1) ^ 3 * 27 ^ n` on arbitrary `3`-sunflower-free subfamilies of
   `Finset (Fin n)` (base `3 / 2^(2/3) ≈ 1.8899 < 2`), paired with general product powers and an
   explicit `3 ^ m` `(2 * m)`-uniform `3`-sunflower-free family on `Fin (3 * m)`.

## Scope

Cap-set bounds here are specialized to prime fields `ZMod p` (for odd primes `p`) and `ZMod 4`,
rather than general prime-power fields `𝔽_q`.

## Relationship to existing modules

* `CslibFrontier.Foundations.Combinatorics.Sunflower` and `Sunflower/LowerBound` define
  `Cslib.ContainsSunflower` and prove universe-independent bounds for `w`-uniform `r`-sunflower-free
  families (`O(r)^w`), whereas Naslund–Sawin bounds `¬ Cslib.ContainsSunflower 3 ℱ` subfamilies of
  `2^(Fin n)` exponentially below `2 ^ n` as `n → ∞`, and `exists_threeSunflowerFree_three_pow`
  achieves base `3^(1/3)`, improving on the `2^(1/2)` base of `Cslib.Sunflower.graphFamily (Fin m)
  (Fin 2)`.
* Cap-set results use Mathlib's `ThreeAPFree` directly on `Fin n → ZMod p` (for odd `p`,
  `ThreeAPFree` agrees with distinct-triple `3`-AP-freeness `x + y = 2 • z → x = y`, whereas on
  `(ZMod 4)^n`, `2`-torsion makes `ThreeAPFree` strictly stronger than distinct-triple
  `3`-AP-freeness `IsZModFourThreeAPFree`).

## Main definitions

* `Cslib.Combinatorics.SliceRankMethod.IsCoordSlice`,
  `Cslib.Combinatorics.SliceRankMethod.HasOrderSliceRankLe`: single coordinate slices and order-`k`
  slice-rank upper bounds over a commutative semiring.
* `Cslib.Combinatorics.SliceRankMethod.lowDegMonomialCount`: degree-bounded monomial count
  `#{α : Fin n → Fin p | 3 * ∑ i, (α i).val ≤ (p - 1) * n}`.
* `Cslib.Combinatorics.SliceRankMethod.pellegrinoCap4`: the `20`-element punctured quadric cap set
  in `Fin 4 → ZMod 3`.
* `Cslib.Combinatorics.SliceRankMethod.IsZModFourThreeAPFree`,
  `Cslib.Combinatorics.SliceRankMethod.instDecidableIsZModFourThreeAPFree`: distinct-triple
  `3`-AP-free predicate on `Fin n → ZMod 4` (`x + y = 2 • z → x = y`, avoiding the `2`-torsion
  degeneracy of Mathlib's `ThreeAPFree` on `ZMod 4`) and its computable decidability instance.

## Main results

* `Cslib.Combinatorics.SliceRankMethod.exists_ortho_card_support_ge`,
  `Cslib.Combinatorics.SliceRankMethod.hasOrderSliceRankLe_diagonal_iff`: all-field large-support
  kernel vector lemma and Tao's all-field, all-arity (`2 ≤ k`) diagonal slice-rank `iff`.
* `Cslib.Combinatorics.SliceRankMethod.hasOrderSliceRankLe_zero`,
  `Cslib.Combinatorics.SliceRankMethod.HasOrderSliceRankLe.mono`,
  `Cslib.Combinatorics.SliceRankMethod.HasOrderSliceRankLe.add`,
  `Cslib.Combinatorics.SliceRankMethod.HasOrderSliceRankLe.pullback`: structural closure laws for
  `HasOrderSliceRankLe`.
* `Cslib.Combinatorics.SliceRankMethod.card_tricoloredSumFree_le_lowDeg`,
  `Cslib.Combinatorics.SliceRankMethod.tricoloredSumFree_pow_mul_le_all_prime`: all-prime (`p ≥ 2`)
  tri-colored sum-free upper bound and uniform saving `20 ^ n * m ≤ 3 * (19 * p) ^ n`.
* `Cslib.Combinatorics.SliceRankMethod.threeAPFree_zmod3_iff`,
  `Cslib.Combinatorics.SliceRankMethod.card_threeAPFree_le_lowDeg`,
  `Cslib.Combinatorics.SliceRankMethod.card_threeAPFree_zmod3_cube_le`,
  `Cslib.Combinatorics.SliceRankMethod.card_threeAPFree_all_odd_prime_le`: Ellenberg–Gijswijt
  odd-prime cap-set upper bounds on Mathlib's `ThreeAPFree`, `5625 ^ n * #A ^ 3 ≤ 27 * 117649 ^ n`
  on `(ZMod 3)^n`, and universal `25 ^ n * #A ≤ 3 * (23 * p) ^ n`.
* `Cslib.Combinatorics.SliceRankMethod.exists_threeAPFree_prodConcat`,
  `Cslib.Combinatorics.SliceRankMethod.threeAPFree_and_card_pellegrinoCap4`,
  `Cslib.Combinatorics.SliceRankMethod.exists_threeAPFree_zmod3_twenty_pow`: product cap sets,
  verification of `#pellegrinoCap4 = 20`, and `20 ^ m > 2 ^ (4 * m)` cap sets in `(ZMod 3)^(4 * m)`.
* `Cslib.Combinatorics.SliceRankMethod.card_zmodFour_threeAPFree_le`,
  `Cslib.Combinatorics.SliceRankMethod.card_zmodFour_threeAPFree_cube_le`,
  `Cslib.Combinatorics.SliceRankMethod.exists_zmodFour_threeAPFree_six_pow`: Croot–Lev–Pach upper
  bound `#A ^ 3 ≤ 27 * 54 ^ n` and `6 ^ m > 2 ^ (2 * m)` lower bound on `(ZMod 4)^n`.
* `Cslib.Combinatorics.SliceRankMethod.card_uniform_threeSunflowerFree_le`,
  `Cslib.Combinatorics.SliceRankMethod.card_uniform_threeSunflowerFree_cube_le`,
  `Cslib.Combinatorics.SliceRankMethod.card_threeSunflowerFree_cube_le`,
  `Cslib.Combinatorics.SliceRankMethod.exists_uniform_threeSunflowerFree_pow`,
  `Cslib.Combinatorics.SliceRankMethod.exists_threeSunflowerFree_three_pow`: Naslund–Sawin
  uniform and general `3`-sunflower-free upper bounds on `¬ Cslib.ContainsSunflower 3`, general
  uniform product powers, and explicit `3 ^ m` lower-bound families.

## References

* T. Tao, *A symmetric formulation of the Croot–Lev–Pach–Ellenberg–Gijswijt capset bound*, blog note
  (2016) [Tao2016SliceRank].
* J. Blasiak, T. Church, H. Cohn, J. A. Grochow, E. Naslund, W. F. Sawin, and C. Umans, *On cap
  sets and the group-theoretic approach to matrix multiplication*, Discrete Analysis (2017)
  [BlasiakChurchCohnGrochowNaslundSawinUmans2017].
* J. S. Ellenberg and D. Gijswijt, *On large subsets of `𝔽_q^n` with no three-term arithmetic
  progression*, Annals of Mathematics (2017) [EllenbergGijswijt2017].
* G. Pellegrino, *Sul massimo ordine delle calotte in `S_{4, 3}`*, Matematiche (1970)
  [Pellegrino1970]; Y. Edel, *Extensions of generalized product caps*, Designs, Codes and
  Cryptography (2004) [Edel2004].
* E. Croot, V. F. Lev, and P. P. Pach, *Progression-free sets in `ℤ_4^n` are exponentially small*,
  Annals of Mathematics (2017) [CrootLevPach2017].
* E. Naslund and W. F. Sawin, *Upper bounds for sunflower-free sets*, Forum of Mathematics, Sigma
  (2017) [NaslundSawin2017].
-/



namespace Cslib.Combinatorics.SliceRankMethod

open Finset
open scoped BigOperators

universe u v

/-! ### 1. Tao's (2016) all-field, all-arity diagonal slice-rank theorem -/

/-- A function `S : (Fin k → A) → F` is a single coordinate slice along `c : Fin k` if it factors
as `u (x c) * v (x|_{≠ c})`. -/
def IsCoordSlice (F : Type*) [CommSemiring F] {A : Type u} {k : ℕ} (c : Fin k)
    (S : (Fin k → A) → F) : Prop :=
  ∃ (u : A → F) (v : ({i : Fin k // i ≠ c} → A) → F),
    ∀ x : Fin k → A, S x = u (x c) * v (fun i => x i.val)

/-- Order-`k` slice-rank upper bound: `T` is a sum of `r` single-coordinate slices. -/
def HasOrderSliceRankLe (F : Type*) [CommSemiring F] {A : Type u} (k : ℕ)
    (T : (Fin k → A) → F) (r : ℕ) : Prop :=
  ∃ (c : Fin r → Fin k) (S : Fin r → (Fin k → A) → F),
    (∀ t : Fin r, IsCoordSlice F (c t) (S t)) ∧ ∀ x : Fin k → A, T x = ∑ t : Fin r, S t x

/-- The zero `k`-tensor has slice rank `0`. -/
theorem hasOrderSliceRankLe_zero (F : Type*) [CommSemiring F] {A : Type u} (k : ℕ) :
    HasOrderSliceRankLe F k (0 : (Fin k → A) → F) 0 :=
  ⟨Fin.elim0, Fin.elim0, fun t => Fin.elim0 t, fun _ => by
    simp only [univ_eq_empty, sum_empty, Pi.zero_apply]⟩

/-- Monotonicity of `HasOrderSliceRankLe` in the rank bound `r ≤ r'` when `1 ≤ k`. -/
theorem HasOrderSliceRankLe.mono {F : Type*} [CommSemiring F] {A : Type u} {k r r' : ℕ}
    (hk : 1 ≤ k) {T : (Fin k → A) → F} (h : HasOrderSliceRankLe F k T r) (hrr : r ≤ r') :
    HasOrderSliceRankLe F k T r' := by
  rcases h with ⟨c, S, hS, hT⟩
  refine ⟨fun t => if ht : t.val < r then c ⟨t.val, ht⟩ else ⟨0, hk⟩,
    fun t x => if ht : t.val < r then S ⟨t.val, ht⟩ x else 0, fun t => ?_, fun x => ?_⟩
  · by_cases ht : t.val < r
    · simp only [dite_eq_left ht]
      exact hS ⟨t.val, ht⟩
    · simp only [dite_eq_right ht]
      exact ⟨0, 0, fun _ => by simp only [Pi.zero_apply, zero_mul]⟩
  · rw [hT x, ← sum_filter_add_sum_filter_not (univ : Finset (Fin r')) (fun t => t.val < r)]
    have hzero : ∑ t ∈ univ.filter (fun t : Fin r' => ¬ t.val < r),
        (if ht : t.val < r then S ⟨t.val, ht⟩ x else 0) = 0 :=
      sum_eq_zero fun t ht => dite_eq_right (mem_filter.mp ht).right
    rw [hzero, add_zero]
    refine sum_bij (fun (t : Fin r) _ => Fin.castLE hrr t) ?_ ?_ ?_ ?_
    · intro t _
      exact mem_filter.mpr ⟨mem_univ _, t.isLt⟩
    · intro t₁ _ t₂ _ hEq
      exact Fin.castLE_injective hrr hEq
    · intro t ht
      exact ⟨⟨t.val, (mem_filter.mp ht).right⟩, mem_univ _, by ext; rfl⟩
    · intro t _
      simp only [Fin.val_castLE, dite_eq_left t.isLt, Fin.eta]

/-- Subadditivity of `HasOrderSliceRankLe` under pointwise addition of tensors. -/
theorem HasOrderSliceRankLe.add {F : Type*} [CommSemiring F] {A : Type u} {k r₁ r₂ : ℕ}
    {T₁ T₂ : (Fin k → A) → F} (h₁ : HasOrderSliceRankLe F k T₁ r₁)
    (h₂ : HasOrderSliceRankLe F k T₂ r₂) :
    HasOrderSliceRankLe F k (T₁ + T₂) (r₁ + r₂) := by
  rcases h₁ with ⟨c₁, S₁, hS₁, hT₁⟩
  rcases h₂ with ⟨c₂, S₂, hS₂, hT₂⟩
  let e := finSumFinEquiv (m := r₁) (n := r₂)
  refine ⟨fun t => Sum.elim c₁ c₂ (e.symm t),
    fun t x => Sum.elim (fun i => S₁ i x) (fun j => S₂ j x) (e.symm t),
    fun t => ?_, fun x => ?_⟩
  · dsimp only
    rcases h : e.symm t with i | j
    · exact hS₁ i
    · exact hS₂ j
  · simp only [Pi.add_apply, hT₁ x, hT₂ x]
    let g : Fin r₁ ⊕ Fin r₂ → F := Sum.elim (fun i => S₁ i x) (fun j => S₂ j x)
    change (∑ i : Fin r₁, g (Sum.inl i)) + ∑ j : Fin r₂, g (Sum.inr j) =
      ∑ t : Fin (r₁ + r₂), g (e.symm t)
    rw [← Fintype.sum_sum_type g]
    exact (Fintype.sum_equiv e.symm _ g fun _ => rfl).symm

/-- Coordinatewise pullback preserves `HasOrderSliceRankLe`. -/
theorem HasOrderSliceRankLe.pullback {F : Type*} [CommSemiring F] {A : Type u} {B : Type v}
    {k r : ℕ} {T : (Fin k → A) → F} (h : HasOrderSliceRankLe F k T r) (φ : Fin k → B → A) :
    HasOrderSliceRankLe F k (fun y => T (fun i => φ i (y i))) r := by
  rcases h with ⟨c, S, hS, hT⟩
  refine ⟨c, fun t y => S t (fun i => φ i (y i)), fun t => ?_, fun y => hT (fun i => φ i (y i))⟩
  rcases hS t with ⟨u, v, huv⟩
  exact ⟨fun b => u (φ (c t) b), fun z => v (fun i => φ i.val (z i)), fun y => huv _⟩

/-- **All-field large-support orthogonal vector lemma** (valid over every `[Field F]`, including
`ZMod 2` and infinite fields): for any `r₀` functions `u : Fin r₀ → A → F` on a finite type `A`,
there exists `h : A → F` orthogonal to every `u t` whose support has cardinality at least
`Fintype.card A - r₀`. -/
theorem exists_ortho_card_support_ge (F : Type*) [Field F] [DecidableEq F] {A : Type u}
    [Fintype A] {r₀ : ℕ} (u : Fin r₀ → A → F) :
    ∃ h : A → F, (∀ t : Fin r₀, ∑ a : A, u t a * h a = 0) ∧
      Fintype.card A - r₀ ≤ #(univ.filter fun a : A => h a ≠ 0) := by
  let _ : DecidableEq A := Classical.decEq A
  let φ : (A → F) →ₗ[F] (Fin r₀ → F) :=
    { toFun := fun h t => ∑ a : A, u t a * h a
      map_add' := fun h₁ h₂ => by
        ext t
        simp only [Pi.add_apply, mul_add, sum_add_distrib]
      map_smul' := fun c h => by
        ext t
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
        refine sum_congr rfl fun a _ => ?_
        ring }
  let W := LinearMap.ker φ
  have hW_dim : Fintype.card A - r₀ ≤ Module.finrank F W := by
    dsimp only [W]
    have hrn := LinearMap.finrank_range_add_finrank_ker φ
    rw [Module.finrank_pi F] at hrn
    have hran : Module.finrank F (LinearMap.range φ) ≤ r₀ :=
      (Submodule.finrank_le (LinearMap.range φ)).trans
        (by simp only [Module.finrank_pi, Fintype.card_fin, le_rfl])
    omega
  have hgrow : ∀ m ≤ Module.finrank F W,
      ∃ h ∈ W, m ≤ #(univ.filter fun a : A => h a ≠ 0) := by
    intro m hm
    induction m with
    | zero => exact ⟨0, W.zero_mem, Nat.zero_le _⟩
    | succ m ih =>
      obtain ⟨h, hhW, hhm⟩ := ih (Nat.le_of_succ_le hm)
      let supp := univ.filter fun a : A => h a ≠ 0
      change m ≤ #supp at hhm
      by_cases hlt : m + 1 ≤ #supp
      · exact ⟨h, hhW, hlt⟩
      · have hsupp_lt : #supp < Module.finrank F W := by omega
        let ψ : W →ₗ[F] ({a : A // a ∈ supp} → F) :=
          { toFun := fun w i => w.val i.val
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
        have hnot_inj : ¬ Function.Injective ψ := by
          intro hinj
          have hle := LinearMap.finrank_le_finrank_of_injective hinj
          rw [Module.finrank_pi F, Fintype.card_coe] at hle
          omega
        rw [injective_iff_map_eq_zero] at hnot_inj
        push Not at hnot_inj
        obtain ⟨g, hg0, hg_ne⟩ := hnot_inj
        have hg_val_ne : g.val ≠ 0 := fun hv => hg_ne (Subtype.ext hv)
        obtain ⟨a₀, ha₀_ne⟩ : ∃ a₀ : A, g.val a₀ ≠ 0 := by
          by_contra hall
          push Not at hall
          exact hg_val_ne (funext hall)
        have ha₀_not : a₀ ∉ supp := by
          intro ha₀_in
          exact ha₀_ne (congr_fun hg0 ⟨a₀, ha₀_in⟩)
        have hha₀ : h a₀ = 0 := by
          by_contra hh_ne
          exact ha₀_not (mem_filter.mpr ⟨mem_univ _, hh_ne⟩)
        refine ⟨h + g.val, W.add_mem hhW g.property, ?_⟩
        have hsub : insert a₀ supp ⊆ univ.filter (fun a : A => (h + g.val) a ≠ 0) := by
          intro a ha
          rw [mem_filter]
          refine ⟨mem_univ _, ?_⟩
          rcases mem_insert.mp ha with rfl | ha_in
          · simp only [Pi.add_apply, hha₀, zero_add]
            exact ha₀_ne
          · have hg_a : g.val a = 0 := congr_fun hg0 ⟨a, ha_in⟩
            simp only [Pi.add_apply, hg_a, add_zero]
            exact (mem_filter.mp ha_in).right
        have hcard := card_le_card hsub
        rw [card_insert_of_notMem ha₀_not] at hcard
        omega
  obtain ⟨h, hhW, hh_card⟩ := hgrow (Module.finrank F W) le_rfl
  exact ⟨h, fun t => congr_fun (LinearMap.mem_ker.mp hhW) t, hW_dim.trans hh_card⟩

private theorem fin2_eq_zero_of_ne_one : ∀ x : Fin 2, x ≠ 1 → x = 0 := by
  decide

private theorem card_le_of_hasOrderSliceRankLe_diagonal_two (F : Type*) [Field F]
    {A : Type u} [Fintype A] {T : (Fin 2 → A) → F}
    (hdiag : ∀ x : Fin 2 → A, T x ≠ 0 ↔ ∀ i j : Fin 2, x i = x j) {r : ℕ}
    (hr : HasOrderSliceRankLe F 2 T r) : Fintype.card A ≤ r := by
  let _ : DecidableEq F := Classical.decEq F
  let _ : DecidableEq A := Classical.decEq A
  rcases hr with ⟨c, S, hS, hT⟩
  choose u₀ v₀ huv₀ using hS
  have hfact : ∀ t : Fin r, ∃ p q : A → F, ∀ a b : A, S t ![a, b] = p a * q b := by
    intro t
    by_cases hc : c t = 0
    · refine ⟨u₀ t, fun b => v₀ t (fun _ => b), fun a b => ?_⟩
      have hval : (![a, b] : Fin 2 → A) (c t) = a := by
        rw [hc]
        rfl
      rw [huv₀ t ![a, b], hval]
      congr 2
      ext p
      have hi1 : p.val = 1 := Fin.eq_one_of_ne_zero p.val (hc ▸ p.property)
      rw [hi1, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    · have hc1 : c t = 1 := Fin.eq_one_of_ne_zero (c t) hc
      refine ⟨fun a => v₀ t (fun _ => a), u₀ t, fun a b => ?_⟩
      have hval : (![a, b] : Fin 2 → A) (c t) = b := by
        rw [hc1]
        rfl
      rw [huv₀ t ![a, b], hval, mul_comm]
      congr 2
      ext p
      have hi0 : p.val = 0 := fin2_eq_zero_of_ne_one p.val (hc1 ▸ p.property)
      rw [hi0, Matrix.cons_val_zero]
  choose p q hpq using hfact
  let Ψ : (A → F) →ₗ[F] (Fin r → F) :=
    { toFun := fun h t => ∑ b : A, q t b * h b
      map_add' := fun h₁ h₂ => by
        ext t
        simp only [Pi.add_apply, mul_add, sum_add_distrib]
      map_smul' := fun s h => by
        ext t
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
        refine sum_congr rfl fun a _ => ?_
        ring }
  have hinj : Function.Injective Ψ := by
    rw [injective_iff_map_eq_zero]
    intro h hh
    funext a
    have hsum1 : ∑ b : A, T ![a, b] * h b = T ![a, a] * h a := by
      rw [Fintype.sum_eq_single a]
      intro b hba
      have hzero : T ![a, b] = 0 := by
        by_contra hne
        have hall := (hdiag ![a, b]).mp hne 0 1
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hall
        exact hba hall.symm
      rw [hzero, zero_mul]
    have hsum2 : ∑ b : A, T ![a, b] * h b = 0 :=
      calc ∑ b : A, T ![a, b] * h b
          = ∑ b : A, (∑ t : Fin r, p t a * q t b) * h b :=
              sum_congr rfl fun b _ => by
                rw [hT ![a, b]]
                exact congr_arg (· * h b) (sum_congr rfl fun t _ => hpq t a b)
        _ = ∑ t : Fin r, p t a * (∑ b : A, q t b * h b) := by
              simp only [sum_mul, mul_sum, mul_assoc]
              exact sum_comm
        _ = 0 := sum_eq_zero fun t _ => by
              change p t a * Ψ h t = 0
              rw [congr_fun hh t, Pi.zero_apply, mul_zero]
    have haa_ne : T ![a, a] ≠ 0 := by
      rw [hdiag]
      intro i j
      fin_cases i <;> fin_cases j <;> rfl
    exact (mul_eq_zero.mp (hsum1.symm.trans hsum2)).resolve_left haa_ne
  simpa only [Module.finrank_pi, Fintype.card_fin] using
    LinearMap.finrank_le_finrank_of_injective hinj

private theorem contract_sliceRank_succ (F : Type*) [Field F] {m r : ℕ}
    {A : Type u} [Fintype A] {T : (Fin (m + 3) → A) → F}
    {c : Fin r → Fin (m + 3)} {S : Fin r → (Fin (m + 3) → A) → F}
    {u₀ : Fin r → A → F} {v₀ : ∀ t : Fin r, ({i : Fin (m + 3) // i ≠ c t} → A) → F}
    (huv₀ : ∀ t x, S t x = u₀ t (x (c t)) * v₀ t fun i => x i.val)
    (hT : ∀ x, T x = ∑ t : Fin r, S t x)
    {h : A → F} (hortho : ∀ t : Fin r, c t = 0 → ∑ a : A, u₀ t a * h a = 0)
    (B : Finset A) :
    HasOrderSliceRankLe F (m + 2)
      (fun y : Fin (m + 2) → B => ∑ a : A, h a * T (Fin.cons a (fun j => (y j).val)))
      #(univ.filter fun t : Fin r => c t ≠ 0) := by
  let I₀ : Finset (Fin r) := univ.filter fun t => c t = 0
  let I₁ : Finset (Fin r) := univ.filter fun t => c t ≠ 0
  let e₁ : Fin #I₁ ≃ I₁ := (Fintype.equivFinOfCardEq (Fintype.card_coe I₁)).symm
  let c' : Fin #I₁ → Fin (m + 2) := fun s =>
    (c (e₁ s).val).pred (mem_filter.mp (e₁ s).property).right
  have hc'_succ : ∀ s : Fin #I₁, (c' s).succ = c (e₁ s).val := fun s =>
    Fin.succ_pred (c (e₁ s).val) (mem_filter.mp (e₁ s).property).right
  let liftTail : ∀ (s : Fin #I₁) (a : A),
      ({j : Fin (m + 2) // j ≠ c' s} → B) → ({i : Fin (m + 3) // i ≠ c (e₁ s).val} → A) :=
    fun s a z i =>
      if hi0 : i.val = 0 then a
      else (z ⟨i.val.pred hi0, fun hj => i.property
        ((Fin.succ_pred i.val hi0).symm.trans ((congr_arg Fin.succ hj).trans (hc'_succ s)))⟩).val
  let S' : Fin #I₁ → (Fin (m + 2) → B) → F := fun s y =>
    u₀ (e₁ s).val (y (c' s)).val * ∑ a : A, h a * v₀ (e₁ s).val (liftTail s a (fun j => y j.val))
  refine ⟨c', S', fun s => ⟨fun b => u₀ (e₁ s).val b.val,
    fun z => ∑ a : A, h a * v₀ (e₁ s).val (liftTail s a z), fun _ => rfl⟩, fun y => ?_⟩
  have hexp : ∑ a : A, h a * T (Fin.cons a (fun j => (y j).val)) =
      ∑ t : Fin r, ∑ a : A, h a * S t (Fin.cons a (fun j => (y j).val)) := by
    simp only [hT, mul_sum]
    exact sum_comm
  dsimp only
  rw [hexp, ← sum_filter_add_sum_filter_not (univ : Finset (Fin r)) (fun t => c t = 0)]
  have hI₀_zero : ∑ t ∈ I₀, ∑ a : A, h a * S t (Fin.cons a (fun j => (y j).val)) = 0 := by
    refine sum_eq_zero fun t ht => ?_
    have hct0 : c t = 0 := (mem_filter.mp ht).right
    let w : {i : Fin (m + 3) // i ≠ c t} → A := fun i => (y (i.val.pred (hct0 ▸ i.property))).val
    have hSt : ∀ a : A, S t (Fin.cons a (fun j => (y j).val)) = u₀ t a * v₀ t w := fun a => by
      have hhead : (Fin.cons a (fun j => (y j).val) : Fin (m + 3) → A) (c t) = a := by
        rw [hct0, Fin.cons_zero]
      rw [huv₀ t, hhead]
      congr 2
      ext p
      have hi_ne0 : p.val ≠ 0 := hct0 ▸ p.property
      change (Fin.cons a (fun j => (y j).val) : Fin (m + 3) → A) p.val = w p
      dsimp only [w]
      conv_lhs => rw [← Fin.succ_pred p.val hi_ne0, Fin.cons_succ]
    calc ∑ a : A, h a * S t (Fin.cons a (fun j => (y j).val))
        = (∑ a : A, u₀ t a * h a) * v₀ t w := by
          simp only [hSt, sum_mul]
          refine sum_congr rfl fun a _ => ?_
          ring
      _ = 0 := by rw [hortho t hct0, zero_mul]
  change ∑ t ∈ I₀, _ + ∑ t ∈ I₁, _ = _
  rw [hI₀_zero, zero_add]
  symm
  rw [← sum_attach I₁]
  refine Fintype.sum_equiv e₁ _ _ fun s => ?_
  dsimp only [S']
  rw [mul_sum]
  refine sum_congr rfl fun a _ => ?_
  have hhead : (Fin.cons a (fun j => (y j).val) : Fin (m + 3) → A) (c (e₁ s).val) =
      (y (c' s)).val := by
    rw [← hc'_succ s, Fin.cons_succ]
  rw [huv₀ (e₁ s).val, hhead]
  have hv_eq : v₀ (e₁ s).val (fun i =>
        (Fin.cons a (fun j => (y j).val) : Fin (m + 3) → A) i.val) =
      v₀ (e₁ s).val (liftTail s a (fun j => y j.val)) := by
    congr 1
    ext p
    dsimp only [liftTail]
    split_ifs with hi0
    · rw [hi0, Fin.cons_zero]
    · conv_lhs => rw [← Fin.succ_pred p.val hi0, Fin.cons_succ]
  rw [hv_eq]
  ring

private theorem card_le_of_hasOrderSliceRankLe_diagonal (F : Type*) [Field F] :
    ∀ (m : ℕ) {A : Type u} [Fintype A] {T : (Fin (m + 2) → A) → F}
      (_hdiag : ∀ x : Fin (m + 2) → A, T x ≠ 0 ↔ ∀ i j : Fin (m + 2), x i = x j) {r : ℕ},
      HasOrderSliceRankLe F (m + 2) T r → Fintype.card A ≤ r
  | 0, _, _, _, hdiag, _, hr => card_le_of_hasOrderSliceRankLe_diagonal_two F hdiag hr
  | m + 1, A, _, T, hdiag, r, ⟨c, S, hS, hT⟩ => by
    let _ : DecidableEq F := Classical.decEq F
    let _ : DecidableEq A := Classical.decEq A
    choose u₀ v₀ huv₀ using hS
    let I₀ : Finset (Fin r) := univ.filter fun t => c t = 0
    let I₁ : Finset (Fin r) := univ.filter fun t => c t ≠ 0
    have hI_card : #I₀ + #I₁ = r := by
      simpa only [I₀, I₁, card_univ, Fintype.card_fin] using
        card_filter_add_card_filter_not (s := (univ : Finset (Fin r))) (fun t => c t = 0)
    let e₀ : Fin #I₀ ≃ I₀ := (Fintype.equivFinOfCardEq (Fintype.card_coe I₀)).symm
    obtain ⟨h, hortho, hsupp_ge⟩ :=
      exists_ortho_card_support_ge F (fun s : Fin #I₀ => u₀ (e₀ s).val)
    have hortho_I₀ : ∀ t : Fin r, c t = 0 → ∑ a : A, u₀ t a * h a = 0 := fun t ht => by
      simpa only [Equiv.apply_symm_apply] using
        hortho (e₀.symm ⟨t, mem_filter.mpr ⟨mem_univ _, ht⟩⟩)
    let supp : Finset A := univ.filter fun a => h a ≠ 0
    change Fintype.card A - #I₀ ≤ #supp at hsupp_ge
    let T' : (Fin (m + 2) → supp) → F := fun y =>
      ∑ a : A, h a * T (Fin.cons a (fun j => (y j).val))
    have hdiag' : ∀ y : Fin (m + 2) → supp, T' y ≠ 0 ↔ ∀ i j : Fin (m + 2), y i = y j := by
      intro y
      constructor
      · intro hne i j
        by_contra hij
        refine hne (sum_eq_zero fun a _ => ?_)
        have hTa : T (Fin.cons a (fun l => (y l).val)) = 0 := by
          by_contra hTne
          have heq := (hdiag _).mp hTne i.succ j.succ
          simp only [Fin.cons_succ] at heq
          exact hij (Subtype.ext heq)
        rw [hTa, mul_zero]
      · intro hall
        let b₀ := y 0
        have hsingle : T' y = h b₀.val * T (Fin.cons b₀.val (fun j => (y j).val)) := by
          dsimp only [T']
          rw [Fintype.sum_eq_single b₀.val]
          intro a ha
          have hTa : T (Fin.cons a (fun j => (y j).val)) = 0 := by
            by_contra hTne
            have heq := (hdiag _).mp hTne 0 (Fin.succ 0)
            simp only [Fin.cons_zero, Fin.cons_succ] at heq
            exact ha heq
          rw [hTa, mul_zero]
        rw [hsingle]
        refine mul_ne_zero (mem_filter.mp b₀.property).right ((hdiag _).mpr fun i j => ?_)
        refine Fin.cases ?_ (fun i' => ?_) i
        · exact Fin.cases rfl
            (fun j' => by simp only [Fin.cons_zero, Fin.cons_succ, b₀, hall 0 j']) j
        · exact Fin.cases (by simp only [Fin.cons_succ, Fin.cons_zero, b₀, hall i' 0])
            (fun j' => by simp only [Fin.cons_succ, hall i' j']) j
    have hcard_B : Fintype.card supp ≤ #I₁ :=
      card_le_of_hasOrderSliceRankLe_diagonal F m hdiag'
        (contract_sliceRank_succ F huv₀ hT hortho_I₀ supp)
    rw [Fintype.card_coe] at hcard_B
    omega

/-- **Tao's (2016) All-Field, All-Arity Diagonal Slice-Rank Theorem:** for every `[Field F]`,
finite type `A` (including `Empty` and `PUnit`), `k ≥ 2`, and hyperdiagonal `T : (Fin k → A) → F`,
`HasOrderSliceRankLe F k T r ↔ Fintype.card A ≤ r`. -/
theorem hasOrderSliceRankLe_diagonal_iff (F : Type*) [Field F] {A : Type u} [Fintype A]
    {k : ℕ} (hk : 2 ≤ k) {T : (Fin k → A) → F}
    (hdiag : ∀ x : Fin k → A, T x ≠ 0 ↔ ∀ i j : Fin k, x i = x j) (r : ℕ) :
    HasOrderSliceRankLe F k T r ↔ Fintype.card A ≤ r := by
  let _ : DecidableEq F := Classical.decEq F
  let _ : DecidableEq A := Classical.decEq A
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  constructor
  · exact card_le_of_hasOrderSliceRankLe_diagonal F m hdiag
  · intro hcard
    refine HasOrderSliceRankLe.mono (by omega : 1 ≤ m + 2) ?_ hcard
    let e : Fin (Fintype.card A) ≃ A := (Fintype.equivFin A).symm
    let u : Fin (Fintype.card A) → A → F := fun t a =>
      if a = e t then T (fun _ => e t) else 0
    let v : Fin (Fintype.card A) → ({i : Fin (m + 2) // i ≠ 0} → A) → F := fun t z =>
      if ∀ i, z i = e t then 1 else 0
    refine ⟨fun _ => 0, fun t x => u t (x 0) * v t (fun i => x i.val),
      fun t => ⟨u t, v t, fun _ => rfl⟩, fun x => ?_⟩
    rw [Fintype.sum_eq_single (e.symm (x 0))]
    · dsimp only [u, v]
      rw [Equiv.apply_symm_apply, ite_eq_left rfl]
      split_ifs with hall
      · rw [mul_one]
        congr 1
        ext j
        by_cases hj0 : j = 0
        · rw [hj0]
        · exact hall ⟨j, hj0⟩
      · rw [mul_zero]
        by_contra hTne
        have heq := (hdiag x).mp hTne
        exact hall fun i => heq i.val 0
    · intro t ht
      dsimp only [u]
      have hne : x 0 ≠ e t := fun hEq => ht (e.symm_apply_eq.mpr hEq).symm
      rw [ite_eq_right hne, zero_mul]

/-- Shared polynomial-method slice-grouping engine: any `k`-tensor `T` expressed as a linear
combination over `S` of pure products `∏ j : Fin k, basis j (lbl ω j) (x j)` whose label tuple
`lbl ω` always hits `M : Finset μ` in at least one coordinate has slice rank at most `k * #M`. -/
private theorem hasOrderSliceRankLe_of_covered_sum {F : Type*} [CommSemiring F] {A : Type u}
    {ι μ : Type*} {k : ℕ} (S : Finset ι) (M : Finset μ)
    (coef : ι → F) (lbl : ι → Fin k → μ) (basis : Fin k → μ → A → F)
    (hcov : ∀ ω ∈ S, ∃ j : Fin k, lbl ω j ∈ M)
    {T : (Fin k → A) → F}
    (hT : ∀ x : Fin k → A, T x = ∑ ω ∈ S, coef ω * ∏ j : Fin k, basis j (lbl ω j) (x j)) :
    HasOrderSliceRankLe F k T (k * #M) := by
  let _ : DecidableEq μ := Classical.decEq μ
  have hne : ∀ ω : S, (univ.filter fun j : Fin k => lbl ω.val j ∈ M).Nonempty := fun ω => by
    obtain ⟨j, hj⟩ := hcov ω.val ω.property
    exact ⟨j, mem_filter.mpr ⟨mem_univ j, hj⟩⟩
  let pick : S → Fin k := fun ω => (univ.filter fun j : Fin k => lbl ω.val j ∈ M).min' (hne ω)
  have hpick_mem : ∀ ω : S, lbl ω.val (pick ω) ∈ M := fun ω =>
    (mem_filter.mp (min'_mem _ (hne ω))).right
  let tag : S → Fin k × M := fun ω => (pick ω, ⟨lbl ω.val (pick ω), hpick_mem ω⟩)
  have hcard : Fintype.card (Fin k × M) = k * #M := by
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe]
  let e : Fin (k * #M) ≃ Fin k × M := (Fintype.equivFinOfCardEq hcard).symm
  let sliceOf : Fin k × M → (Fin k → A) → F := fun p x =>
    basis p.fst p.snd.val (x p.fst) *
      ∑ ω ∈ S.attach with tag ω = p,
        coef ω.val * ∏ i : {i : Fin k // i ≠ p.fst}, basis i.val (lbl ω.val i.val) (x i.val)
  refine ⟨fun t => (e t).fst, fun t => sliceOf (e t), fun t => ?_, fun x => ?_⟩
  · exact ⟨fun a => basis (e t).fst (e t).snd.val a,
      fun z => ∑ ω ∈ S.attach with tag ω = e t,
        coef ω.val * ∏ i : {i : Fin k // i ≠ (e t).fst}, basis i.val (lbl ω.val i.val) (z i),
      fun _ => rfl⟩
  · rw [hT x, ← sum_attach S]
    have hrew : ∑ t : Fin (k * #M), sliceOf (e t) x = ∑ p : Fin k × M, sliceOf p x :=
      Fintype.sum_equiv e _ _ fun _ => rfl
    rw [hrew, ← sum_fiberwise S.attach tag]
    refine sum_congr rfl fun p _ => ?_
    dsimp only [sliceOf]
    rw [mul_sum]
    refine sum_congr rfl fun ω hω => ?_
    have htag : tag ω = p := (mem_filter.mp hω).right
    have hp_fst : pick ω = p.fst := congr_arg Prod.fst htag
    have hp_snd : lbl ω.val (pick ω) = p.snd.val := congr_arg (fun q => q.snd.val) htag
    rw [Fintype.prod_eq_mul_prod_subtype_ne (fun j => basis j (lbl ω.val j) (x j)) p.fst,
      ← hp_fst, hp_snd]
    ring

/-! ### 2. BCCGNU tri-colored sum-free & Ellenberg–Gijswijt (2017) cap-set theorems -/

/-- Degree-bounded monomial count `#{α : Fin n → Fin p | 3 * ∑ i, (α i).val ≤ (p - 1) * n}`. -/
def lowDegMonomialCount (p n : ℕ) : ℕ :=
  #(univ.filter fun α : Fin n → Fin p => 3 * (∑ i : Fin n, (α i).val) ≤ (p - 1) * n)

private theorem card_powerset_le_eq_sum_choose (n d : ℕ) :
    #(univ.filter fun J : Finset (Fin n) => #J ≤ d) = ∑ j ∈ range (d + 1), n.choose j := by
  have hmaps : ∀ J ∈ univ.filter (fun J : Finset (Fin n) => #J ≤ d), #J ∈ range (d + 1) := by
    intro J hJ
    exact mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hJ).right)
  rw [card_eq_sum_card_fiberwise hmaps]
  refine sum_congr rfl fun j hj => ?_
  have hfilter : (univ.filter fun J : Finset (Fin n) => #J ≤ d).filter (fun J => #J = j) =
      powersetCard j (univ : Finset (Fin n)) := by
    ext J
    simp only [mem_filter, mem_univ, true_and, mem_powersetCard, subset_univ]
    have hjd : j ≤ d := Nat.le_of_lt_succ (mem_range.mp hj)
    exact ⟨fun h => h.right, fun h => ⟨h ▸ hjd, h⟩⟩
  rw [hfilter, card_powersetCard, card_univ, Fintype.card_fin]

/-- Pure-`ℕ` homogenized Cramer bound for `lowDegMonomialCount` cubed. -/
private theorem homog_cramer_cube_le {p n a b : ℕ} (hp : 1 ≤ p) (hab : a ≤ b) :
    (a ^ (p - 1) * b ^ (2 * (p - 1))) ^ n * lowDegMonomialCount p n ^ 3 ≤
      (∑ j ∈ range p, a ^ j * b ^ (p - 1 - j)) ^ (3 * n) := by
  let M : Finset (Fin n → Fin p) :=
    univ.filter fun α => 3 * (∑ i : Fin n, (α i).val) ≤ (p - 1) * n
  let wt : (Fin n → Fin p) → ℕ := fun α => ∏ i : Fin n, (a ^ (α i).val * b ^ (p - 1 - (α i).val))
  have hwt_sum : ∑ α : Fin n → Fin p, wt α = (∑ j ∈ range p, a ^ j * b ^ (p - 1 - j)) ^ n := by
    dsimp only [wt]
    have hps :=
      (Fintype.prod_sum (fun (_ : Fin n) (j : Fin p) => a ^ j.val * b ^ (p - 1 - j.val))).symm
    rw [hps, prod_const, card_univ, Fintype.card_fin]
    congr 1
    exact Fin.sum_univ_eq_sum_range (fun j => a ^ j * b ^ (p - 1 - j)) p
  have hwt_eq : ∀ α : Fin n → Fin p,
      wt α = a ^ (∑ i : Fin n, (α i).val) * b ^ ((p - 1) * n - ∑ i : Fin n, (α i).val) := by
    intro α
    dsimp only [wt]
    rw [prod_mul_distrib, prod_pow_eq_pow_sum, prod_pow_eq_pow_sum]
    congr 2
    have hsum_add : (∑ i : Fin n, (p - 1 - (α i).val)) + ∑ i : Fin n, (α i).val = (p - 1) * n := by
      rw [← sum_add_distrib]
      have each_eq : ∀ i : Fin n, p - 1 - (α i).val + (α i).val = p - 1 := fun i => by
        have hi := (α i).isLt
        omega
      simp_rw [each_eq]
      rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
    omega
  have hterm_le : ∀ α ∈ M, ∀ β ∈ M, ∀ γ ∈ M,
      (a ^ (p - 1) * b ^ (2 * (p - 1))) ^ n ≤ wt α * wt β * wt γ := by
    intro α hα β hβ γ hγ
    have hαd := (mem_filter.mp hα).right
    have hβd := (mem_filter.mp hβ).right
    have hγd := (mem_filter.mp hγ).right
    set dα := ∑ i : Fin n, (α i).val
    set dβ := ∑ i : Fin n, (β i).val
    set dγ := ∑ i : Fin n, (γ i).val
    have hsK : dα + dβ + dγ ≤ (p - 1) * n := by omega
    rw [hwt_eq α, hwt_eq β, hwt_eq γ]
    have hrhs :
        a ^ dα * b ^ ((p - 1) * n - dα) * (a ^ dβ * b ^ ((p - 1) * n - dβ)) *
          (a ^ dγ * b ^ ((p - 1) * n - dγ)) =
        a ^ (dα + dβ + dγ) * b ^ (3 * ((p - 1) * n) - (dα + dβ + dγ)) := by
      have hexp_b : ((p - 1) * n - dα) + ((p - 1) * n - dβ) + ((p - 1) * n - dγ) =
          3 * ((p - 1) * n) - (dα + dβ + dγ) := by omega
      calc
        a ^ dα * b ^ ((p - 1) * n - dα) * (a ^ dβ * b ^ ((p - 1) * n - dβ)) *
            (a ^ dγ * b ^ ((p - 1) * n - dγ))
            = (a ^ dα * a ^ dβ * a ^ dγ) *
                (b ^ ((p - 1) * n - dα) * b ^ ((p - 1) * n - dβ) *
                  b ^ ((p - 1) * n - dγ)) := by ring
        _ = a ^ (dα + dβ + dγ) * b ^ (3 * ((p - 1) * n) - (dα + dβ + dγ)) := by
              rw [← pow_add, ← pow_add, ← pow_add, ← pow_add, hexp_b]
    rw [hrhs, mul_pow, ← pow_mul, ← pow_mul, mul_assoc 2 (p - 1) n]
    have ha_pow : a ^ ((p - 1) * n) =
        a ^ (dα + dβ + dγ) * a ^ ((p - 1) * n - (dα + dβ + dγ)) := by
      rw [← pow_add, show dα + dβ + dγ + ((p - 1) * n - (dα + dβ + dγ)) = (p - 1) * n by omega]
    have h2K_eq : 3 * ((p - 1) * n) - (dα + dβ + dγ) =
        ((p - 1) * n - (dα + dβ + dγ)) + 2 * ((p - 1) * n) := by omega
    rw [ha_pow, h2K_eq, pow_add b, mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hab _))
  let tripleWt : (Fin n → Fin p) × (Fin n → Fin p) × (Fin n → Fin p) → ℕ
    | (α, β, γ) => wt α * wt β * wt γ
  calc
    (a ^ (p - 1) * b ^ (2 * (p - 1))) ^ n * lowDegMonomialCount p n ^ 3
        = ∑ _p₃ ∈ M ×ˢ (M ×ˢ M), (a ^ (p - 1) * b ^ (2 * (p - 1))) ^ n := by
            rw [sum_const, card_product, card_product, smul_eq_mul]
            dsimp only [lowDegMonomialCount, M]
            ring
    _ ≤ ∑ p₃ ∈ M ×ˢ (M ×ˢ M), tripleWt p₃ := by
          refine sum_le_sum fun p₃ hp₃ => ?_
          rcases p₃ with ⟨α, β, γ⟩
          rcases mem_product.mp hp₃ with ⟨h₁, hp₂⟩
          rcases mem_product.mp hp₂ with ⟨h₂, h₃⟩
          exact hterm_le α h₁ β h₂ γ h₃
    _ ≤ ∑ p₃ ∈ (univ : Finset (Fin n → Fin p)) ×ˢ
          ((univ : Finset (Fin n → Fin p)) ×ˢ (univ : Finset (Fin n → Fin p))),
          tripleWt p₃ :=
          sum_le_sum_of_subset (product_subset_product (filter_subset _ _)
            (product_subset_product (filter_subset _ _) (filter_subset _ _)))
    _ = (∑ α : Fin n → Fin p, wt α) ^ 3 := by
          simp only [sum_product, tripleWt, pow_three, mul_assoc]
          rw [sum_mul]
          refine sum_congr rfl fun α _ => ?_
          rw [sum_mul, mul_sum]
          simp only [mul_sum]
    _ = (∑ j ∈ range p, a ^ j * b ^ (p - 1 - j)) ^ (3 * n) := by
          rw [hwt_sum, ← pow_mul, mul_comm n 3]

private theorem fin2_val_eq_ite : ∀ x : Fin 2, x.val = if x = 1 then 1 else 0 := by
  decide

private theorem fin2_eq_of_eq_one_iff : ∀ a b : Fin 2, (a = 1 ↔ b = 1) → a = b := by
  decide

private theorem lowDegMonomialCount_two_eq (n : ℕ) :
    lowDegMonomialCount 2 n = ∑ j ∈ range (n / 3 + 1), n.choose j := by
  rw [← card_powerset_le_eq_sum_choose n (n / 3)]
  dsimp only [lowDegMonomialCount]
  refine card_bij (fun (α : Fin n → Fin 2) _ => univ.filter fun i : Fin n => α i = 1) ?_ ?_ ?_
  · intro α hα
    rw [mem_filter]
    refine ⟨mem_univ _, ?_⟩
    have hdeg := (mem_filter.mp hα).right
    have hsum_eq : ∑ i : Fin n, (α i).val = #(univ.filter fun i : Fin n => α i = 1) := by
      rw [card_filter]
      exact sum_congr rfl fun i _ => fin2_val_eq_ite (α i)
    omega
  · intro α₁ _ α₂ _ hEq
    funext i
    have hmem := Finset.ext_iff.mp hEq i
    simp only [mem_filter, mem_univ, true_and] at hmem
    exact fin2_eq_of_eq_one_iff (α₁ i) (α₂ i) hmem
  · intro J hJ
    refine ⟨fun i => if i ∈ J then 1 else 0, ?_, ?_⟩
    · rw [mem_filter]
      refine ⟨mem_univ _, ?_⟩
      have hJle := (mem_filter.mp hJ).right
      have hsum_J : ∑ i : Fin n, (if i ∈ J then (1 : Fin 2) else 0).val = #J := by
        calc
          ∑ i : Fin n, (if i ∈ J then (1 : Fin 2) else 0).val
              = ∑ i : Fin n, if i ∈ J then 1 else 0 := by
                  refine sum_congr rfl fun i _ => ?_
                  split_ifs <;> rfl
          _ = #J := by simp only [← card_filter, filter_mem_eq_inter, univ_inter]
      dsimp only
      rw [hsum_J]
      omega
    · ext i
      simp only [mem_filter, mem_univ, true_and, ite_eq_left_iff, zero_ne_one, imp_false, not_not]

private theorem homog_cramer_cube_le_of_eq {p n a b A B : ℕ} (hp : 1 ≤ p) (hab : a ≤ b)
    (hA : a ^ (p - 1) * b ^ (2 * (p - 1)) = A)
    (hB : (∑ j ∈ range p, a ^ j * b ^ (p - 1 - j)) ^ 3 = B) :
    A ^ n * lowDegMonomialCount p n ^ 3 ≤ B ^ n := by
  have h := homog_cramer_cube_le (p := p) (n := n) hp hab
  rwa [hA, pow_mul, hB] at h

private theorem four_pow_mul_sum_choose_cube_le (n : ℕ) :
    4 ^ n * (∑ j ∈ range (n / 3 + 1), n.choose j) ^ 3 ≤ 27 ^ n := by
  rw [← lowDegMonomialCount_two_eq]
  exact homog_cramer_cube_le_of_eq (p := 2) (a := 1) (b := 2) (by decide) (by decide)
    (by decide) (by decide)

private theorem finAppend_inj {α : Type*} {n₁ n₂ : ℕ} {u₁ u₂ : Fin n₁ → α} {v₁ v₂ : Fin n₂ → α}
    (h : Fin.append u₁ v₁ = Fin.append u₂ v₂) : u₁ = u₂ ∧ v₁ = v₂ := by
  constructor
  · funext j
    simpa only [Fin.append_left] using congr_fun h (Fin.castAdd n₂ j)
  · funext j
    simpa only [Fin.append_right] using congr_fun h (Fin.natAdd n₁ j)

private theorem finAppend_add {R : Type*} [Add R] {n₁ n₂ : ℕ}
    (u₁ u₂ : Fin n₁ → R) (v₁ v₂ : Fin n₂ → R) :
    Fin.append (u₁ + u₂) (v₁ + v₂) = Fin.append u₁ v₁ + Fin.append u₂ v₂ :=
  funext (Fin.addCases (fun _ => by simp only [Fin.append_left, Pi.add_apply])
    (fun _ => by simp only [Fin.append_right, Pi.add_apply]))

private theorem finAppend_nsmul {R : Type*} [AddMonoid R] {n₁ n₂ : ℕ} (c : ℕ)
    (u : Fin n₁ → R) (v : Fin n₂ → R) :
    Fin.append (c • u) (c • v) = c • Fin.append u v :=
  funext (Fin.addCases (fun _ => by simp only [Fin.append_left, Pi.smul_apply])
    (fun _ => by simp only [Fin.append_right, Pi.smul_apply]))

private def prodConcatFinset {R : Type*} [DecidableEq R] {n₁ n₂ : ℕ}
    (A : Finset (Fin n₁ → R)) (B : Finset (Fin n₂ → R)) : Finset (Fin (n₁ + n₂) → R) :=
  (A ×ˢ B).image fun q => Fin.append q.fst q.snd

private theorem card_prodConcatFinset {R : Type*} [DecidableEq R] {n₁ n₂ : ℕ}
    (A : Finset (Fin n₁ → R)) (B : Finset (Fin n₂ → R)) :
    #(prodConcatFinset A B) = #A * #B := by
  dsimp only [prodConcatFinset]
  have hf_inj : Function.Injective
      (fun q : (Fin n₁ → R) × (Fin n₂ → R) => Fin.append q.fst q.snd) := by
    intro q₁ q₂ hEq
    obtain ⟨h₁, h₂⟩ := finAppend_inj hEq
    exact Prod.ext h₁ h₂
  rw [card_image_of_injective _ hf_inj, card_product]

private theorem prodConcatFinset_threeAP_decomp {R : Type*} [DecidableEq R] [AddMonoid R]
    {n₁ n₂ : ℕ} {A : Finset (Fin n₁ → R)} {B : Finset (Fin n₂ → R)}
    {x y z : Fin (n₁ + n₂) → R} (hx : x ∈ prodConcatFinset A B)
    (hy : y ∈ prodConcatFinset A B) (hz : z ∈ prodConcatFinset A B) (hsum : x + y = 2 • z) :
    ∃ qx qy qz : (Fin n₁ → R) × (Fin n₂ → R),
      qx.fst ∈ A ∧ qx.snd ∈ B ∧ qy.fst ∈ A ∧ qy.snd ∈ B ∧ qz.fst ∈ A ∧ qz.snd ∈ B ∧
        x = Fin.append qx.fst qx.snd ∧ y = Fin.append qy.fst qy.snd ∧
        z = Fin.append qz.fst qz.snd ∧
        qx.fst + qy.fst = 2 • qz.fst ∧ qx.snd + qy.snd = 2 • qz.snd := by
  rcases mem_image.mp hx with ⟨qx, hqx, rfl⟩
  rcases mem_image.mp hy with ⟨qy, hqy, rfl⟩
  rcases mem_image.mp hz with ⟨qz, hqz, rfl⟩
  rcases mem_product.mp hqx with ⟨hxA, hxB⟩
  rcases mem_product.mp hqy with ⟨hyA, hyB⟩
  rcases mem_product.mp hqz with ⟨hzA, hzB⟩
  rw [← finAppend_add, ← finAppend_nsmul] at hsum
  obtain ⟨hsum₁, hsum₂⟩ := finAppend_inj hsum
  exact ⟨qx, qy, qz, hxA, hxB, hyA, hyB, hzA, hzB, rfl, rfl, rfl, hsum₁, hsum₂⟩

private theorem zmod_one_sub_pow_eq_ite (p : ℕ) [Fact p.Prime] (x : ZMod p) :
    1 - x ^ (p - 1) = if x = 0 then 1 else 0 := by
  have hp : p.Prime := Fact.out
  have hp1 : p - 1 ≠ 0 := by
    have := hp.two_le
    omega
  split_ifs with hx
  · rw [hx, zero_pow hp1, sub_zero]
  · rw [ZMod.pow_card_sub_one_eq_one hx, sub_self]

private def localFermatCoef (p : ℕ) : Fin p × Fin p × Fin p → ZMod p
  | (u, v, w) =>
    if u.val = 0 ∧ v.val = 0 ∧ w.val = 0 then 1
    else if u.val + v.val + w.val = p - 1 then
      -((((p - 1).choose (u.val + v.val) * (u.val + v.val).choose u.val : ℕ) : ZMod p))
    else 0

private theorem zmod_add3_pow_eq_sum (p : ℕ) [Fact p.Prime] (a b c : ZMod p) :
    (a + b + c) ^ (p - 1) =
      ∑ τ ∈ univ.filter
          (fun τ : Fin p × Fin p × Fin p =>
            match τ with | (u, v, w) => u.val + v.val + w.val = p - 1),
        (match τ with
          | (u, v, w) =>
            ((((p - 1).choose (u.val + v.val) * (u.val + v.val).choose u.val : ℕ) : ZMod p)) *
              (a ^ u.val * b ^ v.val * c ^ w.val)) := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  rw [add_pow (a + b) c (p - 1), show p - 1 + 1 = p by omega]
  have hexp_ab : ∑ d ∈ range p,
      (a + b) ^ d * c ^ (p - 1 - d) * (((p - 1).choose d : ℕ) : ZMod p) =
      ∑ d ∈ range p, ∑ e ∈ range (d + 1),
        (((p - 1).choose d : ℕ) : ZMod p) * ((d.choose e : ℕ) : ZMod p) *
          (a ^ e * b ^ (d - e) * c ^ (p - 1 - d)) :=
    sum_congr rfl fun d _ => by
      rw [add_pow a b d, sum_mul, sum_mul]
      exact sum_congr rfl fun _ _ => by ring
  rw [hexp_ab, ← sum_sigma (range p) (fun d => range (d + 1)) (fun p₂ =>
    (((p - 1).choose p₂.fst : ℕ) : ZMod p) * ((p₂.fst.choose p₂.snd : ℕ) : ZMod p) *
      (a ^ p₂.snd * b ^ (p₂.fst - p₂.snd) * c ^ (p - 1 - p₂.fst)))]
  refine sum_bij (fun (p₂ : Σ _d : ℕ, ℕ) hp₂ =>
    (⟨p₂.snd, by
      rcases mem_sigma.mp hp₂ with ⟨hd, he⟩
      have := mem_range.mp hd
      have := mem_range.mp he
      omega⟩,
     ⟨p₂.fst - p₂.snd, by rcases mem_sigma.mp hp₂ with ⟨hd, _⟩; have := mem_range.mp hd; omega⟩,
     ⟨p - 1 - p₂.fst, by omega⟩)) ?_ ?_ ?_ ?_
  · intro p₂ hp₂
    rcases mem_sigma.mp hp₂ with ⟨hd, he⟩
    have _ := mem_range.mp hd
    have _ := mem_range.mp he
    exact mem_filter.mpr ⟨mem_univ _, by dsimp only; omega⟩
  · intro ⟨d₁, e₁⟩ hp₁ ⟨d₂, e₂⟩ hp₂ hEq
    rcases mem_sigma.mp hp₁ with ⟨hd₁, _⟩
    rcases mem_sigma.mp hp₂ with ⟨hd₂, _⟩
    have hd₁' : d₁ < p := mem_range.mp hd₁
    have hd₂' : d₂ < p := mem_range.mp hd₂
    have h_e : e₁ = e₂ := congr_arg (fun q => match q with | (x, _, _) => x.val) hEq
    have h_d' : p - 1 - d₁ = p - 1 - d₂ :=
      congr_arg (fun q => match q with | (_, _, z) => z.val) hEq
    have h_d : d₁ = d₂ := by omega
    subst h_d h_e
    rfl
  · intro ⟨u, v, w⟩ hτ
    have heq : u.val + v.val + w.val = p - 1 := (mem_filter.mp hτ).right
    refine ⟨⟨u.val + v.val, u.val⟩,
      mem_sigma.mpr ⟨mem_range.mpr (by dsimp only; omega),
        mem_range.mpr (by dsimp only; omega)⟩, ?_⟩
    ext <;> dsimp only <;> omega
  · intro p₂ hp₂
    rcases mem_sigma.mp hp₂ with ⟨_, he⟩
    have _ := mem_range.mp he
    dsimp only
    rw [show p₂.snd + (p₂.fst - p₂.snd) = p₂.fst by omega, Nat.cast_mul]

private theorem zmod_one_sub_add3_pow_eq_sum (p : ℕ) [Fact p.Prime] (a b c : ZMod p) :
    (1 : ZMod p) - (a + b + c) ^ (p - 1) =
      ∑ τ ∈ univ.filter
          (fun τ : Fin p × Fin p × Fin p =>
            match τ with | (u, v, w) => u.val + v.val + w.val ≤ p - 1),
        localFermatCoef p τ *
          (match τ with | (u, v, w) => a ^ u.val * b ^ v.val * c ^ w.val) := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  let S := univ.filter fun τ : Fin p × Fin p × Fin p =>
    match τ with | (u, v, w) => u.val + v.val + w.val ≤ p - 1
  let τ0 : Fin p × Fin p × Fin p := (⟨0, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩)
  have h0_val : localFermatCoef p τ0 *
      (match τ0 with | (u, v, w) => a ^ u.val * b ^ v.val * c ^ w.val) = 1 := by
    simp only [localFermatCoef, τ0, and_self, ite_true, pow_zero, mul_one]
  have hτ0_mem : τ0 ∈ S := mem_filter.mpr ⟨mem_univ _, by dsimp only [τ0]; omega⟩
  rw [← add_sum_erase S _ hτ0_mem, h0_val, sub_eq_add_neg, add_left_cancel_iff]
  have hsub : univ.filter
      (fun τ : Fin p × Fin p × Fin p => match τ with | (u, v, w) => u.val + v.val + w.val = p - 1) ⊆
      S.erase τ0 := by
    intro ⟨u, v, w⟩ hτ
    have heq : u.val + v.val + w.val = p - 1 := (mem_filter.mp hτ).right
    refine mem_erase.mpr ⟨fun hEq => ?_, mem_filter.mpr ⟨mem_univ _, by omega⟩⟩
    have hu : u.val = 0 := congr_arg (fun q => match q with | (x, _, _) => x.val) hEq
    have hv : v.val = 0 := congr_arg (fun q => match q with | (_, y, _) => y.val) hEq
    have hw : w.val = 0 := congr_arg (fun q => match q with | (_, _, z) => z.val) hEq
    omega
  rw [← sum_subset hsub]
  · rw [zmod_add3_pow_eq_sum p a b c, ← sum_neg_distrib]
    refine sum_congr rfl fun ⟨u, v, w⟩ hτ => ?_
    have heq : u.val + v.val + w.val = p - 1 := (mem_filter.mp hτ).right
    have hnot0 : ¬ (u.val = 0 ∧ v.val = 0 ∧ w.val = 0) := by omega
    simp only [localFermatCoef, hnot0, ite_false, heq, ite_true, neg_mul]
  · intro ⟨u, v, w⟩ hτ hnot
    have hne_eq : u.val + v.val + w.val ≠ p - 1 := fun heq =>
      hnot (mem_filter.mpr ⟨mem_univ _, heq⟩)
    have hne0 : ¬ (u.val = 0 ∧ v.val = 0 ∧ w.val = 0) := by
      rintro ⟨h1, h2, h3⟩
      apply (mem_erase.mp hτ).left
      ext <;> assumption
    simp only [localFermatCoef, hne0, ite_false, hne_eq, zero_mul]

/-- **Blasiak–Church–Cohn–Grochow–Naslund–Sawin–Umans (2017) All-Prime Tri-Colored Sum-Free
Theorem** (covering every prime `p ≥ 2`, including `p = 2`, and all `n, m : ℕ`). -/
theorem card_tricoloredSumFree_le_lowDeg (p : ℕ) [Fact p.Prime] {n m : ℕ}
    (x y z : Fin m → Fin n → ZMod p)
    (hdiag : ∀ i j k : Fin m, x i + y j + z k = 0 ↔ i = j ∧ j = k) :
    m ≤ 3 * lowDegMonomialCount p n := by
  let T : (Fin 3 → Fin m) → ZMod p := fun f =>
    ∏ l : Fin n, (1 - (x (f 0) l + y (f 1) l + z (f 2) l) ^ (p - 1))
  have hT_diag : ∀ f : Fin 3 → Fin m, T f ≠ 0 ↔ ∀ i j : Fin 3, f i = f j := by
    intro f
    have hT_ite : T f = if x (f 0) + y (f 1) + z (f 2) = 0 then 1 else 0 := by
      dsimp only [T]
      simp_rw [zmod_one_sub_pow_eq_ite p]
      by_cases hsum : x (f 0) + y (f 1) + z (f 2) = 0
      · rw [ite_eq_left hsum]
        refine prod_eq_one fun l _ => ite_eq_left ?_
        simpa only [Pi.add_apply, Pi.zero_apply] using congr_fun hsum l
      · rw [ite_eq_right hsum]
        have hex : ∃ l : Fin n, x (f 0) l + y (f 1) l + z (f 2) l ≠ 0 := by
          by_contra hall
          push Not at hall
          exact hsum (funext hall)
        obtain ⟨l₀, hl₀⟩ := hex
        exact prod_eq_zero (mem_univ l₀) (ite_eq_right hl₀)
    rw [hT_ite]
    split_ifs with hsum
    · constructor
      · intro _ i j
        have hij : f 0 = f 1 ∧ f 1 = f 2 := (hdiag (f 0) (f 1) (f 2)).mp hsum
        fin_cases i <;> fin_cases j <;>
          simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, hij.left, hij.right]
      · intro _
        exact one_ne_zero
    · constructor
      · intro h00
        exact absurd rfl h00
      · intro hall
        exact absurd ((hdiag (f 0) (f 1) (f 2)).mpr ⟨hall 0 1, hall 1 2⟩) hsum
  let Lset := univ.filter fun τ : Fin p × Fin p × Fin p =>
    match τ with | (u, v, w) => u.val + v.val + w.val ≤ p - 1
  let S := Fintype.piFinset fun _ : Fin n => Lset
  let M := univ.filter fun α : Fin n → Fin p => 3 * (∑ l : Fin n, (α l).val) ≤ (p - 1) * n
  let lbl : (Fin n → Fin p × Fin p × Fin p) → Fin 3 → (Fin n → Fin p) := fun ω j l =>
    match j, ω l with
    | 0, (u, _, _) => u
    | 1, (_, v, _) => v
    | 2, (_, _, w) => w
  let basis : Fin 3 → (Fin n → Fin p) → Fin m → ZMod p := fun j α i =>
    match j with
    | 0 => ∏ l : Fin n, x i l ^ (α l).val
    | 1 => ∏ l : Fin n, y i l ^ (α l).val
    | 2 => ∏ l : Fin n, z i l ^ (α l).val
  have hcov : ∀ ω ∈ S, ∃ j : Fin 3, lbl ω j ∈ M := by
    intro ω hω
    have hsum_le : (∑ l : Fin n, (lbl ω 0 l).val) + (∑ l : Fin n, (lbl ω 1 l).val) +
        (∑ l : Fin n, (lbl ω 2 l).val) ≤ (p - 1) * n := by
      calc
        (∑ l : Fin n, (lbl ω 0 l).val) + (∑ l : Fin n, (lbl ω 1 l).val) +
            (∑ l : Fin n, (lbl ω 2 l).val)
            = ∑ l : Fin n,
                (match ω l with | (u, v, w) => u.val + v.val + w.val) := by
                rw [← sum_add_distrib, ← sum_add_distrib]
        _ ≤ ∑ _l : Fin n, (p - 1) := by
              refine sum_le_sum fun l _ => ?_
              exact (mem_filter.mp (Fintype.mem_piFinset.mp hω l)).right
        _ = (p - 1) * n := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
    by_cases h0 : 3 * (∑ l : Fin n, (lbl ω 0 l).val) ≤ (p - 1) * n
    · exact ⟨0, mem_filter.mpr ⟨mem_univ _, h0⟩⟩
    · by_cases h1 : 3 * (∑ l : Fin n, (lbl ω 1 l).val) ≤ (p - 1) * n
      · exact ⟨1, mem_filter.mpr ⟨mem_univ _, h1⟩⟩
      · exact ⟨2, mem_filter.mpr ⟨mem_univ _, by omega⟩⟩
  have hT_exp : ∀ f : Fin 3 → Fin m,
      T f = ∑ ω ∈ S, (∏ l : Fin n, localFermatCoef p (ω l)) *
        ∏ j : Fin 3, basis j (lbl ω j) (f j) := by
    intro f
    dsimp only [T]
    simp_rw [zmod_one_sub_add3_pow_eq_sum p]
    rw [prod_univ_sum]
    refine sum_congr rfl fun ω _ => ?_
    rw [prod_mul_distrib]
    congr 1
    rw [Fin.prod_univ_three]
    dsimp only [basis]
    rw [← prod_mul_distrib, ← prod_mul_distrib]
  have hsr : HasOrderSliceRankLe (ZMod p) 3 T (3 * #M) :=
    hasOrderSliceRankLe_of_covered_sum S M (fun ω => ∏ l : Fin n, localFermatCoef p (ω l))
      lbl basis hcov hT_exp
  have hle := (hasOrderSliceRankLe_diagonal_iff (ZMod p) (by decide : 2 ≤ 3) hT_diag (3 * #M)).mp
    hsr
  simpa only [Fintype.card_fin, lowDegMonomialCount, M] using hle

/-- Over `ZMod 3`, Mathlib's `ThreeAPFree` is equivalent to `x + y + z = 0 → x = y ∧ y = z`. -/
theorem threeAPFree_zmod3_iff {n : ℕ} (A : Set (Fin n → ZMod 3)) :
    ThreeAPFree A ↔ ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x + y + z = 0 → x = y ∧ y = z := by
  have hchar : (3 : ZMod 3) = 0 := rfl
  have heq : ∀ x y z : Fin n → ZMod 3, x + y = z + z ↔ x + y + z = 0 := by
    intro x y z
    constructor <;> intro h <;> funext i
    · have hi : x i + y i = z i + z i := by
        simpa only [Pi.add_apply] using congr_fun h i
      simp only [Pi.add_apply, Pi.zero_apply]
      calc
        x i + y i + z i = z i + z i + z i := by rw [hi]
        _ = 3 * z i := by ring
        _ = 0 := by rw [hchar, zero_mul]
    · have hi : x i + y i + z i = 0 := by
        simpa only [Pi.add_apply, Pi.zero_apply] using congr_fun h i
      simp only [Pi.add_apply]
      calc
        x i + y i = (x i + y i + z i) + (z i + z i) - 3 * z i := by ring
        _ = z i + z i := by rw [hi, hchar, zero_add, zero_mul, sub_zero]
  constructor
  · intro hA x hx y hy z hz hsum
    have hxz : x = z := hA hx hz hy ((heq x y z).mpr hsum)
    have hzy : z = y := hA.eq_right hx hz hy ((heq x y z).mpr hsum)
    exact ⟨hxz.trans hzy, hzy.symm⟩
  · intro hA a ha b hb c hc hsum
    obtain ⟨hac, hcb⟩ := hA a ha c hc b hb ((heq a c b).mp hsum)
    exact hac.trans hcb

/-- **Ellenberg–Gijswijt (2017) Cap-Set Theorem** for every odd prime `p` (`p ≠ 2`) and `n : ℕ`,
stated on Mathlib's `ThreeAPFree`. -/
theorem card_threeAPFree_le_lowDeg (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) {n : ℕ}
    {A : Finset (Fin n → ZMod p)} (hA : ThreeAPFree (A : Set (Fin n → ZMod p))) :
    #A ≤ 3 * lowDegMonomialCount p n := by
  have hp_odd : (2 : ZMod p) ≠ 0 := by
    intro h20
    have hdvd : p ∣ 2 :=
      (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa only [Nat.cast_ofNat] using h20)
    have hp_prime : p.Prime := Fact.out
    have hp2 : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    have h2p : 2 ≤ p := hp_prime.two_le
    omega
  let e : Fin #A ≃ A := (Fintype.equivFinOfCardEq (Fintype.card_coe A)).symm
  refine card_tricoloredSumFree_le_lowDeg p
    (fun i => (2 : ZMod p)⁻¹ • (e i).val)
    (fun i => (2 : ZMod p)⁻¹ • (e i).val)
    (fun i => -(e i).val) fun i j k => ?_
  constructor
  · intro hsum
    have hxy : (e i).val + (e j).val = (e k).val + (e k).val := by
      funext l
      have hl : (2 : ZMod p)⁻¹ * (e i).val l + (2 : ZMod p)⁻¹ * (e j).val l + -((e k).val l) = 0 :=
        by simpa only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, Pi.zero_apply, smul_eq_mul] using
          congr_fun hsum l
      simp only [Pi.add_apply]
      calc
        (e i).val l + (e j).val l
            = 2 * ((2 : ZMod p)⁻¹ * ((e i).val l + (e j).val l)) := by
                rw [mul_inv_cancel_left₀ hp_odd]
        _ = 2 * (((2 : ZMod p)⁻¹ * (e i).val l + (2 : ZMod p)⁻¹ * (e j).val l + -((e k).val l)) +
              (e k).val l) := by ring
        _ = (e k).val l + (e k).val l := by rw [hl, zero_add]; ring
    have hik : (e i).val = (e k).val :=
      hA (mem_coe.mpr (e i).property) (mem_coe.mpr (e k).property) (mem_coe.mpr (e j).property) hxy
    have hkj : (e k).val = (e j).val :=
      hA.eq_right (mem_coe.mpr (e i).property) (mem_coe.mpr (e k).property)
        (mem_coe.mpr (e j).property) hxy
    exact ⟨e.injective (Subtype.ext (hik.trans hkj)), e.injective (Subtype.ext hkj.symm)⟩
  · rintro ⟨rfl, rfl⟩
    funext l
    simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, Pi.zero_apply, smul_eq_mul]
    calc
      (2 : ZMod p)⁻¹ * (e i).val l + (2 : ZMod p)⁻¹ * (e i).val l + -((e i).val l)
          = ((2 : ZMod p) * (2 : ZMod p)⁻¹) * (e i).val l - (e i).val l := by ring
      _ = 0 := by rw [mul_inv_cancel₀ hp_odd, one_mul, sub_self]

/-- **Division-free rational Ellenberg–Gijswijt bound on `(ZMod 3)^n`:**
`5625 ^ n * #A ^ 3 ≤ 27 * 117649 ^ n` (`117649 / 5625 ≈ 20.9154 < 27`, effective base
`(117649 / 5625)^(1/3) ≈ 2.7552 < 3`). -/
theorem card_threeAPFree_zmod3_cube_le {n : ℕ} {A : Finset (Fin n → ZMod 3)}
    (hA : ThreeAPFree (A : Set (Fin n → ZMod 3))) :
    5625 ^ n * #A ^ 3 ≤ 27 * 117649 ^ n := by
  have hle : #A ≤ 3 * lowDegMonomialCount 3 n := card_threeAPFree_le_lowDeg 3 (by decide) hA
  have hcube : #A ^ 3 ≤ 27 * lowDegMonomialCount 3 n ^ 3 :=
    (Nat.pow_le_pow_left hle 3).trans_eq (by ring)
  have hcram : 5625 ^ n * lowDegMonomialCount 3 n ^ 3 ≤ 117649 ^ n :=
    homog_cramer_cube_le_of_eq (p := 3) (a := 3) (b := 5) (by decide) (by decide)
      (by decide) (by decide)
  calc 5625 ^ n * #A ^ 3
      ≤ 5625 ^ n * (27 * lowDegMonomialCount 3 n ^ 3) := Nat.mul_le_mul_left _ hcube
    _ = 27 * (5625 ^ n * lowDegMonomialCount 3 n ^ 3) := by ring
    _ ≤ 27 * 117649 ^ n := Nat.mul_le_mul_left 27 hcram



/-- A cap-set cube bound using the rational weight 59307033/100000000. -/
theorem card_threeAPFree_zmod3_sharp_cube_le {n : ℕ} {A : Finset (Fin n → ZMod 3)}
    (hA : ThreeAPFree (A : Set (Fin n → ZMod 3))) :
    (59307033 ^ 2 * 100000000 ^ 4 : ℕ) ^ n * A.card ^ 3 ≤ 27 * ((19448027463263089 : ℕ) ^ 3) ^ n := by
  have hle : A.card ≤ 3 * lowDegMonomialCount 3 n :=
    card_threeAPFree_le_lowDeg 3 (by decide) hA
  have hcube : A.card ^ 3 ≤ 27 * lowDegMonomialCount 3 n ^ 3 :=
    (Nat.pow_le_pow_left hle 3).trans_eq (by ring)
  have hcram : (59307033 ^ 2 * 100000000 ^ 4 : ℕ) ^ n * lowDegMonomialCount 3 n ^ 3 ≤
      ((19448027463263089 : ℕ) ^ 3) ^ n :=
    homog_cramer_cube_le_of_eq (p := 3) (a := 59307033) (b := 100000000)
      (by decide) (by decide) (by decide) (by decide)
  calc
    _ ≤ (59307033 ^ 2 * 100000000 ^ 4 : ℕ) ^ n * (27 * lowDegMonomialCount 3 n ^ 3) :=
      Nat.mul_le_mul_left _ hcube
    _ = 27 * ((59307033 ^ 2 * 100000000 ^ 4 : ℕ) ^ n * lowDegMonomialCount 3 n ^ 3) := by ring
    _ ≤ _ := Nat.mul_le_mul_left 27 hcram

end Cslib.Combinatorics.SliceRankMethod

#print axioms Cslib.Combinatorics.SliceRankMethod.card_threeAPFree_zmod3_sharp_cube_le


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

theorem cap_bound_of_sharp_cube
    (hcap : ∀ {d : ℕ} {A : Finset (Fin d → ZMod 3)},
      ThreeAPFree (A : Set (Fin d → ZMod 3)) →
      (59307033 ^ 2 * 100000000 ^ 4 : ℕ) ^ d * A.card ^ 3 ≤ 27 * ((19448027463263089 : ℕ) ^ 3) ^ d)
    {d : ℕ} {A : Finset (Fin d → ZMod 3)} (hA : ThreeAPFree (A : Set (Fin d → ZMod 3))) :
    (A.card : ℝ) ≤ 3 * (275510461302364/100000000000000 : ℝ) ^ d := by
  let a := (59307033 ^ 2 * 100000000 ^ 4 : ℕ)
  let b := ((19448027463263089 : ℕ) ^ 3)
  let r : ℝ := 275510461302364/100000000000000
  have ha : 0 < (a : ℝ) := by norm_num [a]
  have hb : 0 ≤ (b : ℝ) / (a : ℝ) := by positivity
  have h : (a : ℝ) ^ d * (A.card : ℝ) ^ 3 ≤ 27 * (b : ℝ) ^ d := by
    exact_mod_cast hcap hA
  have hr : (b : ℝ) / (a : ℝ) ≤ r ^ 3 := by norm_num [a, b, r]
  have hcube : (A.card : ℝ) ^ 3 ≤ (3 * r ^ d) ^ 3 := by
    calc
      _ ≤ (27 * (b : ℝ) ^ d) / (a : ℝ) ^ d :=
        (le_div_iff₀ (pow_pos ha _)).2 (by simpa only [mul_comm] using h)
      _ = 27 * ((b : ℝ) / (a : ℝ)) ^ d := by rw [div_pow, mul_div_assoc]
      _ ≤ 27 * (r ^ 3) ^ d := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb hr _) (by norm_num)
      _ = _ := by rw [pow_right_comm r 3 d]; ring
  exact (pow_le_pow_iff_left₀ (Nat.cast_nonneg _) (by positivity) (by decide : 3 ≠ 0)).1 hcube

#print axioms cap_bound_of_sharp_cube

end SharpBounds

namespace SharpBounds


theorem target_bound : B23EgzHighDNaslund355Bound (275510461302365/100000000000000) := by
  apply egz_eventual_of_cap_bound (r := (275510461302364/100000000000000 : ℝ))
  · norm_num
  · norm_num
  · intro d A hA
    exact cap_bound_of_sharp_cube
      Cslib.Combinatorics.SliceRankMethod.card_threeAPFree_zmod3_sharp_cube_le hA


#print axioms target_bound

end SharpBounds
