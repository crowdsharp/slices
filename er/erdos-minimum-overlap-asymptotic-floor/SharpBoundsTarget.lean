import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
set_option maxHeartbeats 400000
/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.ErdosMinimumOverlapAsymptoticFloor (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : ErdosMinimumOverlapAsymptoticFloor (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under er/erdos-minimum-overlap-asymptotic-floor/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Open-Problem Frontier Constant — Erdős Minimum Overlap Asymptotic Constant Lower Bound (lim_{n→∞} M(n) / n ≥ C) (`erdos-minimum-overlap-asymptotic-floor`):
    Certified constant C > 0 such that for every ε > 0 and all sufficiently large n, every n-element subset A ⊆ Fin(2n) induces at least (C − ε)n cross-differences at some integer shift k. -/
def ErdosMinimumOverlapAsymptoticFloor (C : ℝ) : Prop :=
  0 < C ∧
  ∀ ε : ℝ, 0 < ε →
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      ∀ A : Finset (Fin (2 * n)), A.card = n →
        ∃ k : ℤ,
          (C - ε) * (n : ℝ) ≤
            ((A.product (Finset.univ \ A)).filter
              (fun p : Fin (2 * n) × Fin (2 * n) => (p.1.val : ℤ) - (p.2.val : ℤ) = k)).card

end SharpBounds

open scoped Classical

namespace ErdosMinOverlapDag.Specs

noncomputable def diffOverlapAt (n : ℕ) (A : Finset (Fin (2 * n))) (k : ℤ) : ℕ :=
  ((A.product (Finset.univ \ A)).filter
    (fun p : Fin (2 * n) × Fin (2 * n) => (p.1.val : ℤ) - (p.2.val : ℤ) = k)).card

/-- Erdős `1 / 4` Averaging Lower Bound Witness (`n² / (4n - 2) > n / 4` for all `n ≥ 1`)! -/
def QuarterDensityAveragingOverlapFloorWitnessSpec : Prop :=
  ∀ (n : ℕ) (A : Finset (Fin (2 * n))),
    1 ≤ n → A.card = n →
    ∃ k : ℤ, (1 / 4 : ℝ) * (n : ℝ) ≤ (diffOverlapAt n A k : ℝ)

/-- Large-`ε` Unconditional Eliminator (`13085 / 100000 ≤ ε`, i.e., `0.38085 - ε ≤ 0.25`)! -/
def LargeEpsilonQuarterErdosOverlapEliminatorSpec : Prop :=
  QuarterDensityAveragingOverlapFloorWitnessSpec →
  ∀ ε : ℝ, (13085 / 100000 : ℝ) ≤ ε →
    ∀ (n : ℕ) (A : Finset (Fin (2 * n))),
      1 ≤ n → A.card = n →
      ∃ k : ℤ, ((38085 / 100000 : ℝ) - ε) * (n : ℝ) ≤ (diffOverlapAt n A k : ℝ)

/-- Scherk `(1 - 1/√2) ≈ 0.29289` Improved Unconditional Eliminator (`88 / 1000 ≤ ε`)! -/
def ScherkTwoNineTwoEightOverlapEliminatorSpec : Prop :=
  ∀ ε : ℝ, (88 / 1000 : ℝ) ≤ ε →
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      ∀ A : Finset (Fin (2 * n)), A.card = n →
        ∃ k : ℤ, ((38085 / 100000 : ℝ) - ε) * (n : ℝ) ≤ (diffOverlapAt n A k : ℝ)

/-- Exact locked Grand Problem target (`summit-erdos-minimum-overlap-limit`). -/
def ApexTargetSpec : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      ∀ A : Finset (Fin (2 * n)), A.card = n →
        ∃ k : ℤ,
          ((38085 / 100000 : ℝ) - ε) * (n : ℝ) ≤
            ((A.product (Finset.univ \ A)).filter
              (fun p : Fin (2 * n) × Fin (2 * n) => (p.1.val : ℤ) - (p.2.val : ℤ) = k)).card

/-- Narrow Gap `0 < ε < 88 / 1000` Haugland Overlap Gate (`0.38085`): closes `ApexTargetSpec`. -/
def NarrowGapErdosMinimumOverlapGateSpec : Prop :=
  QuarterDensityAveragingOverlapFloorWitnessSpec →
  LargeEpsilonQuarterErdosOverlapEliminatorSpec →
  ScherkTwoNineTwoEightOverlapEliminatorSpec →
  (∀ ε : ℝ, 0 < ε → ε < (88 / 1000 : ℝ) →
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      ∀ A : Finset (Fin (2 * n)), A.card = n →
        ∃ k : ℤ, ((38085 / 100000 : ℝ) - ε) * (n : ℝ) ≤ (diffOverlapAt n A k : ℝ)) →
  ApexTargetSpec

end ErdosMinOverlapDag.Specs

open scoped Classical

namespace ErdosMinOverlapDag.ScherkTwoNineTwoEightOverlapEliminator

open ErdosMinOverlapDag.Specs

private theorem largePairBound (n t : ℕ) (A : Finset (Fin (2 * n))) :
    2 * ((A.product (Finset.univ \ A)).filter (fun p =>
      (p.1.val : ℤ) - (p.2.val : ℤ) ∉ Finset.Icc (-(t : ℤ)) (t : ℤ))).card
      ≤ (2 * n - t) * (2 * n - t) := by
  let P := A.product (Finset.univ \ A)
  let F := P.filter (fun p =>
    (p.1.val : ℤ) - (p.2.val : ℤ) ∉ Finset.Icc (-(t : ℤ)) (t : ℤ))
  let l := 2 * n - t
  let S := Finset.range l
  let T := (S.product S).filter (fun p => p.1 < p.2)
  let f (p : Fin (2 * n) × Fin (2 * n)) : ℕ × ℕ :=
    if p.1.val ≤ p.2.val then (p.1.val, p.2.val - t) else (p.2.val, p.1.val - t)
  have hf : Set.MapsTo f (F : Set (Fin (2 * n) × Fin (2 * n))) T := by
    intro p hp
    have hfar := (Finset.mem_filter.mp (show p ∈ F from hp)).2
    simp only [Finset.mem_Icc, not_and_or, not_le] at hfar
    have hx := p.1.isLt
    have hy := p.2.isLt
    change f p ∈ T
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩ <;>
      simp only [S, Finset.mem_range, f] <;> split <;> dsimp [l] <;> omega
  have hi : (F : Set (Fin (2 * n) × Fin (2 * n))).InjOn f := by
    intro p hp q hq he
    have ⟨hpP, hpFar⟩ := Finset.mem_filter.mp (show p ∈ F from hp)
    have ⟨hqP, hqFar⟩ := Finset.mem_filter.mp (show q ∈ F from hq)
    have hpA := Finset.mem_product.mp hpP
    have hqA := Finset.mem_product.mp hqP
    simp only [Finset.mem_Icc, not_and_or, not_le] at hpFar hqFar
    have h₁ := congrArg Prod.fst he
    have h₂ := congrArg Prod.snd he
    by_cases hp' : p.1.val ≤ p.2.val <;> by_cases hq' : q.1.val ≤ q.2.val <;>
      simp only [f, hp', hq', ite_true, ite_false] at h₁ h₂
    · exact Prod.ext (Fin.ext h₁) (Fin.ext (by omega))
    · exact ((Finset.mem_sdiff.mp hqA.2).2 ((Fin.ext h₁) ▸ hpA.1)).elim
    · exact ((Finset.mem_sdiff.mp hpA.2).2 ((Fin.ext h₁).symm ▸ hqA.1)).elim
    · exact Prod.ext (Fin.ext (by omega)) (Fin.ext h₁)
  have hcard : F.card ≤ l.choose 2 := by
    have h := Finset.card_le_card_of_injOn f hf hi
    have hT : T.card = l.choose 2 := by
      change ((S ×ˢ S).filter (fun p => p.1 < p.2)).card = l.choose 2
      rw [Finset.card_product_filter_lt, show S.card = l from Finset.card_range l]
    exact h.trans hT.le
  change 2 * F.card ≤ l * l
  calc
    2 * F.card ≤ 2 * l.choose 2 := Nat.mul_le_mul_left _ hcard
    _ ≤ l * (l - 1) := by
      simpa [Nat.choose_two_right, Nat.mul_comm] using Nat.div_mul_le_self (l * (l - 1)) 2
    _ ≤ l * l := Nat.mul_le_mul_left _ (Nat.sub_le ..)

private theorem fixedLower (n : ℕ) (hn : 100000 ≤ n) (A : Finset (Fin (2 * n)))
    (hA : A.card = n) : ∃ k : ℤ, (5857 / 20000 : ℝ) * (n : ℝ) ≤ (diffOverlapAt n A k : ℝ) := by
  by_contra! hsmall
  let P := A.product (Finset.univ \ A)
  let D (p : Fin (2 * n) × Fin (2 * n)) : ℤ := (p.1.val : ℤ) - (p.2.val : ℤ)
  let t := 17 * n / 12
  let l := 2 * n - t
  let I := Finset.Icc (-(t : ℤ)) (t : ℤ)
  let S := P.filter (fun p => D p ∈ I)
  let F := P.filter (fun p => D p ∉ I)
  let count (k : ℤ) := (P.filter (fun p => D p = k)).card
  obtain ⟨k, -, hmax⟩ := Finset.exists_max_image I count ⟨0, Finset.mem_Icc.mpr (by omega)⟩
  have hmap : ∀ p ∈ S, D p ∈ I :=
    fun _ hp => (Finset.mem_filter.mp hp).2
  have hnear := Finset.card_le_mul_card_image_of_maps_to hmap (count k) (by
    intro j hj
    apply le_trans _ (hmax j hj)
    apply Finset.card_le_card
    intro p hp
    exact Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1, (Finset.mem_filter.mp hp).2⟩)
  have hI : I.card = 2 * t + 1 := by
    dsimp [I]
    rw [Int.card_Icc]
    omega
  rw [hI] at hnear
  have hfar : 2 * F.card ≤ l * l := largePairBound n t A
  have hP : P.card = n * n := by
    change (A ×ˢ (Finset.univ \ A)).card = n * n
    rw [Finset.card_product, Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ,
      Fintype.card_fin, hA, show 2 * n - n = n by omega]
  have htotal : S.card + F.card = n * n := by
    rw [← hP]
    exact Finset.card_filter_add_card_filter_not (s := P) (fun p => D p ∈ I)
  have htU : (t : ℝ) ≤ (17 / 12 : ℝ) * (n : ℝ) := by
    have h : 12 * t ≤ 17 * n := by dsimp [t]; omega
    have hr : (12 : ℝ) * t ≤ 17 * (n : ℝ) := by exact_mod_cast h
    linarith only [hr]
  have hlU : (l : ℝ) ≤ (7 / 12 : ℝ) * (n : ℝ) + 1 := by
    have h : 12 * l ≤ 7 * n + 12 := by dsimp [l, t]; omega
    have hr : (12 : ℝ) * l ≤ 7 * (n : ℝ) + 12 := by exact_mod_cast h
    linarith only [hr]
  have hnR : (100000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 := Nat.cast_nonneg (α := ℝ) n
  have hsmallk : (count k : ℝ) ≤ (5857 / 20000 : ℝ) * (n : ℝ) := (hsmall k).le
  have hN : (S.card : ℝ) ≤ (count k : ℝ) * (2 * (t : ℝ) + 1) := by exact_mod_cast hnear
  have hG : 2 * (F.card : ℝ) ≤ (l : ℝ) * (l : ℝ) := by exact_mod_cast hfar
  have hS : (S.card : ℝ) ≤ ((5857 / 20000 : ℝ) * n) * ((17 / 6 : ℝ) * n + 1) :=
    hN.trans (mul_le_mul hsmallk (by linarith only [htU]) (by positivity) (by positivity))
  have hF : 2 * (F.card : ℝ) ≤ ((7 / 12 : ℝ) * n + 1) * ((7 / 12 : ℝ) * n + 1) :=
    hG.trans (mul_le_mul hlU hlU (by positivity) (by positivity))
  have hR : (S.card : ℝ) + (F.card : ℝ) = (n : ℝ) * (n : ℝ) := by exact_mod_cast htotal
  have hgap := mul_nonneg hn0 (sub_nonneg.mpr hnR)
  nlinarith only [hS, hF, hR, hgap, hnR]

theorem scherk_2928_overlap_ok : ErdosMinOverlapDag.Specs.ScherkTwoNineTwoEightOverlapEliminatorSpec := by
  intro ε hε
  refine ⟨100000, ?_⟩
  intro n hn A hA
  obtain ⟨k, hk⟩ := fixedLower n hn A hA
  refine ⟨k, ?_⟩
  calc
    ((38085 / 100000 : ℝ) - ε) * (n : ℝ) ≤ (5857 / 20000 : ℝ) * (n : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith only [hε]) (Nat.cast_nonneg n)
    _ ≤ (ErdosMinOverlapDag.Specs.diffOverlapAt n A k : ℝ) := hk

end ErdosMinOverlapDag.ScherkTwoNineTwoEightOverlapEliminator

namespace SharpBounds

theorem target_bound : ErdosMinimumOverlapAsymptoticFloor (5857 / 20000 : ℝ) := by
  refine ⟨by norm_num,fun e he => ⟨100000,?_⟩⟩
  intro n hn A hA
  obtain ⟨k,hk⟩ := ErdosMinOverlapDag.ScherkTwoNineTwoEightOverlapEliminator.fixedLower n hn A hA
  exact ⟨k,(mul_le_mul_of_nonneg_right (sub_le_self _ he.le) (Nat.cast_nonneg n)).trans hk⟩

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
