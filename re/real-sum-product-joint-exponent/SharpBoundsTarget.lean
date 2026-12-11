import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Union
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.RealSumProductJointExponentBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : RealSumProductJointExponentBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/re/real-sum-product-joint-exponent/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Interdisciplinary Open-Problem Frontier Constant — Real Sum-Product Joint Cardinality Exponent (|A + A| · |A · A| ≥ (1/4) · |A|^C for All A ⊂ ℝ_{>0}) (`real-sum-product-joint-exponent`):
    Universal log-free exponent C in |A + A| * |A * A| >= (1/4) * |A|^C for finite positive real sets. -/
def RealSumProductJointExponentBound (C : ℝ) : Prop :=
  2 ≤ C ∧
  ∀ (A : Finset ℝ),
    A.Nonempty → (∀ x ∈ A, 0 < x) →
    ((1 / 4 : ℝ) * ((A.card : ℝ) ^ C)) ≤
      (((A.biUnion (fun x => A.image (fun y => x + y))).card : ℝ) *
       ((A.biUnion (fun x => A.image (fun y => x * y))).card : ℝ))

private theorem twoChains (A : Finset ℝ) (hA : A.Nonempty) (op : ℝ → ℝ → ℝ)
    (hL : ∀ x ∈ A, StrictMonoOn (op x) (↑A : Set ℝ))
    (hR : ∀ y ∈ A, StrictMonoOn (fun x => op x y) (↑A : Set ℝ)) :
    2 * A.card - 1 ≤ (A.biUnion (fun x => A.image (fun y => op x y))).card := by
  classical
  let lo := A.min' hA
  let hi := A.max' hA
  have hlo : lo ∈ A := Finset.min'_mem _ _
  have hhi : hi ∈ A := Finset.max'_mem _ _
  let X := A.image (op lo)
  let Y := (A.erase lo).image (fun x => op x hi)
  have hX : X.card = A.card := Finset.card_image_of_injOn (hL lo hlo).injOn
  have hY : Y.card = A.card - 1 := by
    have hinj : Set.InjOn (fun x => op x hi) (↑(A.erase lo) : Set ℝ) := by
      intro x hx y hy he
      exact (hR hi hhi).injOn (Finset.mem_of_mem_erase hx) (Finset.mem_of_mem_erase hy) he
    change ((A.erase lo).image (fun x => op x hi)).card = A.card - 1
    rw [Finset.card_image_of_injOn hinj, Finset.card_erase_of_mem hlo]
  have hd : Disjoint X Y := by
    rw [Finset.disjoint_left]
    intro z hzX hzY
    obtain ⟨x, hx, hxz⟩ := Finset.mem_image.mp hzX
    obtain ⟨y, hy, hyz⟩ := Finset.mem_image.mp hzY
    have hyA := Finset.mem_of_mem_erase hy
    have hx_le : x ≤ hi := Finset.le_max' _ x hx
    have hy_lt : lo < y := lt_of_le_of_ne (Finset.min'_le _ y hyA)
      (Ne.symm (Finset.mem_erase.mp hy).1)
    have hxy := lt_of_le_of_lt ((hL lo hlo).monotoneOn hx hhi hx_le) ((hR hi hhi) hlo hyA hy_lt)
    exact (not_lt_of_ge (le_of_eq (hyz.trans hxz.symm))) hxy
  have hsub : X ∪ Y ⊆ A.biUnion (fun x => A.image (fun y => op x y)) := by
    intro z hz
    rcases Finset.mem_union.mp hz with hx | hy
    · exact Finset.mem_biUnion.mpr ⟨lo, hlo, hx⟩
    · obtain ⟨y, hyA, hyz⟩ := Finset.mem_image.mp hy
      exact Finset.mem_biUnion.mpr ⟨y, Finset.mem_of_mem_erase hyA, Finset.mem_image.mpr ⟨hi, hhi, hyz⟩⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hd, hX, hY] at hcard
  have hpos : 0 < A.card := Finset.card_pos.mpr hA
  omega

private theorem positiveSumProduct (A : Finset ℝ) (hA : A.Nonempty) (hpos : ∀ x ∈ A, 0 < x) :
    (2 * A.card - 1 ≤ (A.biUnion (fun x => A.image (fun y => x + y))).card) ∧
    (2 * A.card - 1 ≤ (A.biUnion (fun x => A.image (fun y => x * y))).card) := by
  constructor
  · apply twoChains A hA (· + ·)
    · intro x _ u _ v _ huv
      exact add_lt_add_right huv x
    · intro y _ u _ v _ huv
      exact add_lt_add_left huv y
  · apply twoChains A hA (· * ·)
    · intro x hx u _ v _ huv
      exact mul_lt_mul_of_pos_left huv (hpos x hx)
    · intro y hy u _ v _ huv
      exact mul_lt_mul_of_pos_right huv (hpos y hy)

theorem target_bound : RealSumProductJointExponentBound (2) := by
  refine ⟨le_rfl, ?_⟩
  intro A hA hpos
  let S := A.biUnion (fun x => A.image (fun y => x + y))
  let P := A.biUnion (fun x => A.image (fun y => x * y))
  have hcard : A.card ≤ 2 * A.card - 1 := by have := Finset.card_pos.mpr hA; omega
  obtain ⟨hs, hp⟩ := positiveSumProduct A hA hpos
  have hS : (A.card : ℝ) ≤ S.card := by exact_mod_cast hcard.trans hs
  have hP : (A.card : ℝ) ≤ P.card := by exact_mod_cast hcard.trans hp
  change (1 / 4 : ℝ) * (A.card : ℝ) ^ (2 : ℝ) ≤ (S.card : ℝ) * (P.card : ℝ)
  rw [Real.rpow_two]
  have hm := mul_le_mul hS hP (by positivity : (0 : ℝ) ≤ A.card) (by positivity : (0 : ℝ) ≤ S.card)
  nlinarith only [hm, sq_nonneg (A.card : ℝ)]

end SharpBounds

#print axioms SharpBounds.target_bound
