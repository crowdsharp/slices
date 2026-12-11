import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Union

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_strict_order_sumset_2n_minus_1/ -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Strictly Ordered Cauchy–Davenport / Freiman 1D Sumset & Product-Set Lower Bound (|A + A| ≥ 2|A| − 1) (`lemma-strict-order-sumset-2n-minus-1`): Sorting A as a₁ < a₂ < … < a_n exhibits 2n − 1 strictly increasing sums a₁+a₁ < a₁+a₂ < … < a₁+a_n < a₂+a_n < … < a_n+a_n (and identically for positive products!). -/
def lemma_strict_order_sumset_2n_minus_1_spec : Prop :=
  ∀ (A : Finset ℝ),
    A.Nonempty → (∀ x ∈ A, 0 < x) →
    (2 * A.card - 1 ≤ (A.biUnion (fun x => A.image (fun y => x + y))).card) ∧
    (2 * A.card - 1 ≤ (A.biUnion (fun x => A.image (fun y => x * y))).card)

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

theorem target_lemma : lemma_strict_order_sumset_2n_minus_1_spec := by
  exact positiveSumProduct

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
