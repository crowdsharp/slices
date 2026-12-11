import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Int.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_1d_ordered_sumset_lower_bound/ -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- 1D Ordered Integer Sumset Lower Bound (|A + B| ≥ |A| + |B| − 1 for Non-Empty Finite A, B ⊂ ℤ) (`lemma-1d-ordered-sumset-lower-bound`): Ordering A = {a₁ < ⋯ < a_r} and B = {b₁ < ⋯ < b_s} produces the strictly increasing staircase a₁+b₁ < a₁+b₂ < ⋯ < a₁+b_s < a₂+b_s < ⋯ < a_r+b_s of r + s − 1 distinct sums in A + B. -/
def lemma_1d_ordered_sumset_lower_bound_spec : Prop :=
  ∀ (A B : Finset ℤ),
    A.Nonempty → B.Nonempty →
    A.card + B.card - 1 ≤ ((A.product B).image (fun p => p.1 + p.2)).card

private theorem ordered_sumset_lower (A B : Finset ℤ) (hA : A.Nonempty) (hB : B.Nonempty) :
    A.card + B.card - 1 ≤ ((A.product B).image (fun p => p.1 + p.2)).card := by
  let a := A.min' hA
  let b := B.max' hB
  let F := B.image (fun x => a + x)
  let G := (A.erase a).image (fun x => x + b)
  have ha : a ∈ A := Finset.min'_mem _ _
  have hb : b ∈ B := Finset.max'_mem _ _
  have hF : F.card = B.card := Finset.card_image_of_injective _ (fun _ _ h => add_left_cancel h)
  have hG : G.card = A.card - 1 := (Finset.card_image_of_injective _ (fun _ _ h => add_right_cancel h)).trans
    (Finset.card_erase_of_mem ha)
  have hdisj : Disjoint F G := by
    refine Finset.disjoint_left.mpr ?_
    intro z hzF hzG
    obtain ⟨x, hx, hxe⟩ := Finset.mem_image.mp hzF
    obtain ⟨y, hy, hye⟩ := Finset.mem_image.mp hzG
    have hyne : y ≠ a := (Finset.mem_erase.mp hy).1
    have hay : a < y := lt_of_le_of_ne (A.min'_le y (Finset.mem_erase.mp hy).2) hyne.symm
    have hxb : x ≤ b := B.le_max' x hx
    omega
  have hsub : F ∪ G ⊆ (A.product B).image (fun p => p.1 + p.2) := by
    intro z hz
    rcases Finset.mem_union.mp hz with h | h
    · obtain ⟨x, hx, he⟩ := Finset.mem_image.mp h
      exact Finset.mem_image.mpr ⟨(a, x), Finset.mk_mem_product ha hx, he⟩
    · obtain ⟨x, hx, he⟩ := Finset.mem_image.mp h
      exact Finset.mem_image.mpr ⟨(x, b), Finset.mk_mem_product (Finset.mem_erase.mp hx).2 hb, he⟩
  have hc := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, hF, hG] at hc
  have hA₀ := Finset.card_pos.mpr hA
  omega

theorem target_lemma : lemma_1d_ordered_sumset_lower_bound_spec := by
  exact ordered_sumset_lower

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
