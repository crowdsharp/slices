import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Linarith.Frontend

set_option maxHeartbeats 400000

/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: CrowdSharp.Pareto.pareto_pred (c1 c2 : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ... inside `namespace CrowdSharp.Pareto` (standard axioms only)
   Submit Proof:     POST /api/pareto/submit (JSON `slug`: `par-b69-sumset-vs-diffset`) -/



namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Additive Growth Frontier on ℤ: Sumset Slope c₁ vs. Diffset Slope c₂ -/
noncomputable def pareto_pred (c1 c2 : ℝ) : Prop :=
  ∀ A : Finset ℤ, A.Nonempty →
    c1 * (A.card : ℝ) - 1 ≤ (((A.product A).image (fun p => p.1 + p.2)).card : ℝ) ∧
    c2 * (A.card : ℝ) - 1 ≤ (((A.product A).image (fun p => p.1 - p.2)).card : ℝ)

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

theorem target_point : pareto_pred (2) (2) := by
  intro A hA
  let B := A.image (fun x : ℤ => -x)
  have hB : B.Nonempty := hA.image _
  have hcard : B.card = A.card := Finset.card_image_of_injective _ neg_injective
  have hadd := ordered_sumset_lower A A hA hA
  have hsub := ordered_sumset_lower A B hA hB
  have he : (A.product B).image (fun p => p.1 + p.2) =
      (A.product A).image (fun p => p.1 - p.2) := by
    ext z
    constructor
    · intro hz
      obtain ⟨⟨x,y⟩,hmem,hz⟩ := Finset.mem_image.mp hz
      obtain ⟨hx,hy⟩ := Finset.mem_product.mp hmem
      obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hy
      exact Finset.mem_image.mpr ⟨(x,w),Finset.mk_mem_product hx hw,
        by simpa only [sub_eq_add_neg] using hz⟩
    · intro hz
      obtain ⟨⟨x,y⟩,hmem,hz⟩ := Finset.mem_image.mp hz
      obtain ⟨hx, hy⟩ := Finset.mem_product.mp hmem
      exact Finset.mem_image.mpr ⟨(x,-y),Finset.mk_mem_product hx
        (Finset.mem_image.mpr ⟨y,hy,rfl⟩), by simpa only [sub_eq_add_neg] using hz⟩
  rw [hcard,he] at hsub
  have ha₀ := Finset.card_pos.mpr hA
  have hadd' : 2 * A.card ≤ ((A.product A).image (fun p => p.1+p.2)).card + 1 := by omega
  have hsub' : 2 * A.card ≤ ((A.product A).image (fun p => p.1-p.2)).card + 1 := by omega
  refine ⟨sub_le_iff_le_add.mpr ?_, sub_le_iff_le_add.mpr ?_⟩
  · exact_mod_cast hadd'
  · exact_mod_cast hsub'

end CrowdSharp.Pareto

set_option pp.fullNames true in
#print axioms CrowdSharp.Pareto.target_point
