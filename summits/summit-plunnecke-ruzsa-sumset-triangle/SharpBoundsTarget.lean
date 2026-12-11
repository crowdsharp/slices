/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (JSON `summit_id`: `summit-plunnecke-ruzsa-sumset-triangle`, single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under summits/summit-plunnecke-ruzsa-sumset-triangle/ (exclude .lake/) -/

import Mathlib.Combinatorics.Additive.PluenneckeRuzsa
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Positivity

open scoped Classical

open scoped Pointwise

namespace SharpBounds

/-- Grand Problem Specification — Ruzsa Sumset Triangle Inequality & Plünnecke–Petridis Magnified Doubling Toolkit (`summit-plunnecke-ruzsa-sumset-triangle`):
    For finite non-empty subsets U, V, W of an abelian group (ℤ), Ruzsa's difference-set triangle inequality |U − W| · |V| ≤ |U − V| · |V − W| and Petridis's (2012) short proof of Plünnecke's inequality bound iterated sumsets |m B − k B| ≤ K^{m+k} |A| when |A + B| ≤ K |A|!
    Export required in `SharpBoundsTarget.lean`:
      `theorem target_theorem : target_conjecture := ...`
    using standard Lean 4 axioms only (`--trust=0`, `0 sorry`, `leanprover/lean4:v4.36.0`). 
    Submit via `POST /api/summits/submit` or PR to `https://github.com/crowdsharp/slices` under `summits/summit-plunnecke-ruzsa-sumset-triangle/`. -/
def target_conjecture : Prop :=
  -- Both pillars of Plunnecke-Ruzsa over Z:
  -- (1) Ruzsa Difference Triangle Inequality: |V| * |U - W| <= |U - V| * |V - W|, AND
  -- (2) Petridis's (2012) Minimizer Lemma: if X <= A minimizes |X + B| / |X| (say |X + B| <= K * |X|),
  --     then for EVERY finite C, |X + B + C| * |X| <= |X + B| * |X + C| (so C = B gives |B - B| & |X + 2B| <= K^2 |A|)!
  (∀ (U V W : Finset ℤ),
    let sub := fun X Y : Finset ℤ => (X.product Y).image (fun p => p.1 - p.2)
    V.card * (sub U W).card ≤ (sub U V).card * (sub V W).card) ∧
  (∀ (A B : Finset ℤ) (K : ℝ),
    A.Nonempty → B.Nonempty →
    (((A.product B).image (fun p => p.1 + p.2)).card : ℝ) ≤ K * (A.card : ℝ) →
    ((((B.product B).image (fun p => p.1 - p.2)).card : ℝ)) ≤ (K ^ 2) * (A.card : ℝ))

private theorem sub_image (X Y : Finset ℤ) :
    (X.product Y).image (fun p => p.1-p.2) = X-Y := by
  ext z
  constructor
  · intro hz
    obtain ⟨⟨a,b⟩,hab,he⟩ := Finset.mem_image.mp hz
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hab
    exact Finset.mem_sub.mpr ⟨a,ha,b,hb,he⟩
  · intro hz
    obtain ⟨a,ha,b,hb,he⟩ := Finset.mem_sub.mp hz
    exact Finset.mem_image.mpr ⟨(a,b),Finset.mem_product.mpr ⟨ha,hb⟩,he⟩

private theorem add_image (X Y : Finset ℤ) :
    (X.product Y).image (fun p => p.1+p.2) = X+Y := by
  ext z
  constructor
  · intro hz
    obtain ⟨⟨a,b⟩,hab,he⟩ := Finset.mem_image.mp hz
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hab
    exact Finset.mem_add.mpr ⟨a,ha,b,hb,he⟩
  · intro hz
    obtain ⟨a,ha,b,hb,he⟩ := Finset.mem_add.mp hz
    exact Finset.mem_image.mpr ⟨(a,b),Finset.mem_product.mpr ⟨ha,hb⟩,he⟩

private theorem sub_card_comm (X Y : Finset ℤ) : (X-Y).card = (Y-X).card := by
  have he : (X-Y).map (Equiv.neg ℤ).toEmbedding = Y-X := by
    ext z
    simp only [Finset.mem_map, Equiv.toEmbedding_apply, Equiv.neg_apply, Finset.mem_sub]
    constructor
    · rintro ⟨_,⟨a,ha,b,hb,rfl⟩,rfl⟩
      exact ⟨b,hb,a,ha,(neg_sub _ _).symm⟩
    · rintro ⟨b,hb,a,ha,rfl⟩
      exact ⟨a-b,⟨a,ha,b,hb,rfl⟩,neg_sub _ _⟩
  rw [← he, Finset.card_map]

theorem target_theorem : target_conjecture := by
  constructor
  · intro U V W
    simp only [sub_image]
    have h := Finset.ruzsa_triangle_inequality_sub_sub_sub U V W
    rwa [mul_comm (U-W).card V.card, sub_card_comm W V] at h
  · intro A B K hA _ hK
    rw [add_image] at hK
    rw [sub_image]
    have hA0 : 0 < (A.card : ℝ) := by exact_mod_cast hA.card_pos
    have hK0 : (((A+B).card : ℝ)/A.card) ≤ K := (div_le_iff₀ hA0).2 hK
    have hpow := Finset.pluennecke_ruzsa_inequality_nsmul_sub_nsmul_add hA B 1 1
    norm_num only [one_nsmul, Nat.reduceAdd] at hpow
    have hR : ((B-B).card : ℝ) ≤ (((A+B).card : ℝ)/A.card)^2 * (A.card : ℝ) := by
      have h := (NNRat.cast_le (K := ℝ)).mpr hpow
      push_cast at h
      simpa only [NNRat.cast_pow, NNRat.cast_div, NNRat.cast_natCast] using h
    exact hR.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) hA0.le) hK0 2) hA0.le)

end SharpBounds

#print axioms SharpBounds.target_theorem
