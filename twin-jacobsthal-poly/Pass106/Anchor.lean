import Oppermann.LowerSieveApplication
import Migration419.RationalLog

namespace Subcubic.Pass106
open Oppermann

theorem density_cancel {u z : ℝ} (hu : 0 ≤ u) (hz : u ≤ z) :
    sieveDensity z * partialMertensProduct u z = sieveDensity u := by
  classical
  have hdis : Disjoint (primeWindow 0 u) (primeWindow u z) := by
    apply Finset.disjoint_left.mpr
    intro p hl hr
    exact not_le_of_gt (mem_primeWindow.mp hl).2.2 (mem_primeWindow.mp hr).2.1
  have he : primeWindow 0 z = primeWindow 0 u ∪ primeWindow u z := by
    ext p
    simp only [mem_primeWindow,Finset.mem_union]
    constructor
    · intro h
      by_cases hpu : (p:ℝ)<u
      · exact Or.inl ⟨h.1,h.2.1,hpu⟩
      · exact Or.inr ⟨h.1,le_of_not_gt hpu,h.2.2⟩
    · rintro (h|h)
      · exact ⟨h.1,h.2.1,h.2.2.trans_le hz⟩
      · exact ⟨h.1,hu.trans h.2.1,h.2.2⟩
  unfold sieveDensity partialMertensProduct
  rw [he,Finset.prod_union hdis,mul_assoc,← Finset.prod_mul_distrib]
  have hf (p : ℕ) (h : p ∈ primeWindow u z) : 1-1/(p:ℝ) ≠ 0 := by
    have h1 : (1:ℝ)<p := by exact_mod_cast (mem_primeWindow.mp h).1.one_lt
    exact (sub_pos.mpr ((div_lt_one (by linarith)).mpr h1)).ne'
  rw [Finset.prod_eq_one (fun p h => mul_inv_cancel₀ (hf p h)), mul_one]

theorem density_from_anchor {z u : ℝ} (hp : PartialMertensInput 100000 (7/25000))
    (hz : 100000 ≤ z) (hu : 3 ≤ u) (huz : u < z) :
    sieveDensity u * Real.log u / (1+7/25000) < sieveDensity z * Real.log z := by
  have hd := mul_lt_mul_of_pos_left (hp z u hz hu huz) (sieveDensity_pos z)
  rw [density_cancel (by linarith) huz.le] at hd
  have hl := Real.log_pos (show 1 < u by linarith)
  rw [← mul_div_assoc,lt_div_iff₀ hl] at hd
  apply (div_lt_iff₀ (by norm_num : (0:ℝ)<1+7/25000)).mpr
  linarith only [hd]

end Subcubic.Pass106
