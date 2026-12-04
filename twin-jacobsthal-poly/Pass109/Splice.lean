import Pass109.ReciprocalTail

namespace Subcubic.Pass109
open Oppermann

private theorem bounded_prefix_real {R δ u : ℝ} (hu : 3 ≤ u) (hur : u < R) (hd : 0 ≤ δ)
    (hb : ∀ p : ℕ, p.Prime → 3 ≤ p → (p:ℝ) < R →
      sieveDensity p*Real.log p ≤ (1+δ)*(sieveDensity R*Real.log R)) :
    sieveDensity u*Real.log u ≤ (1+δ)*(sieveDensity R*Real.log R) := by
  classical
  let S := primeWindow u R
  by_cases hn : S.Nonempty
  · let p := S.min' hn
    have hm : p ∈ S := Finset.min'_mem _ _
    obtain ⟨hp,hup,hpR⟩ := mem_primeWindow.mp hm
    have hset : primeWindow 0 u = primeWindow 0 p := by
      ext a
      simp only [mem_primeWindow]
      constructor
      · rintro ⟨ha,hl,hr⟩; exact ⟨ha,hl,hr.trans_le hup⟩
      · rintro ⟨ha,hl,hr⟩
        refine ⟨ha,hl,?_⟩
        by_contra! h
        have := Finset.min'_le S a (mem_primeWindow.mpr ⟨ha,h,hr.trans hpR⟩)
        exact (not_le_of_gt (show a < p by exact_mod_cast hr)) this
    have he : sieveDensity u = sieveDensity p := by unfold sieveDensity; rw [hset]
    rw [he]
    exact (mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) hup) (sieveDensity_pos _).le).trans
      (hb p hp (by exact_mod_cast hu.trans hup) hpR)
  · have hset : primeWindow 0 u = primeWindow 0 R := by
      ext a
      simp only [mem_primeWindow]
      constructor
      · rintro ⟨ha,hl,hr⟩; exact ⟨ha,hl,hr.trans hur⟩
      · rintro ⟨ha,hl,hr⟩
        refine ⟨ha,hl,?_⟩
        by_contra! h
        exact hn ⟨a,mem_primeWindow.mpr ⟨ha,h,hr⟩⟩
    have he : sieveDensity u = sieveDensity R := by unfold sieveDensity; rw [hset]
    rw [he]
    have hr := mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) hur.le) (sieveDensity_pos R).le
    exact hr.trans (le_mul_of_one_le_left (mul_nonneg (sieveDensity_pos R).le (Real.log_nonneg (by linarith))) (by linarith))

theorem partial_of_reciprocal_finite {Z ε R L δ η : ℝ} (hp : ReciprocalPrimeInput)
    (hR : 1000 < R) (hL : 0 < L) (hl : L ≤ Real.log R) (he : 0 < η) (hd : 0 ≤ δ)
    (hc : 5/L^3+2/(R-2) ≤ η/(1+η)) (hbudget : (1+δ)*(1+η) ≤ 1+ε)
    (hf : FiniteProducts Z ε R ((1+δ)*(sieveDensity R*Real.log R))) :
    PartialMertensInput Z ε := by
  have hη : η ≤ ε := by nlinarith only [hbudget,hd,mul_nonneg hd he.le]
  have hδ : δ < ε := by nlinarith only [hbudget,he,mul_nonneg hd he.le]
  have tail : PartialMertensInput R ε := by
    intro z u hz hu huz
    have hlu := Real.log_pos (show 1<u by linarith)
    have hlz := Real.log_pos (show 1<z by linarith)
    by_cases hur : R ≤ u
    · apply (reciprocal_tail hp hR hur huz hL hl he.le hc).trans_le
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hlz.le) hlu.le
    have hb := bounded_prefix_real hu (lt_of_not_ge hur) hd hf.prefixBound
    have ht : sieveDensity u*Real.log u < (1+ε)*(sieveDensity z*Real.log z) := by
      rcases eq_or_lt_of_le hz with rfl|hrz
      · exact hb.trans_lt (mul_lt_mul_of_pos_right (by linarith) (mul_pos (sieveDensity_pos _) hlz))
      have hlR := Real.log_pos (show 1 < R by linarith)
      have hh := (lt_div_iff₀ hlR).mp (reciprocal_tail hp hR le_rfl hrz hL hl he.le hc)
      have hh' := mul_lt_mul_of_pos_left hh (sieveDensity_pos z)
      rw [← mul_assoc,Pass106.density_cancel (by linarith) hrz.le] at hh'
      have hnormalized : sieveDensity R*Real.log R < (1+η)*(sieveDensity z*Real.log z) := by linarith only [hh']
      apply hb.trans_lt
      apply (mul_lt_mul_of_pos_left hnormalized (by linarith : 0 < 1+δ)).trans_le
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hbudget (mul_pos (sieveDensity_pos _) hlz).le
    apply (lt_div_iff₀ hlu).mpr
    apply (mul_lt_mul_left (sieveDensity_pos z)).mp
    rw [← mul_assoc,Pass106.density_cancel (by linarith) huz.le]
    linarith only [ht]
  apply Pass107.partial_of_prime_endpoints (he.le.trans hη)
  refine ⟨hf.start,?_⟩
  intro p q hp' hq hp3 hpq hz
  by_cases hqR : (q:ℝ) < R
  · exact hf.jumps p q hp' hq hp3 hpq hz hqR
  · exact (Pass107.prime_endpoints_of_partial tail).2 p q hp' hq hp3 hpq (le_of_not_gt hqR)

end Subcubic.Pass109
