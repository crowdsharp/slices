import Pass70Denominator

namespace TwinBrunSieve.Certificate70
open Certificate53 Certificate68 Certificate69
open scoped BigOperators

theorem strict_reciprocal_cost {Q L y : ℝ} (hQ : 1 ≤ Q) (hL : 0 ≤ L) (hLy : L < y/6) :
    1/fiveRoughCostSum Q (fun q => L+(8988/10000)/fareyRadiusStar Q q) < intervalSieveBound Q y := by
  have hy : 0 ≤ y/6 := hL.trans hLy.le
  apply one_div_lt_one_div_of_lt (fiveRoughCostSum_positive hQ _ (fun q h => cost_positive hQ hy h))
  rw [fiveRoughCostSum_eq_filtered, fiveRoughCostSum_eq_filtered]
  apply Finset.sum_lt_sum_of_nonempty ⟨1,one_mem_fiveRoughModuli hQ⟩
  intro q hq
  exact div_lt_div_of_pos_left (fiveRoughSieve_positive_on_moduli hq)
    (cost_positive hQ hL hq) (add_lt_add_right hLy _)

theorem large_interval_card_strict {x y Q : ℝ} (hy : 0 ≤ y) (hQ : 3 ≤ Q) :
    ((largeTwinPrimeInterval x y Q).card : ℝ) < intervalSieveBound Q y := by
  classical
  let s := largeTwinPrimeInterval x y Q
  have hQ1 : 1 ≤ Q := by linarith
  by_cases hs : s.Nonempty
  · have hp : ∀ p ∈ s, p.Prime ∧ (p+2).Prime ∧ 3 < p := by
      intro p hps
      obtain ⟨hmem,habove⟩ := mem_largeTwinPrimeInterval.mp hps
      obtain ⟨hp,hp2,_,_⟩ := mem_twinPrimeInterval.mp hmem
      exact ⟨hp,hp2,by exact_mod_cast hQ.trans_lt habove⟩
    have hL := twinCenterSpan_nonneg hQ hs
    have h := fixedCutoff_interval_card_of_majorants interval_majorants_08988 (by norm_num) hQ1
      hL (s.image twinPrimeCenter)
      (by
        intro n hn
        obtain ⟨p,hps,rfl⟩ := Finset.mem_image.mp hn
        exact twinPrimeCenter_mem_compressed (mem_largeTwinPrimeInterval.mp hps).1 (hp p hps).2.2)
      (by
        intro n hn
        obtain ⟨p,hps,rfl⟩ := Finset.mem_image.mp hn
        exact twinPrimeCenter_sifted (hp p hps).1 (hp p hps).2.1 (hp p hps).2.2
          (mem_largeTwinPrimeInterval.mp hps).2)
    rw [twinPrimeCenters_card s hp] at h
    exact h.trans_lt (strict_reciprocal_cost hQ1 hL (twinCenterSpan_lt x y))
  · change (s.card : ℝ) < _
    rw [Finset.not_nonempty_iff_eq_empty.mp hs, Finset.card_empty, Nat.cast_zero]
    exact intervalSieveBound_pos hQ1 hy

theorem all_starts_exact_correction {x y Q : ℝ} (hy : 0 ≤ y) (hQ : 3 ≤ Q) :
    ((twinPrimeInterval x y).card : ℝ) < intervalSieveBound Q y +
      (if x < 3 ∧ 3 ≤ x+y then (1:ℝ) else 0) + ((smallTwinPrimeInterval x y Q).card : ℝ) := by
  have h := large_interval_card_strict (x:=x) hy hQ
  rw [twinPrimeInterval_card_partition hQ]
  push_cast
  split_ifs <;> norm_num at * <;> linarith

end TwinBrunSieve.Certificate70
