import Pass69Arithmetic
import Pass68Global

namespace TwinBrunSieve.Certificate69
open Set Certificate53 Certificate56 Certificate68
open scoped BigOperators

theorem twinPrimeCount_2000_eq_sum : twinPrimeCount 2000 = blockSum twinIndicator 1 2000 := by
  have he : twinPrimeInterval 0 2000 =
      (Finset.Icc 1 2000).filter (fun p : ℕ => p.Prime ∧ (p+2).Prime) := by
    ext p
    simp only [mem_twinPrimeInterval, zero_add, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨hp, hp2, _, hu⟩
      exact ⟨⟨by have := hp.two_le; omega, by exact_mod_cast hu⟩, hp, hp2⟩
    · rintro ⟨⟨hl,hu⟩,hp,hp2⟩
      exact ⟨hp,hp2,by exact_mod_cast (by omega : 0 < p),by exact_mod_cast hu⟩
  rw [twinPrimeCount, he, Finset.card_filter, blockSum_eq,
    show 1+2000 = 2000+1 by rfl, Nat.Ico_succ_right]
  rfl

/-- Keep the separate Farey cost of each modulus up to the fixed cutoff. -/
theorem twinPrimeCount_cost_2000 {Q : ℝ} (hQ : 2000 ≤ Q) :
    (twinPrimeCount Q : ℝ) ≤ (twinPrimeCount 2000 : ℝ) +
      1/(∑ q ∈ Finset.Icc (1 : ℕ) 2000,
        (fiveRoughSieve q : ℝ)/(Q/6+(8988/10000)*(fareyRadiusStar 2000 q)⁻¹)) := by
  classical
  let s := twinPrimeInterval 2000 (Q-2000)
  have hp : ∀ p ∈ s, p.Prime ∧ (p+2).Prime ∧ 3 < p := by
    intro p hps
    obtain ⟨h1,h2,h3,_⟩ := mem_twinPrimeInterval.mp hps
    refine ⟨h1,h2,?_⟩
    have : (3 : ℝ) < p := by linarith
    exact_mod_cast this
  have h := fixedCutoff_interval_card_of_majorants interval_majorants_08988 (by norm_num)
    (by norm_num : (1 : ℝ) ≤ 2000) (t:=1/6) (L:=Q/6) (by linarith)
    (s.image twinPrimeCenter)
    (by
      intro n hn
      obtain ⟨p,hps,rfl⟩ := Finset.mem_image.mp hn
      have he : 6*(twinPrimeCenter p : ℝ)-1 = p := by
        exact_mod_cast (twinPrimeCenter_equations (hp p hps).1 (hp p hps).2.1 (hp p hps).2.2).1
      have hb := mem_twinPrimeInterval.mp hps
      constructor <;> linarith [hb.2.2.1,hb.2.2.2])
    (by
      intro n hn
      obtain ⟨p,hps,rfl⟩ := Finset.mem_image.mp hn
      exact twinPrimeCenter_sifted (hp p hps).1 (hp p hps).2.1 (hp p hps).2.2
        (mem_twinPrimeInterval.mp hps).2.2.1)
  have he := twinPrimeCount_difference (x:=2000) (y:=Q-2000) (by norm_num) (by linarith)
  rw [show (2000:ℝ)+(Q-2000) = Q by ring] at he
  have hm := twinPrimeCount_mono hQ
  have hs : twinPrimeCount Q = twinPrimeCount 2000 + s.card := by dsimp [s]; omega
  rw [hs,Nat.cast_add]
  apply add_le_add_left
  simpa only [twinPrimeCenters_card s hp, Nat.floor_ofNat, div_eq_mul_inv] using h

end TwinBrunSieve.Certificate69
