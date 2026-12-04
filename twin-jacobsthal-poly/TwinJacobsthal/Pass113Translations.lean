import TwinJacobsthal.Pass113Count
import TwinJacobsthal.Pass112Jacobsthal

set_option maxHeartbeats 2000000
namespace TwinJacobsthal.Pass113
open Goldbach.ArithmeticSupports Pass110
noncomputable section

noncomputable def translationResidues (a b : ℤ) (p : ℕ) : Finset ℕ :=
  {Pass112.forbiddenResidue p a,Pass112.forbiddenResidue p b}

theorem translationResidues_valid (z : ℝ) (a b : ℤ) :
    (∀ p ∈ roughPrimes ⌈z⌉₊, ∀ r ∈ translationResidues a b p, r < p) ∧
    (∀ p ∈ roughPrimes ⌈z⌉₊, (translationResidues a b p).card ≤ 2) := by
  constructor
  · intro p hp r hr
    have hpos : 0 < p := by have := (mem_roughPrimes.mp hp).2.1; omega
    simp only [translationResidues,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl
    · exact Pass112.forbiddenResidue_lt hpos a
    · exact Pass112.forbiddenResidue_lt hpos b
  · intro p _
    simpa only [translationResidues,Finset.card_singleton] using
      Finset.card_insert_le (Pass112.forbiddenResidue p a) {Pass112.forbiddenResidue p b}

def coprimePairCount (ps : List ℕ) (a b : ℤ) (L : ℕ) : ℕ := by
  classical
  exact ((Finset.range L).filter fun t : ℕ => PairGood ps.prod (a+(t:ℤ)) (b+(t:ℤ))).card

theorem survivor_is_coprime_pair {z : ℝ} {ps : List ℕ} (hps : PrimeSupport ps)
    (hs : ∀ p ∈ ps, p ∈ roughPrimes ⌈z⌉₊) (a b : ℤ) {t : ℕ}
    (ht : ∀ p ∈ roughPrimes ⌈z⌉₊, t%p ∉ translationResidues a b p) :
    PairGood ps.prod (a+(t:ℤ)) (b+(t:ℤ)) := by
  constructor
  · apply (gcd_primeProduct_eq_one_iff hps _).mpr
    intro p hp hdv
    apply ht p (hs p hp)
    simp only [translationResidues,Finset.mem_insert,Finset.mem_singleton]
    exact Or.inl (Pass112.divisor_forces_residue hdv)
  · apply (gcd_primeProduct_eq_one_iff hps _).mpr
    intro p hp hdv
    apply ht p (hs p hp)
    simp only [translationResidues,Finset.mem_insert,Finset.mem_singleton]
    exact Or.inr (Pass112.divisor_forces_residue hdv)

theorem survivorCount_le_coprimePairCount {z : ℝ} {ps : List ℕ}
    (hps : PrimeSupport ps) (hs : ∀ p ∈ ps, p ∈ roughPrimes ⌈z⌉₊)
    (a b : ℤ) (L : ℕ) :
    survivorCount z (translationResidues a b) L ≤ coprimePairCount ps a b L := by
  classical
  apply Finset.card_le_card
  intro t ht
  have h := Finset.mem_filter.mp ht
  exact Finset.mem_filter.mpr ⟨h.1,survivor_is_coprime_pair hps hs a b h.2⟩

/-- The actual count of simultaneously coprime translated pairs, for every
pair of integer translations and every supported prime product. -/
theorem coprimePairCount_lower_high {z s : ℝ} (hz : Real.exp 6000 ≤ z)
    (hs : 47/2 ≤ s) {ps : List ℕ} (hps : PrimeSupport ps)
    (hQ : ∀ p ∈ ps, p ∈ roughPrimes ⌈z⌉₊) (a b : ℤ)
    (L : ℕ) (hL : z^s ≤ (L:ℝ)) :
    (L:ℝ)*sieveV z*(12499/12500) ≤ (coprimePairCount ps a b L:ℝ) := by
  have hvalid := translationResidues_valid z a b
  have hc := survivor_lower_high hz hs (translationResidues a b) hvalid.1 hvalid.2 L hL
  have hm : (survivorCount z (translationResidues a b) L:ℝ) ≤
      (coprimePairCount ps a b L:ℝ) := by
    exact_mod_cast survivorCount_le_coprimePairCount hps hQ a b L
  exact hc.trans hm

/-- A density-free lower count with an explicit coefficient and logarithm. -/
theorem coprimePairCount_lower_log {z s : ℝ} (hz : Real.exp 6000 ≤ z)
    (hs : 47/2 ≤ s) {ps : List ℕ} (hps : PrimeSupport ps)
    (hQ : ∀ p ∈ ps, p ∈ roughPrimes ⌈z⌉₊) (a b : ℤ)
    (L : ℕ) (hL : z^s ≤ (L:ℝ)) :
    (12499/6250:ℝ)*(L:ℝ)/(Real.log z)^2 ≤ (coprimePairCount ps a b L:ℝ) := by
  have hz19 : 19 ≤ z := by linarith [Real.add_one_le_exp (6000:ℝ)]
  have hl := Real.log_pos (show 1 < z by linarith)
  have hv := (Pass100.lower_both_global hz19).1
  have hm := mul_le_mul_of_nonneg_left hv
    (show 0 ≤ (L:ℝ)*(12499/12500) by positivity)
  apply le_trans _ (coprimePairCount_lower_high hz hs hps hQ a b L hL)
  apply (div_le_iff₀ (sq_pos_of_pos hl)).mpr
  nlinarith only [hm]

theorem exists_coprime_pair_high {z s : ℝ} (hz : Real.exp 6000 ≤ z)
    (hs : 47/2 ≤ s) {ps : List ℕ} (hps : PrimeSupport ps)
    (hQ : ∀ p ∈ ps, p ∈ roughPrimes ⌈z⌉₊) (a b : ℤ)
    (L : ℕ) (hL : z^s ≤ (L:ℝ)) :
    ∃ t < L, PairGood ps.prod (a+(t:ℤ)) (b+(t:ℤ)) := by
  have hv := translationResidues_valid z a b
  obtain ⟨t,ht,havoid⟩ := exists_survivor_high hz hs (translationResidues a b) hv.1 hv.2 L hL
  exact ⟨t,ht,survivor_is_coprime_pair hps hQ a b havoid⟩

end
end TwinJacobsthal.Pass113
