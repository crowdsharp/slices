import TwinJacobsthal.Pass164ManuscriptRows
import TwinJacobsthal.Pass113Translations

namespace TwinJacobsthal.Pass164
open Pass127 Pass128 Goldbach.ArithmeticSupports
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000

private theorem paired_bound_of_positive_count {ps : List ℕ} (hps : PrimeSupport ps)
    (hbase : ∀ p ∈ ps, 5 ≤ p) {L : ℕ} (hL : 0 < L)
    (hcount : ∀ B : ℕ → Finset ℕ, (∀ p ∈ ps.toFinset, ∀ r ∈ B p, r < p) →
      (∀ p ∈ ps.toFinset, (B p).card ≤ 2) →
        0 < ((Finset.range L).filter fun x => ∀ p ∈ ps.toFinset, x%p ∉ B p).card) :
    PairedBound ps.prod L := by
  refine ⟨hL, ?_⟩
  intro a b _
  let A := Pass113.translationResidues (a+1) (b+1)
  have hvalid (p : ℕ) (hp : p ∈ ps.toFinset) : p.Prime ∧ 5 ≤ p :=
    ⟨hps.2 p (List.mem_toFinset.mp hp),hbase p (List.mem_toFinset.mp hp)⟩
  have hres (p : ℕ) (hp : p ∈ ps.toFinset) (r : ℕ) (hr : r ∈ A p) : r < p := by
    have hp0 := (hvalid p hp).1.pos
    simp only [A,Pass113.translationResidues,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl
    · exact Pass112.forbiddenResidue_lt hp0 _
    · exact Pass112.forbiddenResidue_lt hp0 _
  have hcap (p : ℕ) (hp : p ∈ ps.toFinset) : (A p).card ≤ 2 := by
    simpa only [A,Pass113.translationResidues,Finset.card_singleton] using
      Finset.card_insert_le (Pass112.forbiddenResidue p (a+1)) {Pass112.forbiddenResidue p (b+1)}
  have h := hcount A hres hcap
  obtain ⟨t,ht⟩ := Finset.card_pos.mp h
  obtain ⟨htL,htavoid⟩ := Finset.mem_filter.mp ht
  have htL' := Finset.mem_range.mp htL
  have hg : PairGood ps.prod ((a+1)+(t:ℤ)) ((b+1)+(t:ℤ)) := by
    constructor
    · apply (gcd_primeProduct_eq_one_iff hps _).mpr
      intro p hp hdv
      apply htavoid p (List.mem_toFinset.mpr hp)
      simp only [A,Pass113.translationResidues,Finset.mem_insert,Finset.mem_singleton]
      exact Or.inl (Pass112.divisor_forces_residue hdv)
    · apply (gcd_primeProduct_eq_one_iff hps _).mpr
      intro p hp hdv
      apply htavoid p (List.mem_toFinset.mpr hp)
      simp only [A,Pass113.translationResidues,Finset.mem_insert,Finset.mem_singleton]
      exact Or.inr (Pass112.divisor_forces_residue hdv)
  refine ⟨t+1,by omega,by omega,?_⟩
  convert hg using 1 <;> push_cast <;> ring

private theorem paired_and_twin_of_bound {ps : List ℕ} (hps : PrimeSupport ps)
    (hbase : ∀ p ∈ ps, 5 ≤ p) {L : ℕ} (hb : PairedBound ps.prod L) :
    pairedJacobsthal (6*ps.prod) ≤ 6*L ∧ twinJacobsthal (6*ps.prod) ≤ 6*L := by
  have h2 : 2 ∉ ps := fun h => by have := hbase 2 h; omega
  have h3 : 3 ∉ ps := fun h => by have := hbase 3 h; omega
  have hb3 := pairedBound_insert_prime hps h2 Nat.prime_three h3 hb
  have h2' : 2 ∉ 3::ps := by simp [h2]
  have hb6 := pairedBound_insert_prime (hps.cons_prime Nat.prime_three h3) h2'
    Nat.prime_two h2' hb3
  have hw : PairedBound (6*ps.prod) (6*L) := by
    simpa only [List.prod_cons, ←Nat.mul_assoc, show 2*3 = 6 by decide] using hb6
  constructor
  · rw [pairedJacobsthal_six hps h2 h3]
    exact Nat.mul_le_mul_left 6 ((pairedExact_maxCover_add_one hps).2 _ hb)
  · have ht := twin_intervalBound_of_pairedBound hw
    exact (intervalLength_exact ⟨_,ht⟩).2 _ ht

/-- The manuscript exponent bounds both Jacobsthal values at an equal-size prime support. -/
theorem paired_and_twin_at_2187_div_512 {z : ℝ} (hz : 1 < z) (hlog : 515602114 ≤ Real.log z)
    {ps : List ℕ} (hps : PrimeSupport ps) (hbase : ∀ p ∈ ps, 5 ≤ p)
    (hcard : ps.toFinset.card = (strictSievePrimes z).card) :
    pairedJacobsthal (6*ps.prod) ≤ 6*⌈z^(2187/512:ℝ)/320⌉₊ ∧
      twinJacobsthal (6*ps.prod) ≤ 6*⌈z^(2187/512:ℝ)/320⌉₊ := by
  let L := ⌈z^(2187/512:ℝ)/320⌉₊
  have hL : z^(2187/512:ℝ)/320 ≤ (L:ℝ) := Nat.le_ceil _
  have hz0 : 0 < z := by linarith
  have hLreal : (0:ℝ) < L :=
    (div_pos (Real.rpow_pos_of_pos hz0 _) (by norm_num)).trans_le hL
  apply paired_and_twin_of_bound hps hbase
  refine paired_bound_of_positive_count hps hbase (by exact_mod_cast hLreal) ?_
  intro B hB hcap
  have hpr (p : ℕ) (hp : p ∈ ps.toFinset) : p.Prime ∧ 5 ≤ p :=
    ⟨hps.2 p (List.mem_toFinset.mp hp), hbase p (List.mem_toFinset.mp hp)⟩
  have h := short_count_at_2187_div_512_of_equal_support hz hlog ps.toFinset hpr hcard B hB hcap L hL
  have hpos := mul_pos (mul_pos (by norm_num : (0:ℝ) < 11/10^6) hLreal) (sieveV_pos z)
  exact_mod_cast hpos.trans_le h

/-- The manuscript exponent bounds both Jacobsthal values at an equal-size prime support. -/
theorem paired_and_twin_at_137_div_32 {z : ℝ} (hz : 1 < z) (hlog : 514426015 ≤ Real.log z)
    {ps : List ℕ} (hps : PrimeSupport ps) (hbase : ∀ p ∈ ps, 5 ≤ p)
    (hcard : ps.toFinset.card = (strictSievePrimes z).card) :
    pairedJacobsthal (6*ps.prod) ≤ 6*⌈z^(137/32:ℝ)/11500⌉₊ ∧
      twinJacobsthal (6*ps.prod) ≤ 6*⌈z^(137/32:ℝ)/11500⌉₊ := by
  let L := ⌈z^(137/32:ℝ)/11500⌉₊
  have hL : z^(137/32:ℝ)/11500 ≤ (L:ℝ) := Nat.le_ceil _
  have hz0 : 0 < z := by linarith
  have hLreal : (0:ℝ) < L :=
    (div_pos (Real.rpow_pos_of_pos hz0 _) (by norm_num)).trans_le hL
  apply paired_and_twin_of_bound hps hbase
  refine paired_bound_of_positive_count hps hbase (by exact_mod_cast hLreal) ?_
  intro B hB hcap
  have hpr (p : ℕ) (hp : p ∈ ps.toFinset) : p.Prime ∧ 5 ≤ p :=
    ⟨hps.2 p (List.mem_toFinset.mp hp), hbase p (List.mem_toFinset.mp hp)⟩
  have h := short_count_at_137_div_32_of_equal_support hz hlog ps.toFinset hpr hcard B hB hcap L hL
  have hpos := mul_pos (mul_pos (by norm_num : (0:ℝ) < 4/10^4) hLreal) (sieveV_pos z)
  exact_mod_cast hpos.trans_le h

end
end TwinJacobsthal.Pass164
