import TwinJacobsthal.Pass181RankinDensity
import TwinJacobsthal.TwinCondensation

open scoped BigOperators
namespace TwinJacobsthal.Pass181
open Pass180

/-- Assign each surviving start a different spare prime and lift the
assignments while preserving the chosen shift at the previously used primes. -/
theorem rankin_cover_with_spare_primes (U k : ℕ) (S R : Finset ℕ) (hdisj : Disjoint S R)
    (hP : ∀ p ∈ S ∪ R, p.Prime)
    (hCount : (twinSiftByResidues (Finset.Icc 1 U) S (fun _ => k)).card ≤ R.card) :
    U < twinJacobsthal (∏ p ∈ S ∪ R, p) := by
  classical
  let T := twinSiftByResidues (Finset.Icc 1 U) S (fun _ => k)
  have hCard : Fintype.card T ≤ Fintype.card R := by simpa only [Fintype.card_coe] using hCount
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hCard
  let r (p : ℕ) : ℕ :=
    if p ∈ S then k
    else if h : ∃ t : T, (e t).val = p then p - h.choose.val % p else 0
  let K := Nat.chineseRemainderOfFinset r id (S ∪ R) (fun p hp => (hP p hp).ne_zero)
    (fun p hp q hq hne => (Nat.coprime_primes (hP p hp) (hP q hq)).mpr hne)
  have hcrt (p : ℕ) (hp : p ∈ S ∪ R) : (K : ℕ) ≡ r p [MOD p] := K.property p hp
  have hshift (p : ℕ) (hp : p ∈ S ∪ R) (v : ℕ) (hv : p ∣ r p+v) : p ∣ (K : ℕ)+v :=
    Nat.modEq_zero_iff_dvd.mp (((hcrt p hp).add_right v).trans (Nat.modEq_zero_iff_dvd.mpr hv))
  have hcover (u : ℕ) (hu : u ∈ Finset.Icc 1 U) :
      ∃ p ∈ S ∪ R, p ∣ (K : ℕ)+u ∨ p ∣ (K : ℕ)+u+2 := by
    by_cases ht : u ∈ T
    · let t : T := ⟨u,ht⟩
      let p := (e t).val
      have hpR : p ∈ R := (e t).property
      have hp : p ∈ S ∪ R := Finset.mem_union_right _ hpR
      have hpS : p ∉ S := fun h => Finset.disjoint_left.mp hdisj h hpR
      have hassign : ∃ t' : T, (e t').val = p := ⟨t,rfl⟩
      have hchoose : hassign.choose = t := e.injective (Subtype.ext hassign.choose_spec)
      have hr : r p = p - u%p := by
        unfold r
        rw [if_neg hpS, dif_pos hassign, hchoose]
      refine ⟨p,hp,Or.inl (hshift p hp u ?_)⟩
      have heq : p-u%p+u = p*(u/p+1) := by
        have hm := Nat.mod_add_div u p
        have hl := Nat.mod_lt u (hP p hp).pos
        rw [Nat.mul_add, Nat.mul_one]
        omega
      rw [hr,heq]
      exact dvd_mul_right _ _
    · have hfail : ¬ ∀ p ∈ S, ¬ p ∣ k+u ∧ ¬ p ∣ k+u+2 :=
        fun h => ht (Finset.mem_filter.mpr ⟨hu,h⟩)
      push_neg at hfail
      obtain ⟨p,hp,hd⟩ := hfail
      have hp' := Finset.mem_union_left R hp
      by_cases hd' : p ∣ k+u
      · exact ⟨p,hp',Or.inl (hshift p hp' u (by simpa [r,hp] using hd'))⟩
      · refine ⟨p,hp',Or.inr ?_⟩
        simpa only [← Nat.add_assoc] using hshift p hp' (u+2) (by simpa [r,hp,Nat.add_assoc] using hd hd')
  let P := ∏ p ∈ S ∪ R, p
  let L := (S ∪ R).toList
  have hL : PrimeSupport L := ⟨Finset.nodup_toList _, fun p hp => hP p (Finset.mem_toList.mp hp)⟩
  have hPL : L.prod = P := by simp [L,P]
  have hSq : Squarefree P := hPL ▸ hL.squarefree
  have hB := (twinJacobsthal_exact hSq).1
  change U < twinJacobsthal P
  apply Nat.lt_of_not_ge
  intro h
  obtain ⟨u, hu₁, hu₂, hg⟩ := hB (K : ℕ)
  have hu : u ∈ Finset.Icc 1 U := Finset.mem_Icc.mpr ⟨by omega, hu₂.trans h⟩
  obtain ⟨p,hp,hdu | hdv⟩ := hcover u hu
  · rw [TwinGood, PairGood, ← hPL, gcd_primeProduct_eq_one_iff hL] at hg
    exact hg.1 p (Finset.mem_toList.mpr hp) (by exact_mod_cast hdu)
  · rw [TwinGood, PairGood, ← hPL, gcd_primeProduct_eq_one_iff hL,
      gcd_primeProduct_eq_one_iff hL] at hg
    exact hg.2 p (Finset.mem_toList.mpr hp) (by exact_mod_cast hdv)

/-- The real first-moment estimate feeds the spare-prime covering argument
directly. Only the upper bound on the middle-prime candidate count is needed. -/
theorem rankin_jacobsthal_of_middle_bound (U : ℕ) {N x : ℕ} (hN : 3 ≤ N) (hNx : N ≤ x)
    (R : Finset ℕ) (hR : ∀ p ∈ R, p.Prime ∧ x < p)
    (hCount : ((rankinMiddleCandidates U N x).card : ℝ) * (sieveVInclusive (N : ℝ)/6) <
      (R.card : ℝ)+1) :
    U < twinJacobsthal (∏ p ∈ (x+1).primesBelow ∪ R, p) := by
  obtain ⟨k, _, hk⟩ := rankin_average_middle U hN hNx
  apply rankin_cover_with_spare_primes U k (x+1).primesBelow R
  · apply Finset.disjoint_left.mpr
    intro p hp hpR
    have h₁ := Nat.lt_of_mem_primesBelow hp
    have h₂ := (hR p hpR).2
    omega
  · intro p hp
    rcases Finset.mem_union.mp hp with hp | hp
    · exact Nat.prime_of_mem_primesBelow hp
    · exact (hR p hp).1
  · have ht := hk.trans_lt hCount
    have hn : (twinSiftByResidues (Finset.Icc 1 U) ((x+1).primesBelow) (fun _ => k)).card < R.card+1 := by
      exact_mod_cast ht
    omega

noncomputable def rankinCofactorCandidates (U x : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 U).filter fun u => Nonempty (RankinCofactorPair u U x)

theorem rankin_middle_card_le_split (U N x : ℕ) (hx : U+2 < x*x) :
    (rankinMiddleCandidates U N x).card ≤
      (smoothTwinMembers U (N+1)).card + (rankinCofactorCandidates U x).card := by
  classical
  refine (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
  intro u hu
  obtain ⟨hu₀, h₁, h₂⟩ := Finset.mem_filter.mp hu
  obtain ⟨hu₁, hu₂⟩ := Finset.mem_Icc.mp hu₀
  rcases rankin_smooth_or_cofactors (by omega : 0 < u) hu₂ hx h₁ h₂ with ha | hb
  · exact Finset.mem_union_left _ ha
  · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hu₀,hb⟩)

theorem rankin_jacobsthal_of_split_count {N x : ℕ} (hN : 3 ≤ N) (hNx : N ≤ x)
    (hx : 16 ≤ Real.log (x : ℝ)) (R : Finset ℕ) (hR : ∀ p ∈ R, p.Prime ∧ x < p)
    (hCount : (↑(smoothTwinMembers (Pass179.rankinLength x) (N+1)).card +
        ↑(rankinCofactorCandidates (Pass179.rankinLength x) x).card : ℝ) *
      (sieveVInclusive (N : ℝ)/6) < (R.card : ℝ)+1) :
    Pass179.rankinLength x < twinJacobsthal (∏ p ∈ (x+1).primesBelow ∪ R, p) := by
  apply rankin_jacobsthal_of_middle_bound _ hN hNx R hR
  have h₀ := rankin_middle_card_le_split _ N x (rankin_length_lt_square hx)
  have hR₀ : (↑(rankinMiddleCandidates (Pass179.rankinLength x) N x).card : ℝ) ≤
      ↑(smoothTwinMembers (Pass179.rankinLength x) (N+1)).card +
        ↑(rankinCofactorCandidates (Pass179.rankinLength x) x).card := by exact_mod_cast h₀
  have hV : 0 ≤ sieveVInclusive (N : ℝ)/6 := by
    unfold sieveVInclusive sieveVPartialProduct
    exact div_nonneg (Finset.prod_nonneg fun p _ => (sieveVFactorNat_pos p).le) (by norm_num)
  exact (mul_le_mul_of_nonneg_right hR₀ hV).trans_lt hCount

end TwinJacobsthal.Pass181
