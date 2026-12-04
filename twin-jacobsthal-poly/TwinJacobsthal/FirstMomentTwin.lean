import TwinJacobsthal.FirstMomentCovering

namespace TwinJacobsthal

/-- Canonical natural representative of the inverse-three chord spacing. -/
def twinStepResidue (p : ℕ) : ℕ := (Nat.gcdA 3 p % p).toNat

theorem twinStepResidue_cast {p : ℕ} (hp : 0 < p) :
    (twinStepResidue p : ℤ) = Nat.gcdA 3 p % p := by
  exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast (ne_of_gt hp)))

theorem twinStepResidue_bounds {p : ℕ} (hp : Nat.Prime p) (h5 : 5 ≤ p) :
    0 < twinStepResidue p ∧ twinStepResidue p < p := by
  have hcop : Nat.Coprime 3 p :=
    (Nat.coprime_primes Nat.prime_three hp).mpr (by omega)
  have hi : Int.ModEq (p : ℤ) (3*Nat.gcdA 3 p) 1 := by
    simpa only [hcop.gcd_eq_one,Nat.cast_one] using Int.gcd_a_modEq 3 p
  have hn : Nat.gcdA 3 p % p ≠ 0 := by
    intro hz
    have hh : (1 : ℤ)%p = 0 := by
      rw [← hi]
      simp [Int.mul_emod,hz]
    have hp1 : (1 : ℤ) < p := by exact_mod_cast (show 1 < p by omega)
    rw [Int.emod_eq_of_lt (by omega) hp1] at hh
    omega
  have hcast := twinStepResidue_cast hp.pos
  have hlo := Int.emod_nonneg (Nat.gcdA 3 p) (show (p : ℤ) ≠ 0 by exact_mod_cast hp.ne_zero)
  have hhi := Int.emod_lt_of_pos (Nat.gcdA 3 p) (show (0 : ℤ) < p by exact_mod_cast hp.pos)
  constructor <;> omega

/-- The twin first-moment construction keeps the inverse-three chord coupling;
only one arbitrary survivor is assigned to each remaining prime. -/
theorem twin_firstMoment_coverable {ps qs : List ℕ} (hps : PrimeSupport ps)
    (hqs : PrimeSupport qs) (hd : List.Disjoint ps qs)
    (h5 : ∀ p ∈ ps++qs, 5 ≤ p) (M : ℕ)
    (hbound : (M : ℚ)*twoResidueDensity ps.toFinset < (qs.length : ℚ)+1) :
    TwinCoverable (ps++qs) M := by
  obtain ⟨a,ha⟩ := exists_firstMomentSurvivors_le hps twinStepResidue qs.length M
    (fun p hp => twinStepResidue_bounds (hps.2 p hp) (h5 p (List.mem_append_left qs hp))) hbound
  let T := firstMomentSurvivors ps twinStepResidue a M
  obtain ⟨C,hC⟩ := singleResidues_of_card_le hqs.1 ha
  let c : ℕ → ℤ := fun p => if p ∈ ps then -(a : ℤ) else C p
  refine ⟨c,?_⟩
  intro x hx hxM
  by_cases ht : x ∈ T
  · obtain ⟨p,hp,hcov⟩ := hC x ht
    have hn : p ∉ ps := fun hh => List.disjoint_left.mp hd hh hp
    exact ⟨p,List.mem_append_right ps hp,Or.inl (by simpa [c,hn] using hcov)⟩
  · have hh : ¬ ∀ p ∈ ps, (a+x)%p ≠ 0 ∧ (a+x)%p ≠ twinStepResidue p := by
      intro hn
      exact ht (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hx,hxM⟩,hn⟩)
    push_neg at hh
    obtain ⟨p,hp,himp⟩ := hh
    by_cases hz : (a+x)%p = 0
    · refine ⟨p,List.mem_append_left qs hp,Or.inl ?_⟩
      simpa [c,hp] using (firstMoment_translate_hit (b := 0) (by simpa using hz))
    · have hpPrime := hps.2 p hp
      have hp5 := h5 p (List.mem_append_left qs hp)
      have he : (a+x)%p = twinStepResidue p % p := by
        simpa [Nat.mod_eq_of_lt (twinStepResidue_bounds hpPrime hp5).2] using himp hz
      have ht := firstMoment_translate_hit he
      have hbmod : Int.ModEq (p : ℤ) (twinStepResidue p) (Nat.gcdA 3 p) := by
        change (twinStepResidue p : ℤ)%p = Nat.gcdA 3 p%p
        rw [twinStepResidue_cast hpPrime.pos,Int.emod_emod]
      refine ⟨p,List.mem_append_left qs hp,Or.inr ?_⟩
      have hh := (show Int.ModEq (p : ℤ) (x : ℤ) ((twinStepResidue p : ℤ)-a) from ht).trans
        (hbmod.sub_right (a : ℤ))
      simpa [c,hp,sub_eq_add_neg,add_comm] using hh

/-- A strengthened ceiling form obtained by averaging on the modulo-six
condensed progression and then applying the exact twin condensation theorem. -/
theorem twin_firstMoment_lower {ps qs : List ℕ} (hps : PrimeSupport ps)
    (hqs : PrimeSupport qs) (hd : List.Disjoint ps qs)
    (h5 : ∀ p ∈ ps++qs, 5 ≤ p) :
    6*⌈((qs.length : ℚ)+1)/twoResidueDensity ps.toFinset⌉₊ ≤
      twinJacobsthal (6*(ps++qs).prod) := by
  have hfull := hps.append_disjoint hqs hd
  have h2 : 2 ∉ ps++qs := by intro h; have := h5 2 h; omega
  have h3 : 3 ∉ ps++qs := by intro h; have := h5 3 h; omega
  have hpos : 0 < twoResidueDensity ps.toFinset := twoResidueDensity_pos (by
    intro p hp; have := h5 p (List.mem_append_left qs (List.mem_toFinset.mp hp)); omega)
  have hratio : ((qs.length : ℚ)+1)/twoResidueDensity ps.toFinset ≤
      (maxTwinCover (ps++qs)+1 : ℕ) := by
    apply (div_le_iff₀ hpos).mpr
    by_contra hn
    have hc := twin_firstMoment_coverable hps hqs hd h5 (maxTwinCover (ps++qs)+1)
      (by push_cast; push_cast at hn; linarith)
    have := twinCoverable_le_maxTwinCover hfull h2 hc
    omega
  have hceil : ⌈((qs.length : ℚ)+1)/twoResidueDensity ps.toFinset⌉₊ ≤
      maxTwinCover (ps++qs)+1 := Nat.ceil_le.mpr hratio
  rw [twinJacobsthal_six_maxTwinCover hfull h2 h3]
  exact Nat.mul_le_mul_left 6 hceil

/-- The uncondensed ceiling appearing in Theorem 2.3(1) follows as well. -/
theorem twin_firstMoment_paper_lower {ps qs : List ℕ} (hps : PrimeSupport ps)
    (hqs : PrimeSupport qs) (hd : List.Disjoint ps qs)
    (h5 : ∀ p ∈ ps++qs, 5 ≤ p) :
    ⌈6*((qs.length : ℚ)+1)/twoResidueDensity ps.toFinset⌉₊ ≤
      twinJacobsthal (6*(ps++qs).prod) := by
  apply le_trans _ (twin_firstMoment_lower hps hqs hd h5)
  apply Nat.ceil_le.mpr
  have h : ((qs.length : ℚ)+1)/twoResidueDensity ps.toFinset ≤
      (⌈((qs.length : ℚ)+1)/twoResidueDensity ps.toFinset⌉₊ : ℕ) :=
    Nat.ceil_le.mp (le_refl _)
  push_cast
  simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℚ) ≤ 6)

end TwinJacobsthal
