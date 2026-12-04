import TwinJacobsthal.ResidueCovering
import Mathlib.Data.Nat.Find

/-! Existence of the paired Jacobsthal value and an attained maximal covering.
This removes any need to assume that the relevant minima/maxima exist. -/
namespace TwinJacobsthal

/-- Every prime admits an allowed residue; at 2 the forbidden classes agree. -/
theorem exists_avoiding_residue {p : ℕ} (hp : p.Prime) (u v : ℤ)
    (he : p = 2 → u % p = v % p) :
    ∃ r : ℕ, r < p ∧ (r : ℤ) ≠ u % p ∧ (r : ℤ) ≠ v % p := by
  by_cases hp2 : p = 2
  · subst p
    have hv := he rfl
    have h0 := Int.emod_nonneg u (by decide : (2 : ℤ) ≠ 0)
    have h1 := Int.emod_lt_of_pos u (by decide : (0 : ℤ) < 2)
    by_cases hu : u % 2 = 0
    · exact ⟨1, by decide, by norm_num at *; omega, by norm_num at *; omega⟩
    · exact ⟨0, by decide, by norm_num at *; omega, by norm_num at *; omega⟩
  · have hp3 : 2 < p := by have := hp.two_le; omega
    by_cases h0 : (0 : ℤ) ≠ u % p ∧ (0 : ℤ) ≠ v % p
    · exact ⟨0, by omega, h0⟩
    by_cases h1 : (1 : ℤ) ≠ u % p ∧ (1 : ℤ) ≠ v % p
    · exact ⟨1, by omega, h1⟩
    · exact ⟨2, hp3, by norm_num; omega, by norm_num; omega⟩

/-- A complete period cannot be covered by an admissible assignment. -/
theorem not_coverable_period {ps : List ℕ} (h : PrimeSupport ps) :
    ¬ Coverable ps ps.prod := by
  classical
  rintro ⟨u, v, he, hc⟩
  have hchoose : ∀ p : ℕ, ∃ r : ℕ, p ∈ ps →
      r < p ∧ (r : ℤ) ≠ u p % p ∧ (r : ℤ) ≠ v p % p := by
    intro p
    by_cases hp : p ∈ ps
    · obtain ⟨r, hr⟩ := exists_avoiding_residue (h.2 p hp) (u p) (v p)
        (by intro hp2; subst p; exact he hp)
      exact ⟨r, fun _ => hr⟩
    · exact ⟨0, fun hh => (hp hh).elim⟩
  choose r hr using hchoose
  let t := Nat.chineseRemainderOfList r (fun p => p) ps h.pairwise_coprime
  have ht : t.val < ps.prod := by
    simpa using Nat.chineseRemainderOfList_lt_prod r (fun p => p) ps
      h.pairwise_coprime (fun p hp => (h.2 p hp).ne_zero)
  let q := if t.val = 0 then ps.prod else t.val
  have hq0 : 1 ≤ q := by dsimp [q]; split_ifs <;> omega
  have hqP : q ≤ ps.prod := by dsimp [q]; split_ifs <;> omega
  have hqmod (p : ℕ) (hp : p ∈ ps) : q % p = r p := by
    have hpdiv : p ∣ ps.prod := List.dvd_prod hp
    have htr : t.val % p = r p :=
      (show t.val % p = r p % p from t.property p hp).trans (Nat.mod_eq_of_lt (hr p hp).1)
    dsimp [q]
    split_ifs with hzero
    · rw [hzero, Nat.zero_mod] at htr
      exact (Nat.mod_eq_zero_of_dvd hpdiv).trans htr
    · exact htr
  obtain ⟨p, hp, hu | hv⟩ := hc q hq0 hqP
  · have hqr : (q : ℤ) % p = r p := by exact_mod_cast hqmod p hp
    exact (hr p hp).2.1 (hqr.symm.trans hu)
  · have hqr : (q : ℤ) % p = r p := by exact_mod_cast hqmod p hp
    exact (hr p hp).2.2 (hqr.symm.trans hv)

theorem coverable_zero (ps : List ℕ) : Coverable ps 0 := by
  refine ⟨fun _ => 0, fun _ => 0, fun _ => rfl, ?_⟩
  intro q hq hq0
  omega

theorem Coverable.mono {ps : List ℕ} {M K : ℕ} (h : Coverable ps M) (hKM : K ≤ M) :
    Coverable ps K := by
  obtain ⟨u, v, he, hc⟩ := h
  exact ⟨u, v, he, fun q hq hqK => hc q hq (hqK.trans hKM)⟩

theorem Coverable.lt_period {ps : List ℕ} (hp : PrimeSupport ps) {M : ℕ}
    (h : Coverable ps M) : M < ps.prod := by
  by_contra hn
  exact not_coverable_period hp (h.mono (by omega))

/-- The entire modulus is always a valid paired bound. -/
theorem pairedBound_period {ps : List ℕ} (h : PrimeSupport ps) :
    PairedBound ps.prod ps.prod := by
  have hp : 0 < ps.prod := (coverable_zero ps).lt_period h
  exact (pairedBound_iff_not_coverable h hp).mpr (not_coverable_period h)

/-- An attained maximum, with a proved finite search limit. -/
noncomputable def maxCover (ps : List ℕ) : ℕ :=
  @Nat.findGreatest (Coverable ps) (Classical.decPred _) ps.prod

theorem maxCover_coverable {ps : List ℕ} : Coverable ps (maxCover ps) := by
  classical
  exact Nat.findGreatest_spec (Nat.zero_le _) (coverable_zero ps)

theorem coverable_le_maxCover {ps : List ℕ} (hp : PrimeSupport ps) {M : ℕ}
    (hc : Coverable ps M) : M ≤ maxCover ps := by
  classical
  exact Nat.le_findGreatest (Nat.le_of_lt (hc.lt_period hp)) hc

/-- Proposition 2.1(1): the paired value is one more than the maximal run. -/
theorem pairedExact_maxCover_add_one {ps : List ℕ} (hp : PrimeSupport ps) :
    PairedExact ps.prod (maxCover ps + 1) := by
  have hb : PairedBound ps.prod (maxCover ps + 1) := by
    apply (pairedBound_iff_not_coverable hp (by omega)).mpr
    intro hc
    have := coverable_le_maxCover hp hc
    omega
  refine ⟨hb, ?_⟩
  intro L hL
  by_contra hn
  have hc : Coverable ps L := maxCover_coverable.mono (by omega)
  exact (pairedBound_iff_not_coverable hp hL.1).mp hL hc

/-- Existence for every squarefree modulus, including m=1. -/
theorem exists_pairedBound_of_squarefree {m : ℕ} (hm : Squarefree m) :
    ∃ L, PairedBound m L := by
  have hps : PrimeSupport m.primeFactorsList :=
    ⟨hm.nodup_primeFactorsList, fun _ hp => Nat.prime_of_mem_primeFactorsList hp⟩
  have hb := pairedBound_period hps
  rw [Nat.prod_primeFactorsList hm.ne_zero] at hb
  exact ⟨m, hb⟩

/-- The actual paired Jacobsthal function. Its domain in this paper is squarefree
m≥1. Outside that domain this definition makes no assertion about finiteness. -/
noncomputable def pairedJacobsthal (m : ℕ) : ℕ := by
  classical
  exact if h : ∃ L, PairedBound m L then @Nat.find (PairedBound m) (Classical.decPred _) h else 0

theorem pairedJacobsthal_exact {m : ℕ} (hm : Squarefree m) :
    PairedExact m (pairedJacobsthal m) := by
  classical
  have he := exists_pairedBound_of_squarefree hm
  unfold pairedJacobsthal
  rw [dif_pos he]
  exact ⟨Nat.find_spec he, fun _ hL => Nat.find_min' he hL⟩

theorem pairedJacobsthal_eq_maxCover_add_one {ps : List ℕ} (hp : PrimeSupport ps) :
    pairedJacobsthal ps.prod = maxCover ps + 1 :=
  pairedExact_unique (pairedJacobsthal_exact hp.squarefree) (pairedExact_maxCover_add_one hp)

end TwinJacobsthal
