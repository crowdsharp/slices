import TwinJacobsthal.Pass181RankinAveraging
import TwinJacobsthal.SieveProductEndpoints

open scoped BigOperators
namespace TwinJacobsthal.Pass181
open Pass180

theorem rankin_density_eq_inclusive {N : ℕ} (hN : 3 ≤ N) :
    (∏ p ∈ (N+1).primesBelow, twinLocalDensity p) = sieveVInclusive (N : ℝ)/6 := by
  let s := (N+1).primesBelow
  let small : Finset ℕ := {2,3}
  have hsub : small ⊆ s := by
    intro p hp
    simp only [small, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> exact Nat.mem_primesBelow.mpr ⟨by omega, by decide⟩
  have hsd : s \ small = (Finset.range (N+1)).filter (fun p => p.Prime ∧ 5 ≤ p) := by
    ext p
    simp only [s, small, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, Nat.mem_primesBelow,
      Finset.mem_filter, Finset.mem_range]
    by_cases hp : p.Prime
    · have hp₂ := hp.two_le
      have hp₄ : p ≠ 4 := fun h => (by decide : ¬ Nat.Prime 4) (h ▸ hp)
      simp [hp]
      omega
    · simp [hp]
  have hV : (∏ p ∈ s \ small, twinLocalDensity p) = sieveVInclusive (N : ℝ) := by
    rw [hsd, sieveVInclusive, Nat.floor_natCast, sieveVPartialProduct, Finset.prod_filter]
    apply Finset.prod_congr rfl
    intro p _
    by_cases hp : p.Prime ∧ 5 ≤ p
    · have h₂ : p ≠ 2 := by have := hp.2; omega
      have hle : 2 ≤ p := hp.1.two_le
      have hn : (p:ℝ) ≠ 0 := by exact_mod_cast hp.1.ne_zero
      simp only [sieveVFactorNat, if_pos hp, twinLocalDensity, twinLoss, if_neg h₂, Nat.cast_sub hle,
        Nat.cast_ofNat]
      field_simp
    · simp [sieveVFactorNat, hp]
  change (∏ p ∈ s, twinLocalDensity p) = _
  rw [← Finset.prod_sdiff hsub, hV]
  norm_num [small, Finset.prod_insert, twinLocalDensity, twinLoss]
  ring

noncomputable def rankinMiddleCandidates (U N x : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 U).filter fun u =>
    ClearsMiddlePrimes u (N+1) x ∧ ClearsMiddlePrimes (u+2) (N+1) x

/-- The surviving starts after sieving by every prime at most x can be
bounded by the middle-prime candidate count times the full small-prime density. -/
theorem rankin_average_middle (U : ℕ) {N x : ℕ} (hN : 3 ≤ N) (hNx : N ≤ x) :
    ∃ k : ℕ, (∀ p : ℕ, p.Prime → N < p → p ≤ x → p ∣ k) ∧
      ((twinSiftByResidues (Finset.Icc 1 U) ((x+1).primesBelow) (fun _ => k)).card : ℝ) ≤
      ((rankinMiddleCandidates U N x).card : ℝ) * (sieveVInclusive (N : ℝ)/6) := by
  classical
  let T := rankinMiddleCandidates U N x
  let S := (N+1).primesBelow
  let M := (x+1).primesBelow.filter fun p => N < p
  have hSplit : S ∪ M = (x+1).primesBelow := by
    ext p
    simp only [S, M, Finset.mem_union, Finset.mem_filter, Nat.mem_primesBelow]
    constructor <;> intro h
    · rcases h with h | h <;> exact ⟨by omega, by tauto⟩
    · by_cases hn : N < p
      · exact Or.inr ⟨h, hn⟩
      · exact Or.inl ⟨by omega,h.2⟩
  have hDis : Disjoint S M := by
    apply Finset.disjoint_left.mpr
    intro p hS hM
    have hl := Nat.lt_of_mem_primesBelow hS
    have hr := (Finset.mem_filter.mp hM).2
    omega
  have hT (u : ℕ) (hu : u ∈ T) (p : ℕ) (hp : p ∈ M) : ¬ p ∣ u ∧ ¬ p ∣ u+2 := by
    have hc := (Finset.mem_filter.mp hu).2
    obtain ⟨hpx, hpN⟩ := Finset.mem_filter.mp hp
    have hpr := Nat.prime_of_mem_primesBelow hpx
    have hle := Nat.lt_succ_iff.mp (Nat.lt_of_mem_primesBelow hpx)
    exact ⟨hc.1 p hpr hpN hle, hc.2 p hpr hpN hle⟩
  obtain ⟨k, hk, hbound⟩ := rankin_average_crt T S M
    (fun p hp => Nat.prime_of_mem_primesBelow (hSplit ▸ hp)) hDis hT
  have hM (p : ℕ) (hp : p.Prime) (hNp : N < p) (hpx : p ≤ x) : p ∣ k :=
    hk p (Finset.mem_filter.mpr ⟨Nat.mem_primesBelow.mpr ⟨by omega,hp⟩,hNp⟩)
  have hEq : twinSiftByResidues (Finset.Icc 1 U) ((x+1).primesBelow) (fun _ => k) =
      twinSiftByResidues T ((x+1).primesBelow) (fun _ => k) := by
    ext u
    simp only [twinSiftByResidues, T, rankinMiddleCandidates, Finset.mem_filter]
    constructor
    · rintro ⟨hu,h⟩
      have hm (p : ℕ) (hp : p.Prime) (hn : N+1 ≤ p) (hx : p ≤ x) : ¬ p ∣ u ∧ ¬ p ∣ u+2 := by
        have hh := h p (Nat.mem_primesBelow.mpr ⟨by omega,hp⟩)
        rwa [Nat.add_assoc, Nat.dvd_add_right (hM p hp hn hx),
          Nat.dvd_add_right (hM p hp hn hx)] at hh
      exact ⟨⟨hu, fun p hp hn hx => (hm p hp hn hx).1, fun p hp hn hx => (hm p hp hn hx).2⟩, h⟩
    · exact fun ⟨⟨hu,_⟩,h⟩ => ⟨hu,h⟩
  rw [hSplit, ← hEq] at hbound
  change _ ≤ _ * ∏ p ∈ (N+1).primesBelow, twinLocalDensity p at hbound
  rw [rankin_density_eq_inclusive hN] at hbound
  exact ⟨k, hM, hbound⟩

end TwinJacobsthal.Pass181
