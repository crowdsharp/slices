import Subcubic.Wheel210SelbergSupport

/-! The full wheel denominator as a convergent reciprocal mass. This proves
the harmonic lower comparison without a numerical or asymptotic hypothesis. -/
namespace Subcubic.Wheel210
open scoped BigOperators

theorem primeRadical_coprime_iff {n Q : ℕ} (hn : 0 < n) :
    (primeRadical n).Coprime Q ↔ n.Coprime Q := by
  constructor
  · intro h
    apply Nat.coprime_of_dvd'
    intro p hp hpn hpQ
    exact Nat.dvd_one.mpr (Nat.eq_one_of_dvd_coprimes h
      ((prime_dvd_primeRadical_iff hp hn).mpr hpn) hpQ)
  · intro h
    exact h.of_dvd_left (primeRadical_dvd n)

def unitRadicalSupport (W : ℝ) : Set ℕ :=
  {n | 0 < n ∧ n.Coprime 210 ∧ (primeRadical n : ℝ) ≤ W}

theorem unitRadicalSupport_eq_union {W : ℝ} (hW : 0 ≤ W) :
    unitRadicalSupport W =
      ⋃ d ∈ radicals W, {n : ℕ | 0 < n ∧ primeRadical n = d} := by
  ext n
  simp only [Set.mem_iUnion, Set.mem_setOf_eq]
  constructor
  · intro hn
    refine ⟨primeRadical n, (mem_radicals hW).mpr
      ⟨primeRadical_pos n, hn.2.2, primeRadical_squarefree n,
        (primeRadical_coprime_iff hn.1).mpr hn.2.1⟩, hn.1, rfl⟩
  · rintro ⟨d, hd, hn, he⟩
    obtain ⟨_, hbound, _, hcop⟩ := (mem_radicals hW).mp hd
    exact ⟨hn, (primeRadical_coprime_iff hn).mp (he ▸ hcop), he ▸ hbound⟩

theorem hasSum_unitRadicalSupport {W : ℝ} (hW : 0 ≤ W) :
    HasSum (fun n : unitRadicalSupport W => (n.val : ℝ)⁻¹)
      (fullSelbergDenominator W) := by
  rw [fullSelbergDenominator, unitRadicalSupport_eq_union hW]
  refine hasSum_sum_disjoint (f := fun n : ℕ => (n : ℝ)⁻¹) (radicals W)
    (t := fun d => {n : ℕ | 0 < n ∧ primeRadical n = d}) ?_ ?_
  · intro d hd e he hde
    exact radical_fibers_disjoint hde
  · intro d hd
    exact hasSum_reciprocal_radicalFiber ((mem_radicals hW).mp hd).2.2.1

theorem reciprocal_mass_le_fullSelbergDenominator {W a : ℝ} (hW : 0 ≤ W)
    {S : Set ℕ} (hS : S ⊆ unitRadicalSupport W)
    (hs : HasSum (fun n : S => (n.val : ℝ)⁻¹) a) :
    a ≤ fullSelbergDenominator W := by
  let e : S → unitRadicalSupport W := fun n => ⟨n.val, hS n.property⟩
  have he : Function.Injective e := by
    intro x y h
    apply Subtype.ext
    exact congrArg (fun n : unitRadicalSupport W => n.val) h
  exact hasSum_le_inj (f := fun n : S => (n.val : ℝ)⁻¹)
    (g := fun n : unitRadicalSupport W => (n.val : ℝ)⁻¹) e he
    (fun n _ => inv_nonneg.mpr (Nat.cast_nonneg n.val)) (fun _ => le_rfl) hs
    (hasSum_unitRadicalSupport hW)

noncomputable def unitsUpTo (Q : ℕ) (W : ℝ) : Finset ℕ :=
  (Finset.Icc 1 ⌊W⌋₊).filter (fun n => n.Coprime Q)

theorem mem_unitsUpTo {Q n : ℕ} {W : ℝ} (hW : 0 ≤ W) :
    n ∈ unitsUpTo Q W ↔ 0 < n ∧ (n : ℝ) ≤ W ∧ n.Coprime Q := by
  simp only [unitsUpTo, Finset.mem_filter, Finset.mem_Icc, Nat.le_floor_iff hW]
  constructor
  · rintro ⟨⟨hn, hnW⟩, hc⟩
    exact ⟨by omega, hnW, hc⟩
  · rintro ⟨hn, hnW, hc⟩
    exact ⟨⟨by omega, hnW⟩, hc⟩

noncomputable def coprimeHarmonic (Q : ℕ) (W : ℝ) : ℝ :=
  ∑ n ∈ unitsUpTo Q W, (n : ℝ)⁻¹

theorem coprimeHarmonic_nonneg (Q : ℕ) (W : ℝ) : 0 ≤ coprimeHarmonic Q W :=
  Finset.sum_nonneg (fun _ _ => by positivity)

theorem unitsUpTo_subset_unitRadicalSupport {W : ℝ} (hW : 0 ≤ W) :
    (unitsUpTo 210 W : Set ℕ) ⊆ unitRadicalSupport W := by
  intro n hn
  obtain ⟨hn0, hnW, hnc⟩ := (mem_unitsUpTo hW).mp hn
  refine ⟨hn0, hnc, ?_⟩
  exact (by exact_mod_cast primeRadical_le hn0 : (primeRadical n : ℝ) ≤ n).trans hnW

theorem coprimeHarmonic_le_fullSelbergDenominator {W : ℝ} (hW : 0 ≤ W) :
    coprimeHarmonic 210 W ≤ fullSelbergDenominator W :=
  reciprocal_mass_le_fullSelbergDenominator hW
    (unitsUpTo_subset_unitRadicalSupport hW) ((unitsUpTo 210 W).hasSum _)

end Subcubic.Wheel210
