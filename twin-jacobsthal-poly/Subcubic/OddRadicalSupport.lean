import Subcubic.RadicalReciprocal

/-! The odd radical cutoff is the disjoint union of finitely many radical
fibers. This identifies exactly which infinite reciprocal sum equals Jodd. -/
namespace Subcubic
open scoped BigOperators

noncomputable def oddRadicals (W : ℝ) : Finset ℕ :=
  (Finset.Icc 1 ⌊W⌋₊).filter (fun d => Odd d ∧ Squarefree d)

def oddRadicalSupport (W : ℝ) : Set ℕ :=
  {n | 0 < n ∧ Odd n ∧ (primeRadical n:ℝ) ≤ W}

theorem prime_dvd_primeRadical_iff {p n : ℕ} (hp : p.Prime) (hn : 0 < n) :
    p ∣ primeRadical n ↔ p ∣ n := by
  refine ⟨fun h => h.trans (primeRadical_dvd n), fun h => ?_⟩
  exact Finset.dvd_prod_of_mem (fun q => q) (Nat.mem_primeFactors.mpr ⟨hp,h,hn.ne'⟩)

theorem odd_of_primeRadical_odd {n : ℕ} (hn : 0 < n) (hr : Odd (primeRadical n)) :
    Odd n := by
  have h : ¬ 2 ∣ n := fun h => hr.not_two_dvd_nat
    ((prime_dvd_primeRadical_iff Nat.prime_two hn).mpr h)
  exact Nat.not_even_iff_odd.mp (by simpa only [even_iff_two_dvd] using h)

theorem mem_oddRadicals {W : ℝ} (hW : 0 ≤ W) {d : ℕ} :
    d ∈ oddRadicals W ↔ 0 < d ∧ (d:ℝ) ≤ W ∧ Odd d ∧ Squarefree d := by
  simp only [oddRadicals, Finset.mem_filter, Finset.mem_Icc, Nat.le_floor_iff hW]
  constructor
  · rintro ⟨⟨hd,hw⟩,ho,hs⟩
    exact ⟨by omega,hw,ho,hs⟩
  · rintro ⟨hd,hw,ho,hs⟩
    exact ⟨⟨by omega,hw⟩,ho,hs⟩

theorem radical_fibers_disjoint {d e : ℕ} (hde : d ≠ e) :
    Disjoint {n : ℕ | 0 < n ∧ primeRadical n = d}
      {n : ℕ | 0 < n ∧ primeRadical n = e} := by
  apply Set.disjoint_left.mpr
  intro n hn he
  exact hde (hn.2.symm.trans he.2)

theorem oddRadicalSupport_eq_union {W : ℝ} (hW : 0 ≤ W) :
    oddRadicalSupport W = ⋃ d ∈ oddRadicals W, {n : ℕ | 0 < n ∧ primeRadical n = d} := by
  ext n
  simp only [Set.mem_iUnion, Set.mem_setOf_eq]
  constructor
  · intro hn
    refine ⟨primeRadical n, (mem_oddRadicals hW).mpr
      ⟨primeRadical_pos n, hn.2.2, primeRadical_odd hn.2.1, primeRadical_squarefree n⟩,
      hn.1, rfl⟩
  · rintro ⟨d, hd, hn, he⟩
    obtain ⟨_,hbound,hodd,_⟩ := (mem_oddRadicals hW).mp hd
    exact ⟨hn, odd_of_primeRadical_odd hn (he ▸ hodd), he ▸ hbound⟩

theorem oddSelbergDenominator_eq_sum (W : ℝ) :
    oddSelbergDenominator W = ∑ d ∈ oddRadicals W, (d.totient:ℝ)⁻¹ := by
  unfold oddSelbergDenominator oddSelbergDenominatorNat oddRadicals
  rw [Finset.sum_filter]
  push_cast
  apply Finset.sum_congr rfl
  intro d hd
  split_ifs <;> simp [one_div]

theorem hasSum_oddRadicalSupport {W : ℝ} (hW : 0 ≤ W) :
    HasSum (fun n : oddRadicalSupport W => (n.val:ℝ)⁻¹) (oddSelbergDenominator W) := by
  rw [oddSelbergDenominator_eq_sum, oddRadicalSupport_eq_union hW]
  refine hasSum_sum_disjoint (f := fun n : ℕ => (n:ℝ)⁻¹) (oddRadicals W)
    (t := fun d => {n : ℕ | 0 < n ∧ primeRadical n = d}) ?_ ?_
  · intro d hd e he hde
    exact radical_fibers_disjoint hde
  · intro d hd
    exact hasSum_reciprocal_radicalFiber ((mem_oddRadicals hW).mp hd).2.2.2

theorem summable_oddRadicalSupport {W : ℝ} (hW : 0 ≤ W) :
    Summable (fun n : oddRadicalSupport W => (n.val:ℝ)⁻¹) :=
  (hasSum_oddRadicalSupport hW).summable

theorem tsum_oddRadicalSupport {W : ℝ} (hW : 0 ≤ W) :
    (∑' n : oddRadicalSupport W, (n.val:ℝ)⁻¹) = oddSelbergDenominator W :=
  (hasSum_oddRadicalSupport hW).tsum_eq

end Subcubic
