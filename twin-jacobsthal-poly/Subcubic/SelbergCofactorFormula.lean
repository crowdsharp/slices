import Subcubic.SelbergWeightMass

/-! Equivalence of the divisor-grouped weights with the manuscript's
coprime cofactor formula. -/
namespace Subcubic
open scoped BigOperators

theorem oddRadicals_mul_iff {W : ℝ} (hW : 0 ≤ W) {d r : ℕ}
    (hd : 0 < d) (ho : Odd d) (hs : Squarefree d) :
    d*r ∈ oddRadicals W ↔ r ∈ oddRadicals (W/(d:ℝ)) ∧ d.Coprime r := by
  have hdR : (0:ℝ) < d := by exact_mod_cast hd
  have hWd : 0 ≤ W/(d:ℝ) := div_nonneg hW hdR.le
  constructor
  · intro h
    obtain ⟨hpos,hbound,hodd,hsq⟩ := (mem_oddRadicals hW).mp h
    have hsplit := Nat.squarefree_mul_iff.mp hsq
    refine ⟨(mem_oddRadicals hWd).mpr ⟨?_,?_,?_,hsplit.2.2⟩,hsplit.1⟩
    · exact Nat.pos_of_mul_pos_left hpos
    · apply (le_div_iff₀ hdR).mpr
      push_cast at hbound
      nlinarith
    · exact hodd.of_dvd_nat (dvd_mul_left r d)
  · rintro ⟨hr,hcop⟩
    obtain ⟨hr0,hrW,hro,hrs⟩ := (mem_oddRadicals hWd).mp hr
    refine (mem_oddRadicals hW).mpr ⟨Nat.mul_pos hd hr0,?_,ho.mul hro,
      (Nat.squarefree_mul hcop).mpr ⟨hs,hrs⟩⟩
    have hb := (le_div_iff₀ hdR).mp hrW
    push_cast
    nlinarith

noncomputable def selbergWeightCofactors (W : ℝ) (d : ℕ) : Finset ℕ :=
  (oddRadicals (W/(d:ℝ))).filter (fun r => d.Coprime r)

theorem mem_selbergWeightCofactors {W : ℝ} (hW : 0 ≤ W) {d r : ℕ} :
    r ∈ selbergWeightCofactors W d ↔
      0 < r ∧ (r:ℝ) ≤ W/(d:ℝ) ∧ Squarefree r ∧ r.Coprime (2*d) := by
  have hWd : 0 ≤ W/(d:ℝ) := div_nonneg hW (Nat.cast_nonneg d)
  simp only [selbergWeightCofactors, Finset.mem_filter, mem_oddRadicals hWd]
  constructor
  · rintro ⟨⟨hr0,hrW,hro,hrs⟩,hc⟩
    exact ⟨hr0,hrW,hrs,Nat.coprime_mul_iff_right.mpr ⟨hro.coprime_two_right,hc.symm⟩⟩
  · rintro ⟨hr0,hrW,hrs,hc⟩
    obtain ⟨hc2,hcd⟩ := Nat.coprime_mul_iff_right.mp hc
    exact ⟨⟨hr0,hrW,hc2.odd_of_right,hrs⟩,hcd.symm⟩

theorem selberg_weight_cofactor_sum {W : ℝ} (hW : 0 ≤ W) {d : ℕ}
    (hd : 0 < d) (ho : Odd d) (hs : Squarefree d) :
    (∑ N ∈ (oddRadicals W).filter (fun N => d ∣ N), (N.totient:ℝ)⁻¹) =
      (d.totient:ℝ)⁻¹ * ∑ r ∈ selbergWeightCofactors W d, (r.totient:ℝ)⁻¹ := by
  rw [Finset.mul_sum]
  symm
  apply Finset.sum_bij (fun r _ => d*r)
  · intro r hr
    obtain ⟨hr,hcop⟩ := Finset.mem_filter.mp hr
    exact Finset.mem_filter.mpr ⟨(oddRadicals_mul_iff hW hd ho hs).mpr ⟨hr,hcop⟩,
      dvd_mul_right d r⟩
  · intro a ha b hb hab
    exact Nat.eq_of_mul_eq_mul_left hd hab
  · intro N hN
    obtain ⟨hN,hdiv⟩ := Finset.mem_filter.mp hN
    have he : d*(N/d) = N := Nat.mul_div_cancel' hdiv
    refine ⟨N/d,?_,he⟩
    apply Finset.mem_filter.mpr
    exact (oddRadicals_mul_iff hW hd ho hs).mp (he.symm ▸ hN)
  · intro r hr
    have hc := (Finset.mem_filter.mp hr).2
    rw [Nat.totient_mul hc, Nat.cast_mul, mul_inv]

theorem oddSelbergWeight_cofactor_formula {W : ℝ} (hW : 0 ≤ W) {d : ℕ}
    (hd : d ∈ oddRadicals W) :
    oddSelbergWeight W d =
      (ArithmeticFunction.moebius d:ℝ)*(d:ℝ)/
        ((d.totient:ℝ)*oddSelbergDenominator W) *
          ∑ r ∈ selbergWeightCofactors W d, (r.totient:ℝ)⁻¹ := by
  obtain ⟨hd0,_,hdo,hds⟩ := (mem_oddRadicals hW).mp hd
  rw [oddSelbergWeight, selberg_weight_cofactor_sum hW hd0 hdo hds]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

end Subcubic
