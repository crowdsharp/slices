import Subcubic.SelbergDivisorSums
import Oppermann.SieveCutoff

/-! Exact squarefree supports for the modulo-210 conditioned Selberg sieve.
The truncation d <= W is closed and the prime product uses p < z. -/
namespace Subcubic.Wheel210
open scoped BigOperators
open Oppermann

noncomputable def radicals (W : ℝ) : Finset ℕ :=
  (oddRadicals W).filter (fun d => d.Coprime 210)

noncomputable def conditionedRadicals (W z : ℝ) : Finset ℕ :=
  (radicals W).filter (fun d => d ∣ sieveProduct z)

theorem radicals_subset (W : ℝ) : radicals W ⊆ oddRadicals W :=
  Finset.filter_subset _ _

theorem conditionedRadicals_subset (W z : ℝ) :
    conditionedRadicals W z ⊆ radicals W := Finset.filter_subset _ _

theorem conditionedRadicals_subset_odd (W z : ℝ) :
    conditionedRadicals W z ⊆ oddRadicals W :=
  (conditionedRadicals_subset W z).trans (radicals_subset W)

theorem mem_radicals {W : ℝ} (hW : 0 ≤ W) {d : ℕ} :
    d ∈ radicals W ↔ 0 < d ∧ (d : ℝ) ≤ W ∧ Squarefree d ∧ d.Coprime 210 := by
  rw [radicals, Finset.mem_filter, mem_oddRadicals hW]
  constructor
  · rintro ⟨⟨h0, hle, _, hs⟩, hc⟩
    exact ⟨h0, hle, hs, hc⟩
  · rintro ⟨h0, hle, hs, hc⟩
    exact ⟨⟨h0, hle, (hc.of_dvd_right (by norm_num : 2 ∣ 210)).odd_of_right, hs⟩, hc⟩

theorem mem_conditionedRadicals {W z : ℝ} (hW : 0 ≤ W) {d : ℕ} :
    d ∈ conditionedRadicals W z ↔
      0 < d ∧ (d : ℝ) ≤ W ∧ Squarefree d ∧ d.Coprime 210 ∧ d ∣ sieveProduct z := by
  rw [conditionedRadicals, Finset.mem_filter, mem_radicals hW]
  tauto

theorem radicals_divisor_closed {W : ℝ} (hW : 0 ≤ W) {N d : ℕ}
    (hN : N ∈ radicals W) (hd : d ∣ N) : d ∈ radicals W := by
  obtain ⟨hN, hc⟩ := Finset.mem_filter.mp hN
  exact Finset.mem_filter.mpr ⟨oddRadicals_divisor_closed hW hN hd, hc.of_dvd_left hd⟩

theorem conditionedRadicals_divisor_closed {W z : ℝ} (hW : 0 ≤ W) {N d : ℕ}
    (hN : N ∈ conditionedRadicals W z) (hd : d ∣ N) :
    d ∈ conditionedRadicals W z := by
  obtain ⟨hN, hp⟩ := Finset.mem_filter.mp hN
  exact Finset.mem_filter.mpr ⟨radicals_divisor_closed hW hN hd, hd.trans hp⟩

theorem conditionedRadicals_one {W z : ℝ} (hW : 1 ≤ W) :
    1 ∈ conditionedRadicals W z := by
  apply (mem_conditionedRadicals (by linarith : 0 ≤ W)).mpr
  exact ⟨by norm_num, by simpa using hW, by norm_num, by norm_num, one_dvd _⟩

theorem conditionedRadicals_filter_dvd {W z : ℝ} (hW : 0 ≤ W) {N : ℕ}
    (hN : N ∈ conditionedRadicals W z) :
    (conditionedRadicals W z).filter (fun d => d ∣ N) = N.divisors := by
  ext d
  have hN0 := ((mem_conditionedRadicals hW).mp hN).1.ne'
  simp only [Finset.mem_filter]
  constructor
  · intro h
    exact Nat.mem_divisors.mpr ⟨h.2, hN0⟩
  · intro h
    have hd := Nat.dvd_of_mem_divisors h
    exact ⟨conditionedRadicals_divisor_closed hW hN hd, hd⟩

theorem conditionedRadicals_sum_multiples {W z : ℝ} (hW : 0 ≤ W)
    (f : ℕ → ℕ → ℝ) :
    (∑ d ∈ conditionedRadicals W z,
      ∑ N ∈ (conditionedRadicals W z).filter (fun N => d ∣ N), f d N) =
      ∑ N ∈ conditionedRadicals W z, ∑ d ∈ N.divisors, f d N := by
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro N hN
  rw [← Finset.sum_filter, conditionedRadicals_filter_dvd hW hN]

noncomputable def fullSelbergDenominator (W : ℝ) : ℝ :=
  ∑ d ∈ radicals W, (d.totient : ℝ)⁻¹

noncomputable def selbergDenominator (W z : ℝ) : ℝ :=
  ∑ d ∈ conditionedRadicals W z, (d.totient : ℝ)⁻¹

noncomputable def selbergUpsilon (W : ℝ) : ℝ :=
  ∑ N ∈ radicals W, ∏ p ∈ N.primeFactors, ((p : ℝ)+1)/(p-1 : ℕ)

noncomputable def conditionedUpsilon (W z : ℝ) : ℝ :=
  ∑ N ∈ conditionedRadicals W z, ∏ p ∈ N.primeFactors, ((p : ℝ)+1)/(p-1 : ℕ)

theorem selbergDenominator_nonneg (W z : ℝ) : 0 ≤ selbergDenominator W z :=
  Finset.sum_nonneg (fun _ _ => by positivity)

theorem selbergDenominator_one_le {W z : ℝ} (hW : 1 ≤ W) :
    1 ≤ selbergDenominator W z := by
  have h := Finset.single_le_sum
    (fun d (_ : d ∈ conditionedRadicals W z) => by positivity :
      ∀ d ∈ conditionedRadicals W z, (0 : ℝ) ≤ (d.totient : ℝ)⁻¹)
    (conditionedRadicals_one hW)
  simpa [selbergDenominator] using h

theorem selbergDenominator_le_full (W z : ℝ) :
    selbergDenominator W z ≤ fullSelbergDenominator W :=
  Finset.sum_le_sum_of_subset_of_nonneg (conditionedRadicals_subset W z)
    (fun _ _ _ => by positivity)

theorem selbergUpsilon_nonneg (W : ℝ) : 0 ≤ selbergUpsilon W :=
  Finset.sum_nonneg (fun _ _ => Finset.prod_nonneg (fun _ _ => by positivity))

theorem conditionedUpsilon_nonneg (W z : ℝ) : 0 ≤ conditionedUpsilon W z :=
  Finset.sum_nonneg (fun _ _ => Finset.prod_nonneg (fun _ _ => by positivity))

theorem conditionedUpsilon_le (W z : ℝ) : conditionedUpsilon W z ≤ selbergUpsilon W :=
  Finset.sum_le_sum_of_subset_of_nonneg (conditionedRadicals_subset W z)
    (fun _ _ _ => Finset.prod_nonneg (fun _ _ => by positivity))

end Subcubic.Wheel210
