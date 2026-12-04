import Subcubic.PrimePowerReciprocal
import Subcubic.InitialOddMass

/-! The initial harmonic mass and the three extra disjoint families give
the paper's lower bound before its wheel-block estimates are applied. -/
namespace Subcubic
open scoped BigOperators

theorem primePowerFamily_subset_radicalSupport {W : ℝ} {p : ℕ}
    (hW : 0 < W) (hp : p.Prime) (ho : Odd p) (hp2 : 2 < p) :
    {n | PrimePowerFamily W p n} ⊆ oddRadicalSupport W := by
  intro n hn
  exact ⟨primePowerFamily_pos hW hp hn, primePowerFamily_odd ho hp2 hn,
    primePowerFamily_radical_le hW hp hn⟩

theorem initialOdd_disjoint_primePowerFamily {W : ℝ} {p : ℕ}
    (hW : 0 < W) (hp : p.Prime) :
    Disjoint (initialOdd W : Set ℕ) {n | PrimePowerFamily W p n} :=
  (primePowerFamily_disjoint_initial hW hp).mono_left
    (fun _ hn => (mem_initialOdd.mp hn).2.2)

theorem selberg_harmonic_wheel_lower_bound {W : ℝ} (hW : 0 < W) :
    (oddHarmonic ⌊(W+1)/2⌋₊:ℝ) + (1/6)*wheelReciprocalSum W 3 +
      (1/20)*wheelReciprocalSum W 5 + (1/42)*wheelReciprocalSum W 7 ≤
        oddSelbergDenominator W := by
  let S : Set ℕ := initialOdd W
  let F : ℕ → Set ℕ := fun p => {n | PrimePowerFamily W p n}
  have hp3 : Nat.Prime 3 := by norm_num
  have hp5 : Nat.Prime 5 := by norm_num
  have hp7 : Nat.Prime 7 := by norm_num
  have h03 : Disjoint S (F 3) := initialOdd_disjoint_primePowerFamily hW hp3
  have h05 : Disjoint S (F 5) := initialOdd_disjoint_primePowerFamily hW hp5
  have h07 : Disjoint S (F 7) := initialOdd_disjoint_primePowerFamily hW hp7
  have h35 : Disjoint (F 3) (F 5) := primePowerFamily_disjoint hp3 hp5 (by norm_num)
  have h37 : Disjoint (F 3) (F 7) := primePowerFamily_disjoint hp3 hp7 (by norm_num)
  have h57 : Disjoint (F 5) (F 7) := primePowerFamily_disjoint hp5 hp7 (by norm_num)
  have h035 : Disjoint (S ∪ F 3) (F 5) := Set.disjoint_union_left.mpr ⟨h05,h35⟩
  have h0357 : Disjoint ((S ∪ F 3) ∪ F 5) (F 7) :=
    Set.disjoint_union_left.mpr ⟨Set.disjoint_union_left.mpr ⟨h07,h37⟩,h57⟩
  have h0 := hasSum_initialOdd W
  have h3 := hasSum_primePowerFamily (W := W) hp3
  have h5 := hasSum_primePowerFamily (W := W) hp5
  have h7 := hasSum_primePowerFamily (W := W) hp7
  have h03sum := HasSum.add_disjoint (f := fun n : ℕ => (n:ℝ)⁻¹) h03 h0 h3
  have h035sum := HasSum.add_disjoint (f := fun n : ℕ => (n:ℝ)⁻¹) h035 h03sum h5
  have hsum := HasSum.add_disjoint (f := fun n : ℕ => (n:ℝ)⁻¹) h0357 h035sum h7
  have hS : ((S ∪ F 3) ∪ F 5) ∪ F 7 ⊆ oddRadicalSupport W := by
    intro n hn
    rcases hn with ((h | h) | h) | h
    · exact initialOdd_subset_radicalSupport W h
    · exact primePowerFamily_subset_radicalSupport hW hp3 (by decide) (by omega) h
    · exact primePowerFamily_subset_radicalSupport hW hp5 (by decide) (by omega) h
    · exact primePowerFamily_subset_radicalSupport hW hp7 (by decide) (by omega) h
  have h := reciprocal_mass_le_Jodd hW.le hS hsum
  simpa only [one_div, Nat.reduceSub, Nat.reduceMul, Nat.cast_ofNat] using h

theorem selberg_log_wheel_lower_bound {W : ℝ} (hW : 3721 ≤ W) :
    (oddHarmonic 1860:ℝ) + (1/2)*Real.log (W/3721) +
      (1/6)*wheelReciprocalSum W 3 + (1/20)*wheelReciprocalSum W 5 +
        (1/42)*wheelReciprocalSum W 7 < oddSelbergDenominator W := by
  have hh := oddHarmonic_tail_3721 hW
  have hm := selberg_harmonic_wheel_lower_bound (by linarith : 0 < W)
  linarith

end Subcubic
