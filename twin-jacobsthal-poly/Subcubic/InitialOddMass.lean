import Subcubic.OddRadicalSupport
import Subcubic.OddHarmonicTail
import Subcubic.OddBoard

/-! The initial odd integers below a real cutoff, with their exact harmonic
mass and inclusion in the radical cutoff. -/
namespace Subcubic
open scoped BigOperators

noncomputable def initialOdd (W : ℝ) : Finset ℕ :=
  oddBoard 0 ⌊(W+1)/2⌋₊

theorem mem_initialOdd {W : ℝ} {n : ℕ} :
    n ∈ initialOdd W ↔ 0 < n ∧ Odd n ∧ (n:ℝ) ≤ W := by
  constructor
  · intro hn
    obtain ⟨j,hj,he⟩ := Finset.mem_image.mp hn
    have hjM := Finset.mem_range.mp hj
    have hfloor : ((j+1:ℕ):ℝ) ≤ (W+1)/2 :=
      (Nat.le_floor_iff (by
        have hmpos : 0 < ⌊(W+1)/2⌋₊ := by omega
        exact zero_le_one.trans (Nat.floor_pos.mp hmpos))).mp (by omega)
    simp only [zero_add] at he
    subst n
    refine ⟨by omega, ⟨j, by omega⟩, ?_⟩
    push_cast at hfloor ⊢
    linarith
  · rintro ⟨hn,ho,hw⟩
    obtain ⟨j,rfl⟩ := ho.exists_bit1
    have hj : ((j+1:ℕ):ℝ) ≤ (W+1)/2 := by push_cast at hw ⊢; linarith
    have hfloor := Nat.le_floor hj
    apply Finset.mem_image.mpr
    exact ⟨j, Finset.mem_range.mpr (by omega), by simp⟩

theorem initialOdd_reciprocal_sum (W : ℝ) :
    (∑ n ∈ initialOdd W, (n:ℝ)⁻¹) = (oddHarmonic ⌊(W+1)/2⌋₊:ℝ) := by
  unfold initialOdd oddBoard
  rw [Finset.sum_image (fun i hi j hj h => oddBoard_index_injective 0 h)]
  simp only [zero_add, oddHarmonic, Rat.cast_sum, Rat.cast_div, Rat.cast_one,
    Rat.cast_inv, Rat.cast_natCast, one_div]

theorem hasSum_initialOdd (W : ℝ) :
    HasSum (fun n : (initialOdd W : Set ℕ) => (n.val:ℝ)⁻¹)
      (oddHarmonic ⌊(W+1)/2⌋₊:ℝ) := by
  rw [← initialOdd_reciprocal_sum]
  exact (initialOdd W).hasSum _

theorem initialOdd_subset_radicalSupport (W : ℝ) :
    (initialOdd W : Set ℕ) ⊆ oddRadicalSupport W := by
  intro n hn
  obtain ⟨hp,ho,hw⟩ := mem_initialOdd.mp hn
  refine ⟨hp,ho,?_⟩
  exact (show (primeRadical n:ℝ) ≤ n by exact_mod_cast primeRadical_le hp).trans hw

theorem reciprocal_mass_le_Jodd {W a : ℝ} (hW : 0 ≤ W) {S : Set ℕ}
    (hS : S ⊆ oddRadicalSupport W)
    (hs : HasSum (fun n : S => (n.val:ℝ)⁻¹) a) : a ≤ oddSelbergDenominator W := by
  let e : S → oddRadicalSupport W := fun n => ⟨n.val,hS n.property⟩
  have he : Function.Injective e := by
    intro x y h
    apply Subtype.ext
    exact congrArg (fun n : oddRadicalSupport W => n.val) h
  exact hasSum_le_inj (f := fun n : S => (n.val:ℝ)⁻¹)
    (g := fun n : oddRadicalSupport W => (n.val:ℝ)⁻¹) e he
    (fun n _ => inv_nonneg.mpr (Nat.cast_nonneg n.val)) (fun _ => le_rfl) hs
    (hasSum_oddRadicalSupport hW)

theorem oddHarmonic_le_Jodd {W : ℝ} (hW : 0 ≤ W) :
    (oddHarmonic ⌊(W+1)/2⌋₊:ℝ) ≤ oddSelbergDenominator W :=
  reciprocal_mass_le_Jodd hW (initialOdd_subset_radicalSupport W) (hasSum_initialOdd W)

end Subcubic
