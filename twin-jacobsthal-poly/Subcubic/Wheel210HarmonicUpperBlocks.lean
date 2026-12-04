import Subcubic.Wheel210HarmonicCertificate
import Mathlib.NumberTheory.Harmonic.Bounds

/-! Upper comparisons with complete residue blocks, including the incomplete
last block at a real cutoff. -/
namespace Subcubic.Wheel210
open scoped BigOperators

theorem coprimeHarmonic_mono (Q : ℕ) : Monotone (coprimeHarmonic Q) := by
  intro a b hab
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · exact Finset.filter_subset_filter _ (Finset.Icc_subset_Icc le_rfl (Nat.floor_le_floor hab))
  · intro n _ _
    positivity

theorem coprimeHarmonic_le_prefix {Q : ℕ} {W : ℝ} (hQ : 0 < Q) (hW : 0 ≤ W) :
    coprimeHarmonic Q W ≤ residueHarmonicPrefix Q (⌊W/(Q : ℝ)⌋₊+1) := by
  classical
  let M := ⌊W/(Q : ℝ)⌋₊
  let T := (Finset.range (M+1)) ×ˢ unitResidues Q
  let f : ℕ × ℕ → ℕ := fun kr => kr.1*Q+kr.2
  have hQR : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hf : Set.InjOn f (↑T : Set (ℕ × ℕ)) := by
    apply (residue_block_injective (R := unitResidues Q)
      (fun r hr => ⟨(mem_unitResidues.mp hr).1, (mem_unitResidues.mp hr).2.1⟩)).mono
    intro kr hkr
    exact (Finset.mem_product.mp hkr).2
  have hsub : unitsUpTo Q W ⊆ T.image f := by
    intro n hn
    obtain ⟨hn0, hnW, hnc⟩ := (mem_unitsUpTo hW).mp hn
    let k := (n-1)/Q
    let r := (n-1)%Q+1
    have he : k*Q+r = n := by
      dsimp [k, r]
      have hh := Nat.mod_add_div (n-1) Q
      rw [Nat.mul_comm Q] at hh
      omega
    have hr0 : 0 < r := by dsimp [r]; omega
    have hrQ : r ≤ Q := by
      have hh := Nat.mod_lt (n-1) hQ
      dsimp [r]
      omega
    have hrc : r.Coprime Q := by
      apply (Nat.coprime_add_mul_right_left r Q k).mp
      rw [Nat.add_comm, he]
      exact hnc
    have hk : k ≤ M := by
      apply Nat.le_floor
      apply (le_div_iff₀ hQR).mpr
      have hkn : k*Q ≤ n := by omega
      exact (by exact_mod_cast hkn : (k : ℝ)*Q ≤ n).trans hnW
    apply Finset.mem_image.mpr
    refine ⟨(k,r), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
      mem_unitResidues.mpr ⟨hr0, hrQ, hrc⟩⟩, he⟩
  have hs := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun n _ _ => inv_nonneg.mpr (Nat.cast_nonneg n : (0 : ℝ) ≤ n))
  rw [Finset.sum_image hf] at hs
  simpa only [coprimeHarmonic, residueHarmonicPrefix, residueHarmonic, T, f, M,
    Finset.sum_product] using hs

theorem residueHarmonic_upper {Q k : ℕ} (hQ : 0 < Q) (hk : 0 < k) :
    residueHarmonic Q k ≤ ((unitResidues Q).card : ℝ)/Q * (k : ℝ)⁻¹ := by
  have h : residueHarmonic Q k ≤ ∑ r ∈ unitResidues Q, ((Q : ℝ)*k)⁻¹ := by
    apply Finset.sum_le_sum
    intro r hr
    apply inv_anti₀
    · exact mul_pos (by exact_mod_cast hQ) (by exact_mod_cast hk)
    · push_cast
      nlinarith only [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
  simpa only [Finset.sum_const, nsmul_eq_mul, mul_inv, div_eq_mul_inv, mul_assoc] using h

theorem residueHarmonicPrefix_upper {Q : ℕ} (hQ : 0 < Q) (M : ℕ) :
    residueHarmonicPrefix Q (M+1) ≤ residueHarmonic Q 0 +
      ((unitResidues Q).card : ℝ)/Q * (harmonic M : ℝ) := by
  induction M with
  | zero => simp [residueHarmonicPrefix]
  | succ M ih =>
    rw [residueHarmonicPrefix_succ, harmonic_succ]
    push_cast
    have h := residueHarmonic_upper hQ (show 0 < M+1 by omega)
    push_cast at h
    linarith

theorem coprimeHarmonic_upper_tail {Q : ℕ} {W : ℝ}
    (hQ : 0 < Q) (hW : (Q : ℝ) ≤ W) :
    coprimeHarmonic Q W ≤ residueHarmonic Q 0 +
      ((unitResidues Q).card : ℝ)/Q * (1+Real.log (W/(Q : ℝ))) := by
  have hQR : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hh := harmonic_floor_le_one_add_log (W/(Q : ℝ)) ((le_div_iff₀ hQR).mpr (by simpa using hW))
  have hd : 0 ≤ ((unitResidues Q).card : ℝ)/Q := by positivity
  exact (coprimeHarmonic_le_prefix hQ (hQR.le.trans hW)).trans
    ((residueHarmonicPrefix_upper hQ _).trans
      (add_le_add_left (mul_le_mul_of_nonneg_left hh hd) _))

end Subcubic.Wheel210
