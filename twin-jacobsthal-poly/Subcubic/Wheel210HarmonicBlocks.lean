import Subcubic.Wheel210RadicalMass
import Subcubic.WheelBlocks

/-! Complete reduced-residue blocks and a logarithmic harmonic tail. -/
namespace Subcubic.Wheel210
open scoped BigOperators

def unitResidues (Q : ℕ) : Finset ℕ :=
  (Finset.Icc 1 Q).filter (fun r => r.Coprime Q)

theorem mem_unitResidues {Q r : ℕ} :
    r ∈ unitResidues Q ↔ 0 < r ∧ r ≤ Q ∧ r.Coprime Q := by
  simp only [unitResidues, Finset.mem_filter, Finset.mem_Icc]
  omega

theorem unitResidues_card_pos {Q : ℕ} (hQ : 0 < Q) : 0 < (unitResidues Q).card := by
  apply Finset.card_pos.mpr
  exact ⟨1, mem_unitResidues.mpr ⟨by omega, by omega, by simp⟩⟩

noncomputable def residueHarmonic (Q k : ℕ) : ℝ :=
  ∑ r ∈ unitResidues Q, ((k*Q+r : ℕ) : ℝ)⁻¹

noncomputable def residueHarmonicPrefix (Q M : ℕ) : ℝ :=
  ∑ k ∈ Finset.range M, residueHarmonic Q k

theorem residueHarmonicPrefix_succ (Q M : ℕ) :
    residueHarmonicPrefix Q (M+1) = residueHarmonicPrefix Q M + residueHarmonic Q M :=
  Finset.sum_range_succ _ _

theorem residueHarmonic_lower (Q k : ℕ) :
    ((unitResidues Q).card : ℝ)/Q * (k+1 : ℝ)⁻¹ ≤ residueHarmonic Q k := by
  have h : (∑ r ∈ unitResidues Q, ((Q : ℝ)*(k+1))⁻¹) ≤ residueHarmonic Q k := by
    apply Finset.sum_le_sum
    intro r hr
    obtain ⟨hr0, hrQ, _⟩ := mem_unitResidues.mp hr
    apply inv_anti₀
    · exact_mod_cast (show 0 < k*Q+r by omega)
    · have hrQ' : (r : ℝ) ≤ Q := by exact_mod_cast hrQ
      push_cast
      nlinarith only [hrQ']
  simpa only [Finset.sum_const, nsmul_eq_mul, mul_inv, div_eq_mul_inv,
    mul_assoc] using h

theorem residueHarmonicPrefix_le_harmonic {Q M : ℕ} {W : ℝ}
    (hW : 0 ≤ W) (hMQ : (M : ℝ)*Q ≤ W) :
    residueHarmonicPrefix Q M ≤ coprimeHarmonic Q W := by
  classical
  let T := (Finset.range M) ×ˢ unitResidues Q
  let f : ℕ × ℕ → ℕ := fun kr => kr.1*Q+kr.2
  have hf : Set.InjOn f (↑T : Set (ℕ × ℕ)) := by
    apply (residue_block_injective (R := unitResidues Q)
      (fun r hr => ⟨(mem_unitResidues.mp hr).1, (mem_unitResidues.mp hr).2.1⟩)).mono
    intro kr hkr
    exact (Finset.mem_product.mp hkr).2
  have hsub : T.image f ⊆ unitsUpTo Q W := by
    intro n hn
    obtain ⟨⟨k,r⟩, hkr, rfl⟩ := Finset.mem_image.mp hn
    obtain ⟨hk, hr⟩ := Finset.mem_product.mp hkr
    obtain ⟨hr0, hrQ, hrc⟩ := mem_unitResidues.mp hr
    have hkM := Finset.mem_range.mp hk
    have hnM : k*Q+r ≤ M*Q := by
      have hh := Nat.mul_le_mul_right Q (show k+1 ≤ M by omega)
      nlinarith
    apply (mem_unitsUpTo hW).mpr
    refine ⟨by dsimp [f]; omega, ?_, ?_⟩
    · exact (by exact_mod_cast hnM : ((k*Q+r : ℕ) : ℝ) ≤ (M : ℝ)*Q).trans hMQ
    · simpa only [f, Nat.add_comm] using
        (Nat.coprime_add_mul_right_left r Q k).mpr hrc
  have hs := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun n _ _ => inv_nonneg.mpr (Nat.cast_nonneg n : (0 : ℝ) ≤ n))
  change (∑ n ∈ T.image f, (n : ℝ)⁻¹) ≤ coprimeHarmonic Q W at hs
  rw [Finset.sum_image hf] at hs
  simpa only [T, f, residueHarmonicPrefix, residueHarmonic, Finset.sum_product] using hs

theorem residueHarmonicPrefix_increment {Q m M : ℕ} (hM : m ≤ M) :
    residueHarmonicPrefix Q m + ((unitResidues Q).card : ℝ)/Q *
      (∑ k ∈ Finset.Ico m M, (k+1 : ℝ)⁻¹) ≤ residueHarmonicPrefix Q M := by
  induction M, hM using Nat.le_induction with
  | base => simp
  | succ M hM ih =>
    rw [residueHarmonicPrefix_succ, Finset.sum_Ico_succ_top hM]
    have hs := residueHarmonic_lower Q M
    linarith

theorem residueHarmonicPrefix_log_increment {Q m M : ℕ} (hM : m ≤ M) :
    residueHarmonicPrefix Q m + ((unitResidues Q).card : ℝ)/Q *
      Real.log (((M : ℝ)+1)/(m+1)) ≤ residueHarmonicPrefix Q M := by
  have hl := mul_le_mul_of_nonneg_left (harmonic_block_log_lower hM)
    (by positivity : 0 ≤ ((unitResidues Q).card : ℝ)/Q)
  have hi := residueHarmonicPrefix_increment (Q := Q) hM
  linarith

theorem coprimeHarmonic_real_tail {Q m : ℕ} {W : ℝ}
    (hQ : 0 < Q) (hW : 0 < W) (hm : (m : ℝ)*Q ≤ W) :
    residueHarmonicPrefix Q m + ((unitResidues Q).card : ℝ)/Q *
      Real.log (W/((Q : ℝ)*(m+1))) < coprimeHarmonic Q W := by
  have hQR : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hmM : m ≤ ⌊W/(Q : ℝ)⌋₊ := Nat.le_floor ((le_div_iff₀ hQR).mpr hm)
  have hi := residueHarmonicPrefix_log_increment (Q := Q) hmM
  have hcount := residueHarmonicPrefix_le_harmonic hW.le
    ((le_div_iff₀ hQR).mp (Nat.floor_le (div_nonneg hW.le hQR.le)))
  have hratio : W/((Q : ℝ)*(m+1)) < ((⌊W/(Q : ℝ)⌋₊ : ℝ)+1)/(m+1) := by
    have ht := div_lt_div_of_pos_right (Nat.lt_floor_add_one (W/(Q : ℝ)))
      (by positivity : (0 : ℝ) < m+1)
    simpa only [div_div] using ht
  have hl := Real.log_lt_log (div_pos hW (by positivity)) hratio
  have hd : (0 : ℝ) < ((unitResidues Q).card : ℝ)/Q := by
    exact div_pos (by exact_mod_cast unitResidues_card_pos hQ) hQR
  have hmul := mul_lt_mul_of_pos_left hl hd
  linarith

end Subcubic.Wheel210
