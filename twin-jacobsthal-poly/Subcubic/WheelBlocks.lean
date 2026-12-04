import Subcubic.PrimePowerReciprocal
import Subcubic.WheelCofactorConditions

/-! Complete residue blocks give a lower bound for the cofactor mass.
The residues need only be a certified subset of the reduced residue classes. -/
namespace Subcubic
open scoped BigOperators

theorem residue_block_injective {B : ℕ} {R : Finset ℕ}
    (hR : ∀ r ∈ R, 0 < r ∧ r ≤ B) :
    Set.InjOn (fun kr : ℕ × ℕ => kr.1*B+kr.2) {kr | kr.2 ∈ R} := by
  intro a ha b hb he
  obtain ⟨ha0,haB⟩ := hR a.2 ha
  obtain ⟨hb0,hbB⟩ := hR b.2 hb
  have hk : a.1 = b.1 := by
    rcases lt_trichotomy a.1 b.1 with h | h | h
    · have hh : (a.1+1)*B ≤ b.1*B := Nat.mul_le_mul_right B h
      dsimp at he
      nlinarith
    · exact h
    · have hh : (b.1+1)*B ≤ a.1*B := Nat.mul_le_mul_right B h
      dsimp at he
      nlinarith
  apply Prod.ext hk
  dsimp at he
  rw [hk] at he
  omega

theorem wheel_blocks_lower_bound {W : ℝ} {p B lo hi : ℕ} {R : Finset ℕ}
    (hR : ∀ r ∈ R, 0 < r ∧ r ≤ B)
    (hmem : ∀ k ∈ Finset.Ico lo hi, ∀ r ∈ R, WheelBase W p (k*B+r)) :
    ((R.card:ℝ)/B) * (∑ k ∈ Finset.Ico lo hi, (k+1:ℝ)⁻¹) ≤
      wheelReciprocalSum W p := by
  classical
  let T := (Finset.Ico lo hi) ×ˢ R
  let f : ℕ × ℕ → ℕ := fun kr => kr.1*B+kr.2
  have hf : Set.InjOn f (↑T : Set (ℕ × ℕ)) := by
    apply (residue_block_injective hR).mono
    intro kr hkr
    exact (Finset.mem_product.mp hkr).2
  have hsub : T.image f ⊆ wheelCofactors W p := by
    intro n hn
    obtain ⟨⟨k,r⟩,hkr,rfl⟩ := Finset.mem_image.mp hn
    obtain ⟨hk,hr⟩ := Finset.mem_product.mp hkr
    exact mem_wheelCofactors.mpr (hmem k hk r hr)
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun n _ _ => inv_nonneg.mpr (Nat.cast_nonneg n : (0:ℝ) ≤ n))
  change (∑ n ∈ T.image f, (n:ℝ)⁻¹) ≤ wheelReciprocalSum W p at hsum
  rw [Finset.sum_image hf] at hsum
  have hterm : (∑ kr ∈ T, ((B:ℝ)*(kr.1+1))⁻¹) ≤
      ∑ kr ∈ T, ((f kr:ℕ):ℝ)⁻¹ := by
    apply Finset.sum_le_sum
    intro kr hkr
    obtain ⟨hr0,hrB⟩ := hR kr.2 (Finset.mem_product.mp hkr).2
    apply inv_anti₀
    · dsimp [f]
      exact_mod_cast (show 0 < kr.1*B+kr.2 by omega)
    · dsimp [f]
      push_cast
      have hrB' : (kr.2:ℝ) ≤ B := by exact_mod_cast hrB
      nlinarith
  have he : (∑ kr ∈ T, ((B:ℝ)*(kr.1+1))⁻¹) =
      ((R.card:ℝ)/B) * (∑ k ∈ Finset.Ico lo hi, (k+1:ℝ)⁻¹) := by
    simp only [T, Finset.sum_product, mul_inv_rev, Finset.sum_const, nsmul_eq_mul]
    rw [← Finset.mul_sum, ← Finset.sum_mul]
    ring
  rw [he] at hterm
  exact hterm.trans hsum

theorem harmonic_block_log_lower {lo hi : ℕ} (h : lo ≤ hi) :
    Real.log (((hi:ℝ)+1)/(lo+1)) ≤ ∑ k ∈ Finset.Ico lo hi, (k+1:ℝ)⁻¹ := by
  have aux : Real.log (hi+1:ℝ)-Real.log (lo+1:ℝ) ≤
      ∑ k ∈ Finset.Ico lo hi, (k+1:ℝ)⁻¹ := by
    induction hi, h using Nat.le_induction with
    | base => simp
    | succ hi h ih =>
      rw [Finset.sum_Ico_succ_top h]
      have hp : (0:ℝ) < (hi+1+1)/(hi+1) := by positivity
      have hs := Real.log_le_sub_one_of_pos hp
      rw [Real.log_div (by positivity) (by positivity)] at hs
      have he : (hi+1+1:ℝ)/(hi+1)-1 = (hi+1:ℝ)⁻¹ := by field_simp
      rw [he] at hs
      push_cast
      linarith
  rw [Real.log_div (by positivity) (by positivity)]
  exact aux

end Subcubic
