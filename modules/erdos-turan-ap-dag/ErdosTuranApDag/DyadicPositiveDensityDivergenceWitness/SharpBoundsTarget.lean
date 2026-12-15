import ErdosTuranApDag.Specs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.CastCard
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open scoped Classical

namespace ErdosTuranApDag.DyadicPositiveDensityDivergenceWitness

open ErdosTuranApDag.Specs
theorem dyadic_pos_density_div_ok : ErdosTuranApDag.Specs.DyadicPositiveDensityDivergenceWitnessSpec := by
  intro A δ hδ hdensity
  let S (k : ℕ) : Finset ℕ := (Finset.Icc 1 (2 ^ k)).filter (fun a => a ∈ A)
  let C (k : ℕ) : ℝ := (S k).card
  let H (k : ℕ) : ℝ := ∑ a ∈ S k, 1 / (a : ℝ)
  have hsub (k : ℕ) : S k ⊆ S (k + 1) := by
    intro a ha
    obtain ⟨hi, hA⟩ := Finset.mem_filter.mp ha
    obtain ⟨h₁, h₂⟩ := Finset.mem_Icc.mp hi
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨h₁, h₂.trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ k))⟩, hA⟩
  have hbound (k : ℕ) (T : Finset ℕ) (hT : T ⊆ S k) :
      (T.card : ℝ) / (2 : ℝ)^k ≤ ∑ a ∈ T, 1 / (a : ℝ) := by
    calc
      _ = ∑ _a ∈ T, 1 / (2 : ℝ)^k := by simp [div_eq_mul_inv, nsmul_eq_mul]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro a ha
        have ⟨hlo, hhi⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp (hT ha)).1
        exact one_div_le_one_div_of_le
          (by exact_mod_cast (show 0 < a by omega))
          (by exact_mod_cast hhi)
  have hstep (k : ℕ) (hk : 1 ≤ k) :
      (H k - C k / (2 : ℝ)^k) + δ / 2 ≤
        H (k + 1) - C (k + 1) / (2 : ℝ)^(k + 1) := by
    let T := S (k + 1) \ S k
    have hT : T ⊆ S (k + 1) := Finset.sdiff_subset
    have hcard : (T.card : ℝ) = C (k + 1) - C k := Finset.cast_card_sdiff (hsub k)
    have hsum : (∑ a ∈ T, 1 / (a : ℝ)) + H k = H (k + 1) :=
      Finset.sum_sdiff (hsub k)
    have hb := hbound (k + 1) T hT
    rw [hcard, sub_div] at hb
    have hhalving : C k / (2 : ℝ)^(k + 1) = (C k / (2 : ℝ)^k) / 2 := by
      rw [pow_succ, div_mul_eq_div_div]
    rw [hhalving] at hb
    have hd : δ ≤ C k / (2 : ℝ)^k := by
      apply (le_div_iff₀ (pow_pos (by norm_num : (0 : ℝ) < 2) k)).2
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using hdensity k hk
    linarith only [hb, hsum, hd]
  have hiter (q : ℕ) :
      (q : ℝ) * (δ / 2) ≤ H (q + 1) - C (q + 1) / (2 : ℝ)^(q + 1) := by
    induction q with
    | zero =>
      have hb := hbound 1 (S 1) (Finset.Subset.refl _)
      change C 1 / (2 : ℝ)^1 ≤ H 1 at hb
      simp only [Nat.cast_zero, zero_mul]
      exact sub_nonneg.mpr hb
    | succ q ih =>
      have hs := hstep (q + 1) (by omega)
      rw [Nat.cast_succ]
      linarith only [ih, hs]
  intro M
  have hp : 0 < δ / 2 := by linarith only [hδ]
  obtain ⟨q, hq⟩ := exists_nat_gt (M / (δ / 2))
  have hM := (div_lt_iff₀ hp).mp hq
  have hC : 0 ≤ C (q + 1) / (2 : ℝ)^(q + 1) :=
    div_nonneg (Nat.cast_nonneg _) (pow_nonneg (by norm_num) _)
  refine ⟨2 ^ (q + 1), ?_⟩
  change M ≤ H (q + 1)
  linarith only [hM, hC, hiter q]

end ErdosTuranApDag.DyadicPositiveDensityDivergenceWitness
