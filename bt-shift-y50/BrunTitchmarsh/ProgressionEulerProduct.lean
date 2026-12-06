import BrunTitchmarsh.ProgressionWheel

/-! Divisibility monotonicity of the finite inverse Euler factor in Lemma 3.3. -/
namespace BrunTitchmarsh
open Finset

noncomputable def inverseSquareEulerFactor (M : ℕ) : ℝ :=
  ∏ p ∈ M.primeFactors, (1 + 1 / (p : ℝ)^2)⁻¹

theorem inverseSquareEulerFactor_pos (M : ℕ) : 0 < inverseSquareEulerFactor M := by
  apply prod_pos
  intro p hp
  positivity

theorem inverseSquareEulerFactor_le_one (M : ℕ) : inverseSquareEulerFactor M ≤ 1 := by
  apply Finset.prod_le_one₀
  · intro p hp
    positivity
  · intro p hp
    apply inv_le_one_of_one_le₀
    exact le_add_of_nonneg_right (by positivity)

theorem inverseSquareEulerFactor_antitone_dvd {M N : ℕ} (hN : 0 < N) (hMN : M ∣ N) :
    inverseSquareEulerFactor N ≤ inverseSquareEulerFactor M := by
  have hsub := Nat.primeFactors_mono hMN hN.ne'
  unfold inverseSquareEulerFactor
  rw [← prod_sdiff hsub]
  calc
    _ ≤ 1 * (∏ p ∈ M.primeFactors, (1 + 1 / (p : ℝ)^2)⁻¹) := by
      apply mul_le_mul_of_nonneg_right
      · apply Finset.prod_le_one₀
        · intro p hp
          positivity
        · intro p hp
          apply inv_le_one_of_one_le₀
          exact le_add_of_nonneg_right (by positivity)
      · exact (inverseSquareEulerFactor_pos M).le
    _ = _ := one_mul _

theorem inverseSquareEulerFactor_lcm_210 {k : ℕ} (hk : 0 < k) :
    inverseSquareEulerFactor (Nat.lcm k 210) ≤ inverseSquareEulerFactor 210 :=
  inverseSquareEulerFactor_antitone_dvd (Nat.lcm_pos hk (by norm_num)) (Nat.dvd_lcm_right k 210)

theorem progressionModulus_inverseSquareEulerFactor {k : ℕ} (hk : 0 < k) :
    inverseSquareEulerFactor (progressionModulus k) ≤ inverseSquareEulerFactor 210 :=
  inverseSquareEulerFactor_lcm_210 hk

/-- Count and parameter conclusions of the manuscript's coprime-wheel reduction, without requiring
the unnecessary coprimality hypothesis on the residue a. -/
theorem manuscript_affineCRT_reduction {k L : ℕ} (hk : 0 < k) (hL : 0 < L)
    (hcop : L.Coprime (progressionModulus k)) (a : ℤ) (x : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    let Q := progressionWheel k
    let R := progressionWheelError Q k L a x y
    ((progressionWheelMultiples Q k L a x y).card : ℝ) = density Q*y/((k : ℝ)*L)+R ∧
      |R| < wheelRhoReal Q ∧ |R| < (106 : ℝ)/35 ∧
      selbergEta 210 ≤ selbergEta (progressionModulus k) ∧
      inverseSquareEulerFactor (progressionModulus k) ≤ inverseSquareEulerFactor 210 := by
  obtain ⟨he,hr⟩ := progressionWheel_count_exact hk hL hcop a x hy
  exact ⟨he,hr,progressionWheel_count_error_210 hk hL hcop a x hy,
    progressionModulus_eta_lower hk,progressionModulus_inverseSquareEulerFactor hk⟩

end BrunTitchmarsh
