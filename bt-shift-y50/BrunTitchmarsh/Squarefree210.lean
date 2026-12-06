import Mathlib.Analysis.Real.Pi.Bounds
import BrunTitchmarsh.SquarefreeJumpTransfer
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! The optimal squarefree error coefficient at wheel 210. A small, exact
integer certificate handles 1≤X<64; the analytic envelope handles X≥64. -/
namespace BrunTitchmarsh
open Finset

/-- A bounded divisor predicate that reduces directly in the kernel. -/
def finiteSquarefree (n : ℕ) : Prop :=
  n ≠ 0 ∧ ∀ d ∈ range (n + 1), 2 ≤ d → ¬ d * d ∣ n

instance (n : ℕ) : Decidable (finiteSquarefree n) := by
  unfold finiteSquarefree
  infer_instance

theorem finiteSquarefree_iff (n : ℕ) : finiteSquarefree n ↔ Squarefree n := by
  constructor
  · intro h d hd
    have hdn : d ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero h.1)
      (dvd_trans (dvd_mul_right d d) hd)
    by_cases hd1 : d = 1
    · simp [hd1]
    have hd0 : d ≠ 0 := by
      intro hz
      subst d
      exact h.1 (by simpa using hd)
    exact False.elim (h.2 d (mem_range.mpr (by omega)) (by omega) hd)
  · intro h
    refine ⟨h.ne_zero, ?_⟩
    intro d _ hd2 hdd
    have hd1 := Nat.isUnit_iff.mp (h d hdd)
    omega

/-- Executable version of the already defined squarefree support cardinality. -/
def squarefreePrefix (M N : ℕ) : ℕ :=
  ((range (N + 1)).filter (fun n => finiteSquarefree n ∧ n.Coprime M)).card

theorem squarefreePrefix_eq_card (M N : ℕ) :
    squarefreePrefix M N = (sieveSupport M N).card := by
  simp only [squarefreePrefix, sieveSupport, finiteSquarefree_iff]

theorem squarefreeDensity_210 : squarefreeDensity 210 = 35 / (16 * Real.pi ^ 2) := by
  have hp : (210 : ℕ).primeFactors = {2, 3, 5, 7} := by
    rw [show (210 : ℕ) = 2 * (3 * (5 * 7)) by norm_num]
    rw [Nat.primeFactors_mul (by decide : 2 ≠ 0) (by decide : 3 * (5 * 7) ≠ 0),
      Nat.primeFactors_mul (by decide : 3 ≠ 0) (by decide : 5 * 7 ≠ 0),
      Nat.primeFactors_mul (by decide : 5 ≠ 0) (by decide : 7 ≠ 0)]
    rw [(by decide : Nat.Prime 2).primeFactors, (by decide : Nat.Prime 3).primeFactors,
      (by decide : Nat.Prime 5).primeFactors, (by decide : Nat.Prime 7).primeFactors]
    decide
  norm_num [squarefreeDensity, hp]
  ring

theorem squarefreeDensity_210_bounds :
    (11 / 50 : ℝ) ≤ squarefreeDensity 210 ∧ squarefreeDensity 210 ≤ 9 / 40 := by
  rw [squarefreeDensity_210]
  have hp0 := Real.pi_pos
  have hlo := Real.pi_gt_d2
  have hhi := Real.pi_lt_d2
  constructor
  · apply (le_div_iff₀ (by positivity : 0 < 16 * Real.pi ^ 2)).mpr
    nlinarith
  · apply (div_le_iff₀ (by positivity : 0 < 16 * Real.pi ^ 2)).mpr
    nlinarith

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- Four rational inequalities per cell: both jump endpoints, at both rational
enclosures for A. Checked by kernel reduction of natural and integer arithmetic. -/
theorem squarefree_210_jump_certificate : ∀ n : Fin 64, 1 ≤ (n : ℕ) →
    (50 * (squarefreePrefix 210 n : ℤ) - 11 * (n : ℕ)) ^ 2 ≤ 39 ^ 2 * (n : ℕ) ∧
    (50 * (squarefreePrefix 210 n : ℤ) - 11 * ((n : ℕ) + 1)) ^ 2 ≤ 39 ^ 2 * ((n : ℕ) + 1) ∧
    (40 * (squarefreePrefix 210 n : ℤ) - 9 * (n : ℕ)) ^ 2 ≤ 31 ^ 2 * (n : ℕ) ∧
    (40 * (squarefreePrefix 210 n : ℤ) - 9 * ((n : ℕ) + 1)) ^ 2 ≤ 31 ^ 2 * ((n : ℕ) + 1) := by
  decide

theorem squarefree_210_jump_bounds {n : ℕ} (hn : 1 ≤ n) (hn64 : n < 64) :
    (((sieveSupport 210 n).card : ℝ) - squarefreeDensity 210 * n) ^ 2 ≤
      (1 - squarefreeDensity 210) ^ 2 * n ∧
    (((sieveSupport 210 n).card : ℝ) - squarefreeDensity 210 * (n + 1)) ^ 2 ≤
      (1 - squarefreeDensity 210) ^ 2 * (n + 1) := by
  have hc := squarefree_210_jump_certificate ⟨n, hn64⟩ hn
  have h1 : (50 * (squarefreePrefix 210 n : ℝ) - 11 * (n : ℝ)) ^ 2 ≤ 39 ^ 2 * (n : ℝ) :=
    by exact_mod_cast hc.1
  have h2 : (50 * (squarefreePrefix 210 n : ℝ) - 11 * ((n : ℝ) + 1)) ^ 2 ≤
      39 ^ 2 * ((n : ℝ) + 1) := by exact_mod_cast hc.2.1
  have h3 : (40 * (squarefreePrefix 210 n : ℝ) - 9 * (n : ℝ)) ^ 2 ≤ 31 ^ 2 * (n : ℝ) :=
    by exact_mod_cast hc.2.2.1
  have h4 : (40 * (squarefreePrefix 210 n : ℝ) - 9 * ((n : ℝ) + 1)) ^ 2 ≤
      31 ^ 2 * ((n : ℝ) + 1) := by exact_mod_cast hc.2.2.2
  rw [squarefreePrefix_eq_card] at h1 h2 h3 h4
  have hA := squarefreeDensity_210_bounds
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  constructor
  · apply squared_error_coefficient_interpolation hn' hA.1 hA.2 (by norm_num)
    · nlinarith [h1]
    · nlinarith [h3]
  · apply squared_error_coefficient_interpolation (by linarith : (1 : ℝ) ≤ n + 1)
      hA.1 hA.2 (by norm_num)
    · nlinarith [h2]
    · nlinarith [h4]

theorem squarefreeCount_210_error_lt_64 {X : ℝ} (hX : 1 ≤ X) (h64 : X < 64) :
    |squarefreeCount 210 X - squarefreeDensity 210 * X| ≤
      (1 - squarefreeDensity 210) * Real.sqrt X := by
  exact squarefreeCount_error_of_jump_certificate (L := 64)
    (by linarith [squarefreeDensity_210_bounds.2])
    (fun _ hn hn64 => squarefree_210_jump_bounds hn hn64) hX (by simpa using h64)

theorem squarefreeCount_210_error_ge_64 {X : ℝ} (hX : 64 ≤ X) :
    |squarefreeCount 210 X - squarefreeDensity 210 * X| ≤
      (1 - squarefreeDensity 210) * Real.sqrt X := by
  have h := squarefreeCount_error_above_cutoff (by norm_num : 210 ≠ 0)
    (by norm_num : (0 : ℝ) ≤ 53 / 35) (by norm_num : (0 : ℝ) < 8)
    (fun t ht => by
      simpa only [realError, density_210] using centered_discrepancy_210 ht)
    (by norm_num; exact hX)
  norm_num [density_210] at h
  apply h.trans
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg X)
  linarith [squarefreeDensity_210_bounds.2]

/-- The sharp squarefree envelope for every real X≥1. -/
theorem squarefreeCount_210_error_optimal {X : ℝ} (hX : 1 ≤ X) :
    |squarefreeCount 210 X - squarefreeDensity 210 * X| ≤
      (1 - squarefreeDensity 210) * Real.sqrt X := by
  by_cases h64 : X < 64
  · exact squarefreeCount_210_error_lt_64 hX h64
  · exact squarefreeCount_210_error_ge_64 (le_of_not_gt h64)

theorem squarefreeCount_210_one : squarefreeCount 210 1 = 1 := by
  have h : squarefreePrefix 210 1 = 1 := by decide
  simpa only [squarefreeCount, Nat.floor_one, ← squarefreePrefix_eq_card, Nat.cast_one] using
    congrArg (fun n : ℕ => (n : ℝ)) h

/-- No smaller coefficient works: the envelope is attained at X=1. -/
theorem squarefreeCount_210_error_constant_iff (κ : ℝ) :
    (∀ X : ℝ, 1 ≤ X → |squarefreeCount 210 X - squarefreeDensity 210 * X| ≤
      κ * Real.sqrt X) ↔ 1 - squarefreeDensity 210 ≤ κ := by
  constructor
  · intro h
    have h1 := h 1 (by norm_num)
    rw [squarefreeCount_210_one, mul_one, Real.sqrt_one, mul_one,
      abs_of_nonneg (by linarith [squarefreeDensity_210_bounds.2])] at h1
    exact h1
  · intro h X hX
    exact (squarefreeCount_210_error_optimal hX).trans
      (mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg X))

/-- A convenient rational upper enclosure, proved from Mathlib's π bounds. -/
theorem squarefree_210_kappa_lt :
    1 - squarefreeDensity 210 < (19459 / 25000 : ℝ) := by
  have hp0 := Real.pi_pos
  have hpi := Real.pi_lt_d6
  have hA : (5541 / 25000 : ℝ) < squarefreeDensity 210 := by
    rw [squarefreeDensity_210]
    apply (lt_div_iff₀ (by positivity : 0 < 16 * Real.pi ^ 2)).mpr
    nlinarith
  linarith

theorem squarefreeCount_210_error_rational {X : ℝ} (hX : 1 ≤ X) :
    |squarefreeCount 210 X - squarefreeDensity 210 * X| ≤
      (19459 / 25000 : ℝ) * Real.sqrt X :=
  (squarefreeCount_210_error_optimal hX).trans
    (mul_le_mul_of_nonneg_right squarefree_210_kappa_lt.le (Real.sqrt_nonneg X))

/-- The optimal squarefree coefficient now feeds the global upsilon envelope.
Only the numerical upper enclosure of the Euler product remains for KΥ. -/
theorem upsilonSum_210_error_optimal_squarefree {W : ℝ} (hW : 0 ≤ W) :
    |upsilonSum 210 W - upsilonDensity 210 * W| ≤
      (1 - squarefreeDensity 210) * Real.sqrt W * convolutionHalfMass 210 := by
  have h := upsilonSum_error_bound_density (by norm_num : 210 ≠ 0)
    (fun _ hX => squarefreeCount_210_error_optimal hX) hW
  rw [max_eq_left (by linarith [squarefreeDensity_210_bounds.2])] at h
  exact h

end BrunTitchmarsh
