import JacobsthalFormal.PrimeWeightedTailConstantsV215
import JacobsthalFormal.MertensInfiniteCorrectionV224

/-! The convergent higher-prime-power correction for the weighted Mertens
constant. The definition does not assert a pointwise prime-sum asymptotic. -/
set_option autoImplicit false
namespace JacobsthalFormal
open Filter Set
open scoped BigOperators Topology
noncomputable section

def mertensWeightedCorrection (p : ℕ) : ℝ :=
  if p.Prime then Real.log (p:ℝ)/((p:ℝ)*((p:ℝ)-1)) else 0

theorem mertensWeightedCorrection_nonneg (p : ℕ) : 0 ≤ mertensWeightedCorrection p := by
  unfold mertensWeightedCorrection
  split_ifs with hp
  · have hp1 : (1:ℝ) < p := by exact_mod_cast hp.one_lt
    exact div_nonneg (Real.log_nonneg hp1.le)
      (mul_nonneg (by linarith) (by linarith))
  · exact le_rfl

theorem mertensWeightedCorrection_prefix (n : ℕ) :
    (∑ p ∈ Finset.range (n+1), mertensWeightedCorrection p) = primePowerCorrection n := by
  simp only [mertensWeightedCorrection, primePowerCorrection, Finset.sum_filter]

theorem mertensWeightedCorrection_summable : Summable mertensWeightedCorrection := by
  apply summable_of_sum_range_le mertensWeightedCorrection_nonneg
    (c := primePowerCorrection 47 + primePowerTailPotential 47)
  intro n
  have h := primePowerCorrection_uniform (by norm_num : 1 ≤ 47) n
  rw [← mertensWeightedCorrection_prefix] at h
  exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ n))
    (fun p _ _ => mertensWeightedCorrection_nonneg p)).trans h

/-- An infinite-series definition of the classical weighted Mertens constant.
Its identification with an unsmoothed limit is a separate theorem. -/
def mertensWeightedConstant : ℝ :=
  -Real.eulerMascheroniConstant - ∑' p : ℕ, mertensWeightedCorrection p

/-- Every finite prefix gives a rigorous enclosure of the entire correction. -/
theorem mertensWeightedCorrection_tsum_bounds {m : ℕ} (hm : 1 ≤ m) :
    primePowerCorrection m ≤ ∑' p : ℕ, mertensWeightedCorrection p ∧
    (∑' p : ℕ, mertensWeightedCorrection p) ≤
      primePowerCorrection m+primePowerTailPotential m := by
  constructor
  · rw [← mertensWeightedCorrection_prefix]
    exact sum_le_tsum _ (fun p _ => mertensWeightedCorrection_nonneg p)
      mertensWeightedCorrection_summable
  · apply Real.tsum_le_of_sum_range_le mertensWeightedCorrection_nonneg
    intro n
    have h := primePowerCorrection_uniform hm n
    rw [← mertensWeightedCorrection_prefix] at h
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ n))
      (fun p _ _ => mertensWeightedCorrection_nonneg p)).trans h

theorem mertensWeightedCorrection_tail_bounds {m : ℕ} (hm : 1 ≤ m) :
    0 ≤ (∑' p : ℕ, mertensWeightedCorrection p)-primePowerCorrection m ∧
    (∑' p : ℕ, mertensWeightedCorrection p)-primePowerCorrection m ≤
      primePowerTailPotential m := by
  have h := mertensWeightedCorrection_tsum_bounds hm
  constructor <;> linarith [h.1,h.2]

/-- Reuses the existing prime certificate through 47; no table is extended. -/
theorem mertensWeightedCorrection_tsum_upper :
    (∑' p : ℕ, mertensWeightedCorrection p) ≤ (847/1000:ℝ) := by
  have h := (mertensWeightedCorrection_tsum_bounds (by norm_num : 1 ≤ 47)).2
  have hQ := primePowerCorrection47_upper
  have hF := primePowerTailPotential47_upper
  linarith

theorem mertensWeightedConstant_enclosure {m : ℕ} (hm : 1 ≤ m) :
    -Real.eulerMascheroniConstant-primePowerCorrection m-primePowerTailPotential m ≤
      mertensWeightedConstant ∧
    mertensWeightedConstant ≤ -Real.eulerMascheroniConstant-primePowerCorrection m := by
  have h := mertensWeightedCorrection_tsum_bounds hm
  dsimp [mertensWeightedConstant]
  constructor <;> linarith [h.1,h.2]

/-- Each correction term is exactly the sum over the higher powers of its prime. -/
theorem mertensWeightedCorrection_prime_powers {p : ℕ} (hp : p.Prime) :
    (∑' k : ℕ, Real.log (p:ℝ)*(1/(p:ℝ))^(k+2)) = mertensWeightedCorrection p := by
  have hp1 : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have hp0 : (p:ℝ) ≠ 0 := by linarith
  have hpm : (p:ℝ)-1 ≠ 0 := by linarith
  have hlt : 1/(p:ℝ) < 1 := (div_lt_one (by linarith)).mpr hp1
  simp_rw [pow_add]
  rw [tsum_mul_left, tsum_mul_right,
    tsum_geometric_of_lt_one (by positivity) hlt]
  simp only [mertensWeightedCorrection, if_pos hp]
  field_simp
  <;> ring

end
end JacobsthalFormal
