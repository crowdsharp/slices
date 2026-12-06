import JacobsthalFormal.MertensDirichletCorrectionV224
import Mathlib.NumberTheory.EulerProduct.Basic

/-! An exact logarithmic Euler-product identity for real s>1. The prime sum
and the correction series are proved summable before their limits are used. -/
set_option autoImplicit false
namespace JacobsthalFormal
open Filter Set
open scoped BigOperators Topology
noncomputable section

/-- The real zeta series; only its convergent domain s>1 is used below. -/
def mertensDirichletZeta (s : ℝ) : ℝ := ∑' n : ℕ, (n : ℝ)^(-s)

/-- The absolutely convergent prime Dirichlet sum for s>1. -/
def mertensPrimeDirichletSum (s : ℝ) : ℝ := ∑' p, mertensPrimeDirichletTerm s p

def mertensDirichletEulerPrefix (s : ℝ) (N : ℕ) : ℝ :=
  ∏ p ∈ Finset.range N, if p.Prime then (1-(p:ℝ)^(-s))⁻¹ else 1

theorem mertensDirichletZeta_pos {s : ℝ} (hs : 1 < s) : 0 < mertensDirichletZeta s := by
  apply (Real.summable_nat_rpow.mpr (show -s < -1 by linarith)).tsum_pos
    (fun n => Real.rpow_nonneg (Nat.cast_nonneg _) _) (i := 1)
  simp

/-- Removing the zero term gives the conventional positive-integer zeta series. -/
theorem mertensDirichletZeta_shift {s : ℝ} (hs : 1 < s) :
    mertensDirichletZeta s = ∑' n : ℕ, 1/(n+1:ℝ)^s := by
  unfold mertensDirichletZeta
  have hsum := (Real.summable_nat_rpow.mpr (show -s < -1 by linarith)).sum_add_tsum_nat_add 1
  rw [Finset.sum_range_one] at hsum
  rw [← hsum]
  simp only [Nat.cast_zero, Real.zero_rpow (show -s ≠ 0 by linarith), zero_add]
  apply tsum_congr
  intro n
  rw [Nat.cast_add, Nat.cast_one, Real.rpow_neg (by positivity), one_div]

private theorem factor_pos {s : ℝ} (hs : 1 ≤ s) (p : ℕ) :
    0 < (if p.Prime then (1-(p:ℝ)^(-s))⁻¹ else 1) := by
  split_ifs with hp
  · have h := mertens_prime_rpow_bounds hs hp
    exact inv_pos.mpr (by linarith)
  · norm_num

theorem mertensDirichletEulerPrefix_pos {s : ℝ} (hs : 1 ≤ s) (N : ℕ) :
    0 < mertensDirichletEulerPrefix s N :=
  Finset.prod_pos (fun p _ => factor_pos hs p)

theorem mertensDirichletEulerPrefix_log {s : ℝ} (hs : 1 ≤ s) (N : ℕ) :
    Real.log (mertensDirichletEulerPrefix s N) =
      (∑ p ∈ Finset.range N, mertensPrimeDirichletTerm s p) +
      ∑ p ∈ Finset.range N, mertensDirichletCorrection s p := by
  unfold mertensDirichletEulerPrefix
  rw [Real.log_prod (fun p _ => (factor_pos hs p).ne'), ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  unfold mertensPrimeDirichletTerm mertensDirichletCorrection
  split_ifs <;> simp [Real.log_inv]

/-- The finite prime products converge to the actual real zeta series. -/
theorem mertensDirichletEulerPrefix_tendsto {s : ℝ} (hs : 1 < s) :
    Tendsto (mertensDirichletEulerPrefix s) atTop (𝓝 (mertensDirichletZeta s)) := by
  let f : ℕ →*₀ ℝ := {
    toFun := fun n => (n:ℝ)^(-s)
    map_zero' := by simpa using Real.zero_rpow (show -s ≠ 0 by linarith)
    map_one' := by simp
    map_mul' := fun m n => by
      simp only [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n)] }
  have hsum : Summable (fun n => ‖f n‖) :=
    (Real.summable_nat_rpow.mpr (show -s < -1 by linarith)).norm
  have h := EulerProduct.eulerProduct_completely_multiplicative hsum
  apply h.congr'
  filter_upwards with N
  simp only [mertensDirichletEulerPrefix, Nat.primesBelow, Finset.prod_filter]
  rfl

/-- Exact identity for the convergent prime sum and nonlinear correction. -/
theorem mertensDirichletZeta_log {s : ℝ} (hs : 1 < s) :
    Real.log (mertensDirichletZeta s) = mertensPrimeDirichletSum s +
      ∑' p, mertensDirichletCorrection s p := by
  have hlog := (Real.continuousAt_log (mertensDirichletZeta_pos hs).ne').tendsto.comp
    (mertensDirichletEulerPrefix_tendsto hs)
  have hsum := (mertensPrimeDirichletTerm_summable hs).hasSum.tendsto_sum_nat.add
    (mertensDirichletCorrection_summable hs.le).hasSum.tendsto_sum_nat
  apply tendsto_nhds_unique hlog
  exact hsum.congr' (Eventually.of_forall (fun N =>
    (mertensDirichletEulerPrefix_log hs.le N).symm))

end
end JacobsthalFormal
