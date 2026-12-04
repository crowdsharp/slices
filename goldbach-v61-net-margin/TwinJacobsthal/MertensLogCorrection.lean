import TwinJacobsthal.MertensElementaryBound

open scoped BigOperators
open Filter Topology
namespace TwinJacobsthal
noncomputable section

def primeReciprocalTerm (n : ℕ) : ℝ := if n.Prime then 1/(n:ℝ) else 0
def primeReciprocalPartial (N : ℕ) : ℝ := ∑ n ∈ Finset.range N, primeReciprocalTerm n
/-- Strict cutoff, agreeing with the product convention p<z. -/
def primeReciprocalSum (z : ℝ) : ℝ := primeReciprocalPartial ⌈z⌉₊

def mertensLogCorrectionTerm (n : ℕ) : ℝ :=
  if n.Prime then -Real.log (1-1/(n:ℝ))-1/(n:ℝ) else 0
def mertensLogCorrectionPartial (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.range N, mertensLogCorrectionTerm n
def mertensLogCorrectionConstant : ℝ := ∑' n : ℕ, mertensLogCorrectionTerm n

theorem primeReciprocalSum_eq_sum_primes (z : ℝ) :
    primeReciprocalSum z = ∑ p ∈ (⌈z⌉₊).primesBelow, 1/(p:ℝ) := by
  simp [primeReciprocalSum, primeReciprocalPartial, primeReciprocalTerm,
    Nat.primesBelow, Finset.sum_filter]

theorem mertens_local_log_correction_bounds {x : ℝ} (hx : 1 < x) :
    0 ≤ -Real.log (1-1/x)-1/x ∧
      -Real.log (1-1/x)-1/x ≤ 1/(x-1)-1/x := by
  have hx0 : 0 < x := by linarith
  have ht : 0 < 1-1/x := sub_pos.mpr ((div_lt_one hx0).mpr hx)
  have hl := Real.log_le_sub_one_of_pos ht
  have hu := Real.one_sub_inv_le_log_of_pos ht
  have he : (1-1/x)⁻¹-1 = 1/(x-1) := by
    have hx1 : x-1 ≠ 0 := by linarith
    field_simp [hx0.ne', hx1]
  constructor
  · linarith
  · linarith

theorem mertensLogCorrectionTerm_nonneg (n : ℕ) : 0 ≤ mertensLogCorrectionTerm n := by
  unfold mertensLogCorrectionTerm
  split_ifs with hp
  · exact (mertens_local_log_correction_bounds (by exact_mod_cast hp.one_lt)).1
  · rfl

theorem mertensLogCorrectionTerm_le {n : ℕ} (hn : 2 ≤ n) :
    mertensLogCorrectionTerm n ≤ 1/((n:ℝ)-1)-1/(n:ℝ) := by
  have hnr : (2:ℝ) ≤ n := by exact_mod_cast hn
  unfold mertensLogCorrectionTerm
  split_ifs with hp
  · exact (mertens_local_log_correction_bounds (by linarith)).2
  · have hh := one_div_le_one_div_of_le (by linarith : (0:ℝ) < (n:ℝ)-1)
      (by linarith : (n:ℝ)-1 ≤ n)
    linarith

theorem mertensLogCorrectionPartial_add (N k : ℕ) :
    mertensLogCorrectionPartial (N+k) = mertensLogCorrectionPartial N+
      ∑ i ∈ Finset.range k, mertensLogCorrectionTerm (N+i) :=
  Finset.sum_range_add _ _ _

/-- A telescoping majorant controls every finite tail without a prime-density estimate. -/
theorem mertensLogCorrection_finite_tail {N : ℕ} (hN : 2 ≤ N) (k : ℕ) :
    (∑ i ∈ Finset.range k, mertensLogCorrectionTerm (N+i)) ≤
      1/((N:ℝ)-1)-1/((N:ℝ)+k-1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have h := mertensLogCorrectionTerm_le (n:=N+k) (by omega)
    simp only [Nat.cast_add, Nat.cast_one] at h ⊢
    rw [show (N:ℝ)+((k:ℝ)+1)-1=(N:ℝ)+k by ring]
    linarith

theorem mertensLogCorrectionPartial_bounds (N : ℕ) :
    0 ≤ mertensLogCorrectionPartial N ∧ mertensLogCorrectionPartial N ≤ 1 := by
  constructor
  · exact Finset.sum_nonneg (fun n _ => mertensLogCorrectionTerm_nonneg n)
  · by_cases hN : 2 ≤ N
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hN
      rw [mertensLogCorrectionPartial_add]
      have hz : mertensLogCorrectionPartial 2 = 0 := by
        norm_num [mertensLogCorrectionPartial, Finset.sum_range_succ, mertensLogCorrectionTerm]
      rw [hz, zero_add]
      have h := mertensLogCorrection_finite_tail (N:=2) (by decide) k
      norm_num only [Nat.cast_ofNat] at h
      have hp : 0 ≤ ((2:ℝ)+k-1)⁻¹ := inv_nonneg.mpr (by have hk : (0:ℝ) ≤ k := Nat.cast_nonneg k; linarith)
      norm_num at h
      linarith
    · have h : N=0 ∨ N=1 := by omega
      rcases h with rfl | rfl <;>
        norm_num [mertensLogCorrectionPartial, Finset.sum_range_succ, mertensLogCorrectionTerm]

theorem mertensLogCorrectionTerm_summable : Summable mertensLogCorrectionTerm :=
  summable_of_sum_range_le mertensLogCorrectionTerm_nonneg
    (fun N => (mertensLogCorrectionPartial_bounds N).2)

theorem mertensLogCorrectionPartial_tendsto :
    Tendsto mertensLogCorrectionPartial atTop (𝓝 mertensLogCorrectionConstant) :=
  mertensLogCorrectionTerm_summable.hasSum.tendsto_sum_nat

theorem mertensLogCorrectionConstant_bounds :
    0 ≤ mertensLogCorrectionConstant ∧ mertensLogCorrectionConstant ≤ 1 := by
  constructor
  · exact tsum_nonneg mertensLogCorrectionTerm_nonneg
  · exact le_of_tendsto mertensLogCorrectionPartial_tendsto
      (Filter.Eventually.of_forall (fun N => (mertensLogCorrectionPartial_bounds N).2))

theorem mertensLogCorrectionPartial_le_constant (N : ℕ) :
    mertensLogCorrectionPartial N ≤ mertensLogCorrectionConstant :=
  mertensLogCorrectionTerm_summable.sum_le_tsum (Finset.range N)
    (fun n _ => mertensLogCorrectionTerm_nonneg n)

/-- The full infinite correction is enclosed by any finite cutoff and a rational tail. -/
theorem mertensLogCorrectionConstant_tail {N : ℕ} (hN : 2 ≤ N) :
    0 ≤ mertensLogCorrectionConstant-mertensLogCorrectionPartial N ∧
      mertensLogCorrectionConstant-mertensLogCorrectionPartial N ≤ 1/((N:ℝ)-1) := by
  refine ⟨sub_nonneg.mpr (mertensLogCorrectionPartial_le_constant N), ?_⟩
  have h : mertensLogCorrectionConstant ≤ mertensLogCorrectionPartial N+1/((N:ℝ)-1) := by
    apply le_of_tendsto mertensLogCorrectionPartial_tendsto
    filter_upwards [eventually_ge_atTop N] with M hM
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hM
    rw [mertensLogCorrectionPartial_add]
    have ht := mertensLogCorrection_finite_tail hN k
    have hn : (2:ℝ) ≤ N := by exact_mod_cast hN
    have hp : 0 ≤ 1/((N:ℝ)+k-1) := one_div_nonneg.mpr (by have hk : (0:ℝ) ≤ k := Nat.cast_nonneg k; linarith)
    linarith
  linarith

theorem mertensLogCorrection_real_tail {z : ℝ} (hz : 1 < z) :
    0 ≤ mertensLogCorrectionConstant-mertensLogCorrectionPartial ⌈z⌉₊ ∧
      mertensLogCorrectionConstant-mertensLogCorrectionPartial ⌈z⌉₊ ≤ 1/(z-1) := by
  have hn : 2 ≤ ⌈z⌉₊ := by have : (1:ℕ) < ⌈z⌉₊ := Nat.lt_ceil.mpr (by simpa using hz); omega
  have h := mertensLogCorrectionConstant_tail hn
  exact ⟨h.1,h.2.trans (one_div_le_one_div_of_le (by linarith) (by linarith [Nat.le_ceil z]))⟩

theorem log_mertensFactorNat (n : ℕ) :
    Real.log (mertensFactorNat n) = -primeReciprocalTerm n-mertensLogCorrectionTerm n := by
  by_cases hp : n.Prime
  · simp only [mertensFactorNat, primeReciprocalTerm, mertensLogCorrectionTerm, if_pos hp]
    ring
  · simp [mertensFactorNat, primeReciprocalTerm, mertensLogCorrectionTerm, hp]

theorem log_mertensPartialProduct (N : ℕ) :
    Real.log (mertensPartialProduct N) = -primeReciprocalPartial N-mertensLogCorrectionPartial N := by
  rw [mertensPartialProduct, Real.log_prod _ _ (fun n _ => (mertensFactorNat_pos n).ne')]
  simp only [log_mertensFactorNat, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
    primeReciprocalPartial, mertensLogCorrectionPartial]

theorem log_mertensProduct (z : ℝ) :
    Real.log (mertensProduct z) = -primeReciprocalSum z-mertensLogCorrectionPartial ⌈z⌉₊ :=
  log_mertensPartialProduct ⌈z⌉₊

end
end TwinJacobsthal
