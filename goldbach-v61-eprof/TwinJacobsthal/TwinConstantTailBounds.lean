import TwinJacobsthal.TwinConstantPartialProducts

open scoped BigOperators
open Filter Topology
namespace TwinJacobsthal
noncomputable section

/-- Exact telescoping for the product over all consecutive integers. -/
theorem twinLocalFactor_prod_range {x : ℝ} (hx : 3≤x) (k : ℕ) :
    (∏ i ∈ Finset.range k, twinLocalFactor (x+(i:ℝ))) =
      ((x-2)/(x-1))*((x+(k:ℝ)-1)/(x+(k:ℝ)-2)) := by
  have h1 : x-1≠0 := by linarith
  have h2 : x-2≠0 := by linarith
  induction k with
  | zero =>
    simp only [Finset.range_zero, Finset.prod_empty, Nat.cast_zero, add_zero]
    field_simp
  | succ k ih =>
    have hk : (0:ℝ)≤k := Nat.cast_nonneg k
    have hk1 : x+(k:ℝ)-1≠0 := by linarith
    have hk2 : x+(k:ℝ)-2≠0 := by linarith
    rw [Finset.prod_range_succ, ih, twinLocalFactor_eq_ratio (by linarith)]
    simp only [Nat.cast_add, Nat.cast_one]
    rw [show x+((k:ℝ)+1)-1=x+(k:ℝ) by ring,
      show x+((k:ℝ)+1)-2=x+(k:ℝ)-1 by ring]
    field_simp [h1, hk1, hk2]
    ring

theorem twinLocalFactor_prod_range_lower {x : ℝ} (hx : 3≤x) (k : ℕ) :
    (x-2)/(x-1)≤∏ i ∈ Finset.range k, twinLocalFactor (x+(i:ℝ)) := by
  rw [twinLocalFactor_prod_range hx]
  have hk : (0:ℝ)≤k := Nat.cast_nonneg k
  have hden : 0<x+(k:ℝ)-2 := by linarith
  have hratio : 1≤(x+(k:ℝ)-1)/(x+(k:ℝ)-2) := (one_le_div hden).mpr (by linarith)
  have hbase : 0≤(x-2)/(x-1) := div_nonneg (by linarith) (by linarith)
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hratio hbase

theorem twinPrimePartialProduct_tail_lower {N : ℕ} (hN : 3≤N) (k : ℕ) :
    twinPrimePartialProduct N*((N:ℝ)-2)/((N:ℝ)-1)≤twinPrimePartialProduct (N+k) := by
  rw [twinPrimePartialProduct_add, mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (twinPrimePartialProduct_pos N).le
  apply (twinLocalFactor_prod_range_lower (by exact_mod_cast hN) k).trans
  apply Finset.prod_le_prod
  · intro i hi
    apply (twinLocalFactor_pos _).le
    have hNr : (3:ℝ)≤N := by exact_mod_cast hN
    have hir : (0:ℝ) ≤ i := Nat.cast_nonneg i
    linarith
  · intro i hi
    simpa only [Nat.cast_add] using twinLocalFactor_le_primeFactor (N+i)

/-- A rational enclosure for the infinite product from any finite cutoff. -/
theorem twinPrimeConstant_partial_bounds {N : ℕ} (hN : 3≤N) :
    twinPrimePartialProduct N*((N:ℝ)-2)/((N:ℝ)-1)≤twinPrimeConstant ∧
      twinPrimeConstant≤twinPrimePartialProduct N := by
  constructor
  · apply ge_of_tendsto twinPrimePartialProduct_tendsto
    filter_upwards [eventually_ge_atTop N] with M hM
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hM
    exact twinPrimePartialProduct_tail_lower hN k
  · apply le_of_tendsto twinPrimePartialProduct_tendsto
    filter_upwards [eventually_ge_atTop N] with M hM
    exact twinPrimePartialProduct_antitone hM

theorem twinPrimeConstant_partial_error {N : ℕ} (hN : 3≤N) :
    0≤twinPrimePartialProduct N-twinPrimeConstant ∧
      twinPrimePartialProduct N-twinPrimeConstant≤twinPrimePartialProduct N/((N:ℝ)-1) := by
  have h := twinPrimeConstant_partial_bounds hN
  have hNr : (3:ℝ)≤N := by exact_mod_cast hN
  have hden : (N:ℝ)-1≠0 := by linarith
  constructor
  · linarith [h.2]
  · have he : twinPrimePartialProduct N*((N:ℝ)-2)/((N:ℝ)-1)=
        twinPrimePartialProduct N-twinPrimePartialProduct N/((N:ℝ)-1) := by
      field_simp
      ring
    rw [he] at h
    linarith [h.1]

end
end TwinJacobsthal
