import Mathlib.Data.Rat.BigOperators
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open Classical

namespace SharpBounds

/-- Airtight Mathlib-bound spec: Murata's constant `C_M = ∏_p (1 + 1/(p - 1)²)` lies in
    a certified rational interval `[lo, hi]` (`lo, hi : ℚ`) of width `(hi : ℝ) - (lo : ℝ) ≤ W`. -/
def B21MurataConstWidthBound (W : ℝ) : Prop :=
  ∃ (C_M : ℝ) (lo hi : ℚ),
    Filter.Tendsto
      (fun N : ℕ => ∏ p ∈ (Finset.Icc 2 N).filter Nat.Prime, (1 + (((p : ℝ) - 1) ^ 2)⁻¹))
      Filter.atTop (nhds C_M) ∧
    (lo : ℝ) ≤ C_M ∧ C_M ≤ (hi : ℝ) ∧ (hi : ℝ) - (lo : ℝ) ≤ W

end SharpBounds

namespace SharpBounds
private noncomputable def P (n:ℕ) : ℝ :=
  ∏ p ∈ (Finset.Icc 2 n).filter Nat.Prime, (1+(((p:ℝ)-1)^2)⁻¹)
private noncomputable def E (n:ℕ) : ℝ := ((n:ℝ)/((n:ℝ)-1))*P n
private theorem P_nonneg (n:ℕ) : 0 ≤ P n := by
  apply Finset.prod_nonneg
  intro i _
  positivity
private theorem step (n:ℕ) (hn:1≤n) :
    P (n+1) = P n * (if (n+1).Prime then 1+((n:ℝ)^2)⁻¹ else 1) := by
  simp only [P,Finset.prod_filter,Finset.prod_Icc_succ_top (by omega : 2 ≤ n+1),Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
private theorem monoP : Monotone P := by
  apply monotone_nat_of_le_succ
  intro n
  by_cases h : n=0
  · subst n; norm_num [P]
  · rw [step n (by omega)]
    apply le_mul_of_one_le_right (P_nonneg n)
    split_ifs
    · exact le_add_of_nonneg_right (by positivity)
    · exact le_rfl

private theorem antiE (n:ℕ) (hn:2≤n) : E (n+1) ≤ E n := by
  have x : (1:ℝ) < n := by exact_mod_cast (show 1<n by omega)
  have hn' : 0 < (n:ℝ) := zero_lt_one.trans x
  have rat (t:ℝ) (ht:1<t) : ((t+1)/t)*(1+(t^2)⁻¹) ≤ t/(t-1) := by
    have h₀ : 0<t := by linarith
    have h₁ : 0<t-1 := by linarith
    field_simp
    nlinarith
  unfold E
  rw [step n (by omega)]
  push_cast
  rw [add_sub_cancel_right]
  have h : (if (n+1).Prime then 1+((n:ℝ)^2)⁻¹ else 1) ≤ 1+((n:ℝ)^2)⁻¹ := by
    split_ifs
    · exact le_rfl
    · exact le_add_of_nonneg_right (by positivity)
  calc
    _ ≤ (((n:ℝ)+1)/n) * (P n * (1+((n:ℝ)^2)⁻¹)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (P_nonneg n)) (by positivity)
    _ = _ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (rat _ x) (P_nonneg n)

private theorem majorant (m:ℕ) (hm:2≤m) (n:ℕ) : P n ≤ E m := by
  have hPE (k:ℕ) (hk:2≤k) : P k ≤ E k := by
    have ht : (1:ℝ)<k := by exact_mod_cast (show 1<k by omega)
    apply le_mul_of_one_le_left (P_nonneg k)
    apply (le_div_iff₀ (by linarith : 0 < (k:ℝ)-1)).2
    linarith
  by_cases hnm : n≤m
  · exact (monoP hnm).trans (hPE m hm)
  · have hmn : m≤n := by omega
    apply (hPE n (by omega)).trans
    clear hnm
    induction n, hmn using Nat.le_induction with
    | base => exact le_rfl
    | succ n hn ih => exact (antiE n (by omega)).trans ih

private def rationalProduct (n:ℕ) : ℚ :=
  ∏ p ∈ (Finset.Icc 2 n).filter Nat.Prime, (1+(((p:ℚ)-1)^2)⁻¹)
private theorem cast_product (n:ℕ) : (rationalProduct n : ℝ) = P n := by
  unfold rationalProduct P
  rw [Rat.cast_prod]
  push_cast
  rfl

theorem target_bound : B21MurataConstWidthBound (1/10000000000) := by
  have h₂ : E 2 = 4 := by norm_num [E,P,Nat.prime_two,Finset.Icc_self,Finset.prod_filter]
  have hb : BddAbove (Set.range P) := ⟨E 2,fun _ ⟨n,hn⟩ => hn ▸ majorant 2 (by decide) n⟩
  let M : ℕ := 100000000001
  have hm : 2≤M := by decide
  let Q : ℚ := rationalProduct M
  have hc : (Q:ℝ) = P M := cast_product M
  have hq : (Q:ℝ) ≤ 4 := hc ▸ (h₂ ▸ majorant 2 (by decide) M)
  have hl := le_ciSup hb M
  have hu := ciSup_le (majorant M hm)
  change (⨆ n, P n) ≤ ((M:ℝ)/((M:ℝ)-1))*P M at hu
  rw [← hc] at hl hu
  clear hc
  clear_value Q
  refine ⟨⨆ n, P n,Q, Q*(100000000001/100000000000),tendsto_atTop_ciSup monoP hb,hl,?_,?_⟩
  · push_cast
    norm_num [M] at hu
    linarith only [hu]
  · push_cast
    linarith only [hq]
end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
