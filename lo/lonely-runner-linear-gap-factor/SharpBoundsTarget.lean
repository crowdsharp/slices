import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open scoped Classical

namespace SharpBounds

/-- Open-Problem Frontier Constant — Wills–Cusick Lonely Runner Linear Gap Numerator (gap >= C / (k + 1)) (`lonely-runner-linear-gap-factor`):
    Universal numerator C such that any k distinct positive integer speeds have a time t > 0 with distance >= C / (k + 1) from Z. -/
def LonelyRunnerLinearGapFactorBound (C : ℝ) : Prop :=
  ∀ (k : ℕ) (v : Fin k → ℕ),
    1 ≤ k →
    (∀ j : Fin k, 1 ≤ v j) →
    Function.Injective v →
    ∃ t : ℝ, 0 < t ∧ ∀ (j : Fin k) (m : ℤ), C / ((k : ℝ) + 1) ≤ |t * (v j : ℝ) - (m : ℝ)|

end SharpBounds

namespace SharpBounds

private theorem fractionGap (p k A : ℕ) (hp : 0<p) (q : ℕ) (hq : q=p/(2*(k+1)))
    (lo : q < A%p) (hi : q < p-A%p) (m : ℤ) :
    (1/2:ℝ)/((k:ℝ)+1) ≤ |(A:ℝ)/p-m| := by
  have hstep (r : ℕ) (h : q<r) : (1/2:ℝ)/((k:ℝ)+1) ≤ (r:ℝ)/p := by
    have hn : p < r*(2*(k+1)) := (Nat.div_lt_iff_lt_mul (by omega)).mp (hq ▸ h)
    have hr : (p:ℝ) < (r:ℝ)*(2*((k:ℝ)+1)) := by exact_mod_cast hn
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have decN := Nat.mod_add_div A p
  have hd : (A%p:ℕ) + (p:ℝ)*(A/p:ℕ) = (A:ℝ) := by exact_mod_cast decN
  have pp : 0 < (p:ℝ) := by exact_mod_cast hp
  by_cases hm : m ≤ (A/p:ℕ)
  · have hmr : (m:ℝ) ≤ (A/p:ℕ) := by simpa only [Int.cast_natCast] using (Int.cast_le (R:=ℝ)).mpr hm
    refine (hstep _ lo).trans ((le_abs_self _).trans' ?_)
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left hmr pp.le]
  · have hmr : (A/p:ℕ)+(1:ℝ) ≤ (m:ℝ) := by
      simpa only [Int.cast_add,Int.cast_natCast,Int.cast_one] using
        (Int.cast_le (R:=ℝ)).mpr (show (A/p:ℕ)+(1:ℤ) ≤ m by omega)
    refine (hstep _ hi).trans ((neg_le_abs _).trans' ?_)
    rw [Nat.cast_sub (Nat.mod_lt A hp).le,neg_sub,le_sub_iff_add_le,← add_div,div_le_iff₀ pp]
    nlinarith [mul_le_mul_of_nonneg_left hmr pp.le]

theorem target_bound : LonelyRunnerLinearGapFactorBound (1/2) := by
  classical
  intro k v hk hv _
  let T := (∑ i,v i) + 4*(k+1)^2+1
  obtain ⟨p,hp,hprime⟩ := Nat.exists_infinite_primes T
  haveI : Fact p.Prime := ⟨hprime⟩
  have ppos := hprime.pos
  have large : 4*(k+1)^2 < p := by dsimp [T] at hp; omega
  have vel (j : Fin k) : (v j : ZMod p) ≠ 0 := by
    have hsum := Finset.single_le_sum (s:=Finset.univ) (f:=v) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    have hlt : v j < p := by dsimp [T] at hp; omega
    intro he
    exact (not_le_of_gt hlt) (Nat.le_of_dvd (hv j) ((ZMod.natCast_eq_zero_iff ..).mp he))
  let q := p / (2*(k+1))
  let low := Finset.range (q+1)
  let high := Finset.Ico (p-q) p
  let bad (j : Fin k) := (low ∪ high).image (fun r : ℕ => (r : ZMod p)/(v j))
  have hq : q*(2*(k+1)) ≤ p := Nat.div_mul_le_self .. 
  have hcard (j : Fin k) : (bad j).card ≤ 2*q+1 := by
    apply Finset.card_image_le.trans
    apply (Finset.card_union_le _ _).trans
    simp [low,high,Nat.card_Ico]; omega
  have ht : (Finset.univ.biUnion bad).card < p := by
    have hsum := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => hcard j)
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id] at hsum
    have hh : k < 2*q := by
      have he := Nat.lt_mul_div_succ p (by omega : 0<2*(k+1))
      change p < 2*(k+1)*(q+1) at he
      by_contra! hh
      nlinarith [Nat.mul_le_mul_left (k+1) hh]
    exact (Finset.card_biUnion_le.trans hsum).trans_lt (by nlinarith)
  obtain ⟨a,_,ha⟩ := Finset.exists_mem_notMem_of_card_lt_card (t:=Finset.univ) (by simpa using ht : (Finset.univ.biUnion bad).card < (Finset.univ : Finset (ZMod p)).card)
  let M := a.val+p
  refine ⟨(M:ℝ)/p,by dsimp [M]; positivity,?_⟩
  intro j m
  let A := M*v j
  have ae : ((A%p:ℕ) : ZMod p) / v j = a := by
    have ar : ((A%p:ℕ):ZMod p) = (A:ZMod p) := by simp
    rw [ar]; simp [A,M,Nat.cast_mul,ZMod.natCast_zmod_val,vel j]
  have avoid : A%p ∉ low ∪ high := by
    intro hin
    exact ha (Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,Finset.mem_image.mpr ⟨A%p,hin,ae⟩⟩)
  have lo : q < A%p := by
    by_contra! le
    exact avoid (Finset.mem_union_left _ (Finset.mem_range.mpr (by omega)))
  have hi : q < p-A%p := by
    have hr := Nat.mod_lt A ppos
    by_contra! le
    exact avoid (Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨by omega,hr⟩))
  convert fractionGap p k A ppos q rfl lo hi m using 2
  dsimp [A]
  push_cast
  ring

end SharpBounds

#print axioms SharpBounds.target_bound
