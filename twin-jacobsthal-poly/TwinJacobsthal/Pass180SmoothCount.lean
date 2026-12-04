import TwinJacobsthal.Pass180EulerLocal
import Mathlib.NumberTheory.EulerProduct.Basic

open scoped BigOperators
namespace TwinJacobsthal.Pass180

theorem prime_neg_rpow_lt_one {p : ℕ} (hp : p.Prime) {s : ℝ} (hs : 0 < s) :
    (p : ℝ) ^ (-s) < 1 := by
  have hpR : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  exact Real.rpow_lt_one_of_one_lt_of_neg hpR (neg_neg_of_pos hs)

theorem smooth_rpow_hasSum (y : ℕ) {s : ℝ} (hs : 0 < s) :
    HasSum (fun m : y.smoothNumbers => (m.val : ℝ) ^ (-s))
      (∏ p ∈ y.primesBelow, (1 - (p : ℝ) ^ (-s))⁻¹) := by
  have hpow (p k : ℕ) : ((p ^ k : ℕ) : ℝ) ^ (-s) = ((p : ℝ) ^ (-s)) ^ k := by
    rw [Nat.cast_pow, ← Real.rpow_natCast_mul (Nat.cast_nonneg _),
      ← Real.rpow_mul_natCast (Nat.cast_nonneg _), mul_comm]
  have hgeom {p : ℕ} (hp : p.Prime) :
      HasSum (fun k : ℕ => ((p ^ k : ℕ) : ℝ) ^ (-s)) (1 - (p : ℝ) ^ (-s))⁻¹ := by
    simpa only [hpow] using
      hasSum_geometric_of_lt_one (Real.rpow_nonneg (Nat.cast_nonneg p) _) (prime_neg_rpow_lt_one hp hs)
  have hlocal {p : ℕ} (hp : p.Prime) :
      Summable (fun k : ℕ => ‖(((p ^ k : ℕ) : ℝ) ^ (-s))‖) := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)] using
      (hgeom hp).summable
  have hm {a b : ℕ} (_ : Nat.Coprime a b) :
      ((a * b : ℕ) : ℝ) ^ (-s) = (a : ℝ) ^ (-s) * (b : ℝ) ^ (-s) := by
    rw [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
  have h := (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum
    (f := fun n => (n : ℝ) ^ (-s)) (by simp) hm hlocal y).2
  convert h using 1
  exact Finset.prod_congr rfl fun p hp => (hgeom (Nat.prime_of_mem_primesBelow hp)).tsum_eq.symm

/-- Rankin's inequality for positive smooth integers up to the count cutoff.
The prime cutoff is strict, as in Mathlib's smooth-number definitions. -/
theorem smooth_card_rankin (X y : ℕ) {s : ℝ} (hs : 0 < s) :
    ((Nat.smoothNumbersUpTo X y).card : ℝ) ≤ (X : ℝ) ^ s *
      (∏ p ∈ y.primesBelow, (1 - (p : ℝ) ^ (-s))⁻¹) := by
  let A := Nat.smoothNumbersUpTo X y
  let f : A → y.smoothNumbers := fun m => ⟨m.val, (Nat.mem_smoothNumbersUpTo.mp m.property).2⟩
  have hf : Function.Injective f := fun _ _ h =>
    Subtype.ext (congrArg (fun v : y.smoothNumbers => v.val) h)
  let T := A.attach.image f
  have hsum := smooth_rpow_hasSum y hs
  have hsub := hsum.summable.sum_le_tsum T (fun m _ =>
    Real.rpow_nonneg (Nat.cast_nonneg m.val) (-s))
  rw [hsum.tsum_eq] at hsub
  have hsumle : (∑ m ∈ A, (m : ℝ) ^ (-s)) ≤
      ∏ p ∈ y.primesBelow, (1 - (p : ℝ) ^ (-s))⁻¹ := by
    unfold T at hsub
    rw [Finset.sum_image (fun _ _ _ _ h => hf h)] at hsub
    change (∑ m ∈ A.attach, (m.val : ℝ) ^ (-s)) ≤ _ at hsub
    rwa [Finset.sum_attach A (fun m : ℕ => (m : ℝ)^(-s))] at hsub
  change (A.card : ℝ) ≤ _
  calc
    (A.card : ℝ) = ∑ _ ∈ A, (1 : ℝ) := by simp
    _ ≤ ∑ m ∈ A, (X : ℝ)^s * (m : ℝ)^(-s) := by
      apply Finset.sum_le_sum
      intro m hm
      have hm' := Nat.mem_smoothNumbersUpTo.mp hm
      have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm'.2.1)
      have hpowle := Real.rpow_le_rpow hmpos.le (Nat.cast_le.mpr hm'.1) hs.le
      rw [Real.rpow_neg hmpos.le, ← div_eq_mul_inv, one_le_div (Real.rpow_pos_of_pos hmpos _)]
      exact hpowle
    _ = (X : ℝ)^s * ∑ m ∈ A, (m : ℝ)^(-s) := (Finset.mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hsumle (by positivity)

noncomputable def smoothTwinMembers (U y : ℕ) : Finset ℕ :=
  (Finset.Icc 1 U).filter fun u => u ∈ y.smoothNumbers ∨ u + 2 ∈ y.smoothNumbers

theorem smooth_twin_card_le (U y : ℕ) :
    (smoothTwinMembers U y).card ≤ 2 * (Nat.smoothNumbersUpTo (U+2) y).card := by
  classical
  let A := Nat.smoothNumbersUpTo (U+2) y
  let B := (Finset.Icc 1 U).filter (· ∈ y.smoothNumbers)
  let C := (Finset.Icc 1 U).filter (fun u => u + 2 ∈ y.smoothNumbers)
  have hB : B ⊆ A := by
    intro u hu
    obtain ⟨hu₁, hu₂⟩ := Finset.mem_filter.mp hu
    have hu₃ := (Finset.mem_Icc.mp hu₁).2
    exact Nat.mem_smoothNumbersUpTo.mpr ⟨by omega, hu₂⟩
  have hC : C.card ≤ A.card := by
    apply Finset.card_le_card_of_injOn (fun u => u + 2)
    · intro u hu
      obtain ⟨hu₁, hu₂⟩ := Finset.mem_filter.mp hu
      have hu₃ := (Finset.mem_Icc.mp hu₁).2
      exact Nat.mem_smoothNumbersUpTo.mpr ⟨by omega, hu₂⟩
    · intro u _ v _ huv
      change u + 2 = v + 2 at huv
      omega
  have hEq : smoothTwinMembers U y = B ∪ C := by
    ext u
    simp only [smoothTwinMembers, B, C, Finset.mem_filter, Finset.mem_union]
    exact and_or_left
  rw [hEq]
  have h := Finset.card_union_le B C
  have h' := Finset.card_le_card hB
  change (B ∪ C).card ≤ 2 * A.card
  omega

end TwinJacobsthal.Pass180
