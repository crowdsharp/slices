import Pass100.Wheel

namespace Subcubic.Pass101
open Wheel210 Pass100

/-- The width of the integer discrepancy range, plus one density step,
bounds the count error for arbitrary real, open endpoints. -/
theorem open_discrepancy {Q : ℕ} {m lo hi : ℤ} (hQ : 0<Q) (hm : mass Q=m)
    (hm0 : 0≤m) (cert : ∀ r : Fin Q, lo≤scaledError Q r ∧ scaledError Q r≤hi)
    {A B : ℝ} (ha : 0≤A) (hab : A<B) :
    |((openInterval Q A B).card:ℝ)-((m:ℝ)/Q)*(B-A)| ≤ ((hi:ℝ)-lo+m)/Q := by
  have hq : (0:ℝ)<Q := by exact_mod_cast hQ
  have hmp : (0:ℝ)≤m := by exact_mod_cast hm0
  have hp (n : ℕ) (y : ℝ) (h₁ : (n:ℝ) ≤ y) (h₂ : y ≤ (n:ℝ)+1) :
      (lo:ℝ)-m ≤ (Q:ℝ)*(prefixCount Q n:ℝ)-m*y ∧
      (Q:ℝ)*(prefixCount Q n:ℝ)-m*y ≤ hi := by
    have h := scaledError_bounds_of_finite hQ cert n
    simp only [scaledError,hm] at h
    have hl : (lo:ℝ) ≤ (Q:ℝ)*(prefixCount Q n:ℝ)-m*(n:ℝ) := by exact_mod_cast h.1
    have hu : (Q:ℝ)*(prefixCount Q n:ℝ)-m*(n:ℝ) ≤ hi := by exact_mod_cast h.2
    have t := mul_le_mul_of_nonneg_left h₂ hmp
    have u := mul_le_mul_of_nonneg_left h₁ hmp
    constructor <;> linarith only [hl,hu,t,u]
  have hB : 0<B := ha.trans_lt hab
  have hc : 0<⌈B⌉₊ := Nat.ceil_pos.mpr hB
  have hb₁ : ((⌈B⌉₊-1:ℕ):ℝ) < B := Nat.lt_ceil.mp (by omega)
  have hb₂ := Nat.le_ceil B
  have hid : ⌈B⌉₊-1+1=⌈B⌉₊ := by omega
  have hcast : ((⌈B⌉₊-1:ℕ):ℝ)+1 = (⌈B⌉₊:ℝ) := by exact_mod_cast hid
  have hleft := hp ⌊A⌋₊ A (Nat.floor_le ha) (Nat.lt_floor_add_one A).le
  have hright := hp (⌈B⌉₊-1) B hb₁.le (hb₂.trans_eq hcast.symm)
  rw [openInterval_card ha hab,realCount,abs_le]
  constructor <;> field_simp [hq.ne'] <;> apply (div_le_div_iff_of_pos_right hq).mpr <;> linarith only [hleft.1,hleft.2,hright.1,hright.2]

end Subcubic.Pass101
