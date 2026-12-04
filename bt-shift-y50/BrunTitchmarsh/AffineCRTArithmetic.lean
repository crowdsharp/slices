import BrunTitchmarsh.IntegerWheelIntervals
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.LinearCombination

/-! Existence and exact algebra for the coprime affine CRT substitution. -/
namespace BrunTitchmarsh

theorem int_gcd_mul_coprime_iff {Q : ℕ} {u v : ℤ} (hu : Int.gcd u Q = 1) :
    Int.gcd (u*v) Q = 1 ↔ Int.gcd v Q = 1 := by
  change (u*v).natAbs.Coprime Q ↔ v.natAbs.Coprime Q
  rw [Int.natAbs_mul, Nat.coprime_mul_iff_left]
  exact and_iff_right hu

theorem exists_linear_modEq {u M : ℕ} (hc : u.Coprime M) (b : ℤ) :
    ∃ t : ℤ, Int.ModEq M ((u : ℤ)*t) b := by
  have h := Nat.gcd_eq_gcd_ab u M
  rw [hc.gcd_eq_one] at h
  norm_num only [Nat.cast_one] at h
  refine ⟨b * Nat.gcdA u M, Int.modEq_iff_dvd.mpr ?_⟩
  refine ⟨b * Nat.gcdB u M, ?_⟩
  linear_combination b*h

theorem affine_dvd_iff {k L : ℕ} (hcop : k.Coprime L) {a n0 n : ℤ}
    (hbase : (L : ℤ) ∣ (k : ℤ)*n0+a) :
    (L : ℤ) ∣ (k : ℤ)*n+a ↔ ∃ m : ℤ, n = n0+(L : ℤ)*m := by
  constructor
  · intro hn
    have hd : (L : ℤ) ∣ (k : ℤ)*(n-n0) := by
      convert dvd_sub hn hbase using 1
      ring
    have hg : Int.gcd (L : ℤ) (k : ℤ) = 1 := hcop.symm
    obtain ⟨m,hm⟩ := Int.dvd_of_dvd_mul_right_of_gcd_one hd hg
    exact ⟨m,by linarith⟩
  · rintro ⟨m,rfl⟩
    have he : (k : ℤ)*(n0+(L : ℤ)*m)+a = ((k : ℤ)*n0+a)+(L : ℤ)*((k : ℤ)*m) := by ring
    rw [he]
    exact dvd_add hbase (dvd_mul_right _ _)

theorem exists_affineCRT_parameters {k Q L : ℕ}
    (hQk : Q.Coprime k) (hL : L.Coprime (k*Q)) (a : ℤ) :
    ∃ n0 s : ℤ, (L : ℤ) ∣ (k : ℤ)*n0+a ∧
      Int.ModEq Q (((k*L : ℕ) : ℤ)*s) ((k : ℤ)*n0+a) := by
  have hLk := (Nat.coprime_mul_iff_right.mp hL).1
  have hLQ := (Nat.coprime_mul_iff_right.mp hL).2
  obtain ⟨n0,hn0⟩ := exists_linear_modEq hLk.symm (-a)
  have hb : (L : ℤ) ∣ (k : ℤ)*n0+a := by
    apply Int.modEq_zero_iff_dvd.mp
    simpa using hn0.add_right a
  have hkLQ : (k*L).Coprime Q := Nat.coprime_mul_iff_left.mpr ⟨hQk.symm,hLQ⟩
  obtain ⟨s,hs⟩ := exists_linear_modEq hkLQ ((k : ℤ)*n0+a)
  exact ⟨n0,s,hb,hs⟩

theorem affine_gcd_iff {k Q L : ℕ} (hcop : (k*L).Coprime Q) {a n0 s : ℤ}
    (hs : Int.ModEq Q (((k*L : ℕ) : ℤ)*s) ((k : ℤ)*n0+a)) (m : ℤ) :
    Int.gcd ((k : ℤ)*(n0+(L : ℤ)*m)+a) Q = 1 ↔ Int.gcd (m+s) Q = 1 := by
  have hm := hs.add_right (((k*L : ℕ) : ℤ)*m)
  have he : Int.ModEq Q (((k*L : ℕ) : ℤ)*(m+s)) ((k : ℤ)*(n0+(L : ℤ)*m)+a) := by
    convert hm using 1 <;> push_cast <;> ring
  rw [← int_gcd_congr_mod he]
  exact int_gcd_mul_coprime_iff hcop

theorem affine_index_injective {L : ℕ} (hL : 0 < L) (n0 : ℤ) :
    Function.Injective (fun m : ℤ => n0+(L : ℤ)*m) := by
  intro m n h
  have hl : (L : ℤ) ≠ 0 := by positivity
  exact mul_left_cancel₀ hl (add_left_cancel h)

end BrunTitchmarsh
