import BrunTitchmarsh.SelbergMajorant
import Mathlib.NumberTheory.ArithmeticFunction

/-! Divisor-closed support, exact diagonalization, and the Möbius constraint. -/
namespace BrunTitchmarsh
open Finset

def DivisorClosed (D : Finset ℕ) : Prop := ∀ n ∈ D, n.divisors ⊆ D

theorem filter_dvd_eq_divisors {D : Finset ℕ} (hD : DivisorClosed D)
    {n : ℕ} (hn : n ∈ D) (hn0 : n ≠ 0) : D.filter (fun d => d ∣ n) = n.divisors := by
  ext d
  simp only [mem_filter, Nat.mem_divisors]
  exact ⟨fun h => ⟨h.2, hn0⟩, fun h => ⟨hD n hn (Nat.mem_divisors.mpr h), h.1⟩⟩

theorem sum_dvd_eq_divisor_sum {D : Finset ℕ} (hD : DivisorClosed D)
    {n : ℕ} (hn : n ∈ D) (hn0 : n ≠ 0) (f : ℕ → ℝ) :
    (∑ d ∈ D, if d ∣ n then f d else 0) = ∑ d ∈ n.divisors, f d := by
  rw [← sum_filter, filter_dvd_eq_divisors hD hn hn0]

theorem common_divisor_totient_sum {D : Finset ℕ} (hD : DivisorClosed D)
    {d e : ℕ} (hd : d ∈ D) (hd0 : d ≠ 0) :
    (∑ r ∈ D, if r ∣ d ∧ r ∣ e then (r.totient : ℝ) else 0) = (Nat.gcd d e : ℝ) := by
  have hg0 : Nat.gcd d e ≠ 0 := Nat.gcd_ne_zero_left hd0
  have hmem : Nat.gcd d e ∈ D := hD d hd (Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left d e, hd0⟩)
  simp_rw [← Nat.dvd_gcd_iff]
  rw [sum_dvd_eq_divisor_sum hD hmem hg0]
  exact_mod_cast Nat.sum_totient (Nat.gcd d e)

theorem inverse_lcm_eq_totient_sum {D : Finset ℕ} (hD : DivisorClosed D)
    {d e : ℕ} (hd : d ∈ D) (hd0 : d ≠ 0) (he0 : e ≠ 0) :
    (1 : ℝ) / Nat.lcm d e =
      (∑ r ∈ D, if r ∣ d ∧ r ∣ e then (r.totient : ℝ) else 0) / ((d : ℝ) * e) := by
  rw [common_divisor_totient_sum hD hd hd0]
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd0
  have he' : (e : ℝ) ≠ 0 := by exact_mod_cast he0
  have hl' : (Nat.lcm d e : ℝ) ≠ 0 := by exact_mod_cast Nat.lcm_ne_zero hd0 he0
  have hm : (Nat.gcd d e : ℝ) * Nat.lcm d e = (d : ℝ) * e := by exact_mod_cast Nat.gcd_mul_lcm d e
  field_simp
  nlinarith

noncomputable def divisorTransform (D : Finset ℕ) (w : ℕ → ℝ) (r : ℕ) : ℝ :=
  ∑ d ∈ D, if r ∣ d then w d / d else 0

theorem selbergEnergy_diagonal {D : Finset ℕ} (hD : DivisorClosed D)
    (hpos : ∀ d ∈ D, d ≠ 0) (w : ℕ → ℝ) :
    selbergEnergy D w = ∑ r ∈ D, (r.totient : ℝ) * (divisorTransform D w r) ^ 2 := by
  have hk : ∀ d ∈ D, ∀ e ∈ D,
      w d * w e / (Nat.lcm d e : ℝ) =
      ∑ r ∈ D, (r.totient : ℝ) *
        (if r ∣ d then w d / d else 0) * (if r ∣ e then w e / e else 0) := by
    intro d hd e he
    calc
      _ = (w d * w e) * (1 / (Nat.lcm d e : ℝ)) := by ring
      _ = (w d * w e) * ((∑ r ∈ D, if r ∣ d ∧ r ∣ e then (r.totient : ℝ) else 0) /
          ((d : ℝ) * e)) := by rw [inverse_lcm_eq_totient_sum hD hd (hpos d hd) (hpos e he)]
      _ = _ := by
        rw [sum_div, mul_sum]
        apply sum_congr rfl
        intro r _
        by_cases hr : r ∣ d <;> by_cases hr' : r ∣ e <;> simp [hr, hr']
        all_goals ring
  unfold selbergEnergy
  calc
    _ = ∑ d ∈ D, ∑ e ∈ D, ∑ r ∈ D,
          (r.totient : ℝ) * (if r ∣ d then w d / d else 0) * (if r ∣ e then w e / e else 0) := by
      apply sum_congr rfl
      intro d hd
      exact sum_congr rfl (fun e he => hk d hd e he)
    _ = ∑ d ∈ D, ∑ r ∈ D, ∑ e ∈ D,
          (r.totient : ℝ) * (if r ∣ d then w d / d else 0) * (if r ∣ e then w e / e else 0) := by
      apply sum_congr rfl
      intro d _
      exact sum_comm
    _ = ∑ r ∈ D, ∑ d ∈ D, ∑ e ∈ D,
          (r.totient : ℝ) * (if r ∣ d then w d / d else 0) * (if r ∣ e then w e / e else 0) := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro r _
      simp only [divisorTransform, pow_two, sum_mul, mul_sum, mul_assoc]
      rw [sum_comm]

theorem moebius_divisor_sum (n : ℕ) :
    (∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ)) = if n = 1 then 1 else 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℤ => f n) ArithmeticFunction.moebius_mul_coe_zeta
  dsimp only at h
  rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h
  exact_mod_cast h

theorem moebius_transform_constraint {D : Finset ℕ} (hD : DivisorClosed D)
    (hpos : ∀ d ∈ D, d ≠ 0) (h1 : 1 ∈ D) (w : ℕ → ℝ) :
    (∑ r ∈ D, (ArithmeticFunction.moebius r : ℝ) * divisorTransform D w r) = w 1 := by
  simp only [divisorTransform, mul_sum]
  rw [sum_comm]
  have he : ∀ d ∈ D,
      (∑ r ∈ D, (ArithmeticFunction.moebius r : ℝ) * (if r ∣ d then w d / d else 0)) =
      (if d = 1 then 1 else 0) * (w d / d) := by
    intro d hd
    calc
      _ = (∑ r ∈ D, if r ∣ d then (ArithmeticFunction.moebius r : ℝ) else 0) * (w d / d) := by
        rw [sum_mul]
        apply sum_congr rfl
        intro r _
        split_ifs <;> simp
      _ = _ := by rw [sum_dvd_eq_divisor_sum hD hd (hpos d hd), moebius_divisor_sum]
  rw [sum_congr rfl he]
  simp [h1]

end BrunTitchmarsh
