import JacobsthalLean.NatInterval
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace JacobsthalFormal
open JacobsthalLean
noncomputable section

/-- Mathematical meaning of the existing executable fixed-point intervals. -/
def Encloses (a : NIV) (x : ℝ) : Prop :=
  (a.lo : ℝ) ≤ x * (ivScale : ℝ) ∧ x * (ivScale : ℝ) ≤ (a.hi : ℝ)

theorem scale_pos : (0 : ℝ) < ivScale := by norm_num [ivScale]

theorem Encloses.nonneg {a : NIV} {x : ℝ} (h : Encloses a x) : 0 ≤ x := by
  have hl : (0 : ℝ) ≤ a.lo := Nat.cast_nonneg _
  have hp := scale_pos
  dsimp [Encloses] at h
  nlinarith

theorem Encloses.ordered {a : NIV} {x : ℝ} (h : Encloses a x) : a.lo ≤ a.hi := by
  have hh := h.1.trans h.2
  exact_mod_cast hh

theorem mkChecked_values {lo hi : ℕ} {c : NIV} (h : NIV.mkChecked lo hi = some c) :
    c.lo = lo ∧ c.hi = hi := by
  unfold NIV.mkChecked at h
  split at h
  · cases h; exact ⟨rfl, rfl⟩
  · contradiction

theorem floor_ceil_scaled (n d : ℕ) (hd : 0 < d) :
    ((n / d : ℕ) : ℝ) * d ≤ n ∧
      (n : ℝ) ≤ (((n + d - 1) / d : ℕ) : ℝ) * d := by
  constructor
  · exact_mod_cast Nat.div_mul_le_self n d
  · have hr := Nat.mod_lt (n + d - 1) hd
    have he : (n + d - 1) / d * d + (n + d - 1) % d = n + d - 1 := by
      simpa only [Nat.mul_comm] using Nat.div_add_mod (n + d - 1) d
    have hh : n ≤ (n + d - 1) / d * d := by omega
    exact_mod_cast hh

theorem encloses_ofNat (n : ℕ) : Encloses (NIV.ofNat n) n := by
  simp [Encloses, NIV.ofNat, mul_comm]

theorem encloses_add {a b : NIV} {x y : ℝ} (ha : Encloses a x) (hb : Encloses b y) :
    Encloses (NIV.add a b) (x + y) := by
  dsimp [Encloses, NIV.add] at *
  push_cast
  constructor <;> nlinarith [ha.1, ha.2, hb.1, hb.2]

theorem encloses_mul {a b : NIV} {x y : ℝ} (ha : Encloses a x) (hb : Encloses b y) :
    Encloses (NIV.mul a b) (x * y) := by
  rw [NIV.mul_eq_original]
  have hp := scale_pos
  have hn : 0 < ivScale := by decide
  have hlo := (floor_ceil_scaled (a.lo * b.lo) ivScale hn).1
  have hhi := (floor_ceil_scaled (a.hi * b.hi) ivScale hn).2
  have hxylo := mul_le_mul ha.1 hb.1 (Nat.cast_nonneg b.lo)
    (mul_nonneg ha.nonneg hp.le)
  have hxyhi := mul_le_mul ha.2 hb.2 (mul_nonneg hb.nonneg hp.le) (Nat.cast_nonneg a.hi)
  push_cast at hlo hhi
  constructor
  · change (((a.lo * b.lo) / ivScale : ℕ) : ℝ) ≤ (x * y) * ivScale
    nlinarith
  · change (x * y) * ivScale ≤ (((a.hi * b.hi + ivScale - 1) / ivScale : ℕ) : ℝ)
    nlinarith

theorem encloses_sub {a b c : NIV} {x y : ℝ} (ha : Encloses a x) (hb : Encloses b y)
    (hc : NIV.subChecked a b = some c) : Encloses c (x - y) := by
  unfold NIV.subChecked at hc
  split at hc
  next hguard =>
    obtain ⟨hlo, hhi⟩ := mkChecked_values hc
    have hguard2 : b.lo ≤ a.hi := le_trans hb.ordered (le_trans hguard ha.ordered)
    constructor
    · rw [hlo, Nat.cast_sub hguard]
      nlinarith [ha.1, hb.2]
    · rw [hhi, Nat.cast_sub hguard2]
      nlinarith [ha.2, hb.1]
  next => contradiction

theorem encloses_div {a b c : NIV} {x y : ℝ} (ha : Encloses a x) (hb : Encloses b y)
    (hc : NIV.divChecked a b = some c) : Encloses c (x / y) := by
  rw [NIV.divChecked_eq_original] at hc
  split at hc
  next => contradiction
  next hguard =>
    have hb0 : 0 < b.lo := Nat.pos_of_ne_zero (by simpa using hguard)
    have hbh : 0 < b.hi := lt_of_lt_of_le hb0 hb.ordered
    have hy : 0 < y := by
      have hlo : (0 : ℝ) < b.lo := by exact_mod_cast hb0
      have hp := scale_pos
      nlinarith [hb.1]
    obtain ⟨hcl, hch⟩ := mkChecked_values hc
    have hlo := (floor_ceil_scaled (a.lo * ivScale) b.hi hbh).1
    have hhi := (floor_ceil_scaled (a.hi * ivScale) b.lo hb0).2
    have hmullo := mul_le_mul_of_nonneg_left hb.2 (Nat.cast_nonneg c.lo)
    have hmulhi := mul_le_mul_of_nonneg_left hb.1 (Nat.cast_nonneg c.hi)
    push_cast at hlo hhi
    rw [← hcl] at hlo
    rw [← hch] at hhi
    have hp := scale_pos
    have hxl : (c.lo : ℝ) * y ≤ x * ivScale := by nlinarith [ha.1]
    have hxh : x * ivScale ≤ (c.hi : ℝ) * y := by nlinarith [ha.2]
    constructor
    · change (c.lo : ℝ) ≤ x / y * ivScale
      rw [div_mul_eq_mul_div]
      exact (le_div_iff₀ hy).mpr hxl
    · change x / y * ivScale ≤ (c.hi : ℝ)
      rw [div_mul_eq_mul_div]
      exact (div_le_iff₀ hy).mpr hxh

theorem encloses_frac {n d : ℕ} {c : NIV} (hc : NIV.frac n d = some c) :
    Encloses c ((n : ℝ) / d) := by
  rw [NIV.frac_eq_original] at hc
  split at hc
  next => contradiction
  next hd =>
    have hd0 : 0 < d := Nat.pos_of_ne_zero (by simpa using hd)
    have hdR : (0 : ℝ) < d := by exact_mod_cast hd0
    obtain ⟨hlo, hhi⟩ := mkChecked_values hc
    have hb := floor_ceil_scaled (n * ivScale) d hd0
    push_cast at hb
    constructor
    · change (c.lo : ℝ) ≤ (n : ℝ) / d * ivScale
      rw [hlo, div_mul_eq_mul_div]
      exact (le_div_iff₀ hdR).mpr hb.1
    · change (n : ℝ) / d * ivScale ≤ (c.hi : ℝ)
      rw [hhi, div_mul_eq_mul_div]
      exact (div_le_iff₀ hdR).mpr hb.2

end
end JacobsthalFormal
