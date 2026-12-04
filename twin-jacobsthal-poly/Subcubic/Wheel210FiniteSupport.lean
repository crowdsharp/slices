import Subcubic.Wheel210DenominatorLower
import Subcubic.SelbergFactorCertificate
import Subcubic.LogSeriesCertificates

/-! Downward-rounded integer prefixes for the actual wheel denominator.
All numerical certificates feed these comparison theorems. -/
namespace Subcubic.Wheel210
open scoped BigOperators

def wheelScaledTerm (scale n : ℕ) : ℕ :=
  if n.Coprime 210 then selbergScaledTerm scale n else 0

def wheelScaledPrefix (scale : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => wheelScaledPrefix scale n + wheelScaledTerm scale (n+1)

def wheelScaledBlock (scale start : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => wheelScaledBlock scale start n + wheelScaledTerm scale (start+n+1)

theorem wheelScaledPrefix_add (scale start len : ℕ) :
    wheelScaledPrefix scale (start+len) =
      wheelScaledPrefix scale start + wheelScaledBlock scale start len := by
  induction len with
  | zero => simp [wheelScaledBlock]
  | succ len ih =>
    rw [Nat.add_succ, wheelScaledPrefix, ih, wheelScaledBlock]
    omega

theorem wheelScaledBlock_step {scale start len v w : ℕ}
    (hb : wheelScaledBlock scale start len = v)
    (ht : wheelScaledTerm scale (start+len+1) = w) :
    wheelScaledBlock scale start (len+1) = v+w := by
  rw [wheelScaledBlock, hb, ht]

theorem wheelScaledPrefix_step {scale start len v w : ℕ}
    (hp : wheelScaledPrefix scale start = v)
    (hb : wheelScaledBlock scale start len = w) :
    wheelScaledPrefix scale (start+len) = v+w := by
  rw [wheelScaledPrefix_add, hp, hb]

theorem wheelScaledTerm_of_not_coprime (scale n : ℕ) (hn : ¬ n.Coprime 210) :
    wheelScaledTerm scale n = 0 := by
  simp only [wheelScaledTerm, hn, if_false]

theorem wheelScaledTerm_of_factors (scale n : ℕ) (l : List ℕ)
    (hn : n ≠ 0) (hprod : l.prod=n) (hprime : ∀ p ∈ l, p.Prime)
    (hc : n.Coprime 210) :
    wheelScaledTerm scale n =
      if Odd n ∧ l.Nodup then scale/(∏ p ∈ l.toFinset, (p-1)) else 0 := by
  rw [wheelScaledTerm, if_pos hc]
  exact selbergScaledTerm_of_factors scale n l hn hprod hprime

theorem fullSelbergDenominator_sum (W : ℝ) :
    fullSelbergDenominator W =
      ∑ n ∈ Finset.Icc 1 ⌊W⌋₊,
        if Odd n ∧ Squarefree n then
          (if n.Coprime 210 then (n.totient : ℝ)⁻¹ else 0) else 0 := by
  simp only [fullSelbergDenominator, radicals, oddRadicals, Finset.sum_filter]

theorem fullSelbergDenominator_mono : Monotone fullSelbergDenominator := by
  intro a b hab
  rw [fullSelbergDenominator_sum, fullSelbergDenominator_sum]
  apply Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.Icc_subset_Icc le_rfl (Nat.floor_le_floor hab))
  intro n _ _
  split_ifs <;> positivity

theorem fullSelbergDenominator_nat_succ (n : ℕ) :
    fullSelbergDenominator (n+1 : ℕ) = fullSelbergDenominator n +
      (if Odd (n+1) ∧ Squarefree (n+1) then
        (if (n+1).Coprime 210 then ((n+1).totient : ℝ)⁻¹ else 0) else 0) := by
  simp only [fullSelbergDenominator_sum, Nat.floor_natCast]
  exact Finset.sum_Icc_succ_top (by omega : 1 ≤ n+1) _

theorem wheelScaledTerm_lower (scale n : ℕ) (hs : 0 < scale) :
    (wheelScaledTerm scale n : ℝ)/scale ≤
      if Odd n ∧ Squarefree n then
        (if n.Coprime 210 then (n.totient : ℝ)⁻¹ else 0) else 0 := by
  have h := selbergScaledTerm_lower scale n hs
  by_cases hc : n.Coprime 210
  · simp only [wheelScaledTerm, if_pos hc]
    simpa only [one_div] using h
  · simp only [wheelScaledTerm, if_neg hc, Nat.cast_zero, zero_div]
    split_ifs <;> exact le_rfl

theorem wheelScaledPrefix_lower (scale n : ℕ) (hs : 0 < scale) :
    (wheelScaledPrefix scale n : ℝ)/scale ≤ fullSelbergDenominator n := by
  induction n with
  | zero => simp [wheelScaledPrefix, fullSelbergDenominator_sum]
  | succ n ih =>
    rw [wheelScaledPrefix, Nat.cast_add, add_div, fullSelbergDenominator_nat_succ]
    exact add_le_add ih (wheelScaledTerm_lower scale (n+1) hs)

theorem wheelScaledPrefix_lower_real {scale n : ℕ} {W : ℝ}
    (hs : 0 < scale) (hn : (n : ℝ) ≤ W) :
    (wheelScaledPrefix scale n : ℝ)/scale ≤ fullSelbergDenominator W :=
  (wheelScaledPrefix_lower scale n hs).trans (fullSelbergDenominator_mono hn)

def WheelLowerCell (scale a b k : ℕ) (c : ℚ) : Prop :=
  0 < scale ∧ 0 < b ∧ 2^k ≤ b ∧
    dyadicLogUpperN k 4 b + c < (35/8 : ℚ)*(wheelScaledPrefix scale a : ℚ)/scale

theorem wheel_lower_cell {scale a b k : ℕ} {c : ℚ}
    (hc : WheelLowerCell scale a b k c) {W : ℝ}
    (hW : 0 < W) (hlo : (a : ℝ) ≤ W) (hhi : W ≤ b) :
    Real.log W + (c : ℝ) < (35/8 : ℝ)*fullSelbergDenominator W := by
  rcases hc with ⟨hs, hb, hk, hc⟩
  have hJ := wheelScaledPrefix_lower_real hs hlo
  have hl := (Real.log_le_log hW hhi).trans
    (dyadicLogUpperN_bound (by exact_mod_cast hb : (0 : ℚ) < b) k 4
      (by exact_mod_cast hk))
  have hcert := (Rat.cast_lt (K := ℝ)).mpr hc
  push_cast at hcert
  rw [mul_div_assoc] at hcert
  linarith

attribute [irreducible] wheelScaledTerm wheelScaledPrefix wheelScaledBlock

end Subcubic.Wheel210
