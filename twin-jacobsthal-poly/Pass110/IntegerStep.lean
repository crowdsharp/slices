import Pass110.LogStep
import Pass110.PrimeTest
import Pass106.BlockCore

namespace Subcubic.Pass110
open Oppermann

def precision : ℕ := 10^18
noncomputable def val (i : ℕ) : ℝ := (i:ℝ)/precision
noncomputable def productVal (i : ℕ) : ℝ := (i:ℝ)/(precision:ℝ)^2

theorem val_mul (a b : ℕ) : productVal (a*b) = val a*val b := by
  unfold productVal val
  push_cast
  ring

theorem val_mono {a b : ℕ} (h : a ≤ b) : val a ≤ val b :=
  div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)

theorem productVal_mono {a b : ℕ} (h : a ≤ b) : productVal a ≤ productVal b :=
  div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)

private theorem quotient_bounds (a b : ℕ) (hb : 0 < b) :
    (↑(a/b):ℝ) ≤ (a:ℝ)/b ∧ (a:ℝ)/b ≤ ↑(a/b+1) := by
  have hb' : 0 < (b:ℝ) := by exact_mod_cast hb
  constructor
  · apply (le_div_iff₀ hb').mpr
    exact_mod_cast Nat.div_mul_le_self a b
  · apply (div_le_iff₀ hb').mpr
    exact_mod_cast (Nat.lt_mul_div_succ (a:=a) hb).le.trans_eq (Nat.mul_comm _ _)

def deltaLo (n : ℕ) := precision*(2*n^2-n-4)/(2*n^3)
def deltaHi (n : ℕ) := precision*(2*n^2+4-n)/(2*n^3)+1

theorem delta_encloses (n : ℕ) (hn : 2 ≤ n) :
    val (deltaLo n) ≤ Real.log ((n:ℝ)+1)-Real.log n ∧
    Real.log ((n:ℝ)+1)-Real.log n ≤ val (deltaHi n) := by
  have h1 : n ≤ 2*n^2 := by nlinarith
  have hb : n+4 ≤ 2*n^2 := by nlinarith [Nat.mul_le_mul hn hn]
  have h4 : 4 ≤ 2*n^2-n := by omega
  have h2 : n ≤ 2*n^2+4 := by omega
  have hn' : 0 < n := by omega
  have hs : 0 < (precision:ℝ) := by norm_num [precision]
  have h := log_step_bounds (by exact_mod_cast hn : (2:ℝ) ≤ n)
  have hd : 0 < 2*n^3 := by positivity
  have hl := (quotient_bounds (precision*(2*n^2-n-4)) _ hd).1
  have hu := (quotient_bounds (precision*(2*n^2+4-n)) _ hd).2
  simp only [Nat.cast_mul,Nat.cast_sub h4,Nat.cast_sub h1,Nat.cast_sub h2,Nat.cast_add,
    Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] at hl hu
  constructor
  · apply le_trans _ h.1
    apply (div_le_iff₀ hs).mpr
    convert hl using 1 <;> ring
  · apply h.2.trans
    apply (le_div_iff₀ hs).mpr
    unfold deltaHi
    push_cast
    convert hu using 1 <;> ring

theorem density_step (n : ℕ) : sieveDensity ((n+1:ℕ):ℝ) =
    if n.Prime then (1-1/(n:ℝ))*sieveDensity n else sieveDensity n := by
  rw [Pass106.density_nat,Pass106.density_nat]
  by_cases h : n.Prime <;> simp [Pass106.primePrefix,Finset.range_succ,Finset.filter_insert,h]

theorem density_round (n b : ℕ) (hn : 2 ≤ n) :
    val (b*(n-1)/n) ≤ (1-1/(n:ℝ))*val b ∧ (1-1/(n:ℝ))*val b ≤ val (b*(n-1)/n+1) := by
  have hn' : 0 < n := by omega
  have hn0 : (n:ℝ) ≠ 0 := by exact_mod_cast hn'.ne'
  have hs : 0 < (precision:ℝ) := by norm_num [precision]
  obtain ⟨hl,hu⟩ := quotient_bounds (b*(n-1)) n hn'
  rw [Nat.cast_mul,Nat.cast_sub (by omega : 1≤n),Nat.cast_one] at hl hu
  have heq : (1-1/(n:ℝ))*val b = ((b:ℝ)*(n-1)/n)/precision := by
    unfold val
    field_simp
    ring
  rw [heq]
  exact ⟨div_le_div_of_nonneg_right hl hs.le,div_le_div_of_nonneg_right hu hs.le⟩

end Subcubic.Pass110
