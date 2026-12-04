import Goldbach.Rung1SourceEndpoints
import Goldbach.Rung0CoreCount

/-! Second-stage computed levels cover every core prefix. The resulting
core survivor bound is before Richert, square, and common-factor deletions. -/
set_option Elab.async false
noncomputable section
namespace Goldbach
namespace SourcePower
namespace Rung1
open ArithmeticSupports SelbergCounting LogGridDP

def Wq (q : ℕ) : ℝ := (level DFixed.toNat (10^15) q : ℝ)

theorem source_levels : level DFixed.toNat (10^15) 5=323 ∧
    level DFixed.toNat (10^15) 7=273 ∧ globalLevel DFixed.toNat (10^15)=323 := by
  rw [fixed_endpoints.2.1]
  change level 524807460249771908510 (10^15) 5=323 ∧
    level 524807460249771908510 (10^15) 7=273 ∧
    globalLevel 524807460249771908510 (10^15)=323
  have h5 : Nat.sqrt (524807460249771908510/(5*10^15))=323 := by
    apply le_antisymm
    · apply Nat.le_of_lt_succ
      apply Nat.sqrt_lt.mpr
      norm_num
    · apply Nat.le_sqrt.mpr
      norm_num
  have h7 : Nat.sqrt (524807460249771908510/(7*10^15))=273 := by
    apply le_antisymm
    · apply Nat.le_of_lt_succ
      apply Nat.sqrt_lt.mpr
      norm_num
    · apply Nat.le_sqrt.mpr
      norm_num
  simp only [level,globalLevel,h5,h7]
  decide +kernel

theorem source_levels_bounded {q : ℕ} (hq : 5≤q) :
    1≤level DFixed.toNat (10^15) q ∧ level DFixed.toNat (10^15) q≤323 := by
  refine ⟨level_ge_one _ _ _,?_⟩
  have h := level_le_global DFixed.toNat (by norm_num : 0<(10^15 : ℕ)) hq
  rwa [source_levels.2.2] at h

theorem prefix_levels_full : ∀ q ∈ LogGridDP.Rung0.primes.toFinset,
    (primeProduct (buchstabPrefix ∅ LogGridDP.Rung0.primes.toFinset q) : ℝ)≤Wq q := by
  intro q hq
  have hq' : q=5 ∨ q=7 := by simpa [LogGridDP.Rung0.primes] using hq
  rcases hq' with rfl | rfl
  · rw [LogGridDP.Rung0.first_prefixes.1]
    unfold Wq
    rw [source_levels.1]
    norm_num [primeProduct]
  · rw [LogGridDP.Rung0.first_prefixes.2]
    unfold Wq
    rw [source_levels.2.1]
    norm_num [primeProduct]

theorem prefix_normalized_one : ∀ q ∈ LogGridDP.Rung0.primes.toFinset,
    LogDP.normalizedJ (buchstabPrefix ∅ LogGridDP.Rung0.primes.toFinset q) (Wq q)=1 := by
  intro q hq
  apply normalized_full_product _ (prefix_levels_full q hq)
  intro p hp
  have h := buchstabPrefix_subset ∅ LogGridDP.Rung0.primes.toFinset q hp
  exact LogGridDP.Rung0.primes_valid p (by simpa using h)

theorem baseline_loss_zero : buchstabBaselineLoss ∅ LogGridDP.Rung0.primes.toFinset Wq=0 := by
  apply buchstabBaselineLoss_full_level _ Wq prefix_levels_full
  simpa using LogGridDP.Rung0.primes_valid

theorem main_loss_zero (M : ℕ) : buchstabMainLoss M ∅ LogGridDP.Rung0.primes.toFinset Wq=0 := by
  have hp : ∀ p ∈ (∅ : Finset ℕ) ∪ LogGridDP.Rung0.primes.toFinset, p.Prime ∧ 5≤p := by
    simpa using LogGridDP.Rung0.primes_valid
  have hw : ∀ q ∈ LogGridDP.Rung0.primes.toFinset, 1≤Wq q := by
    intro q _
    change (1 : ℝ)≤(level DFixed.toNat (10^15) q : ℝ)
    exact_mod_cast level_ge_one DFixed.toNat (10^15) q
  apply le_antisymm _ (buchstabMainLoss_nonneg M hp Wq hw)
  have h := buchstabMainLoss_le_baseline M hp Wq hw
  rw [baseline_loss_zero,mul_zero] at h
  exact h

theorem core_survivor_lower (M c d r L : ℕ)
    (hc : ∀ p ∈ LogGridDP.Rung0.primes.toFinset, c.Coprime p)
    (hd : ∀ p ∈ LogGridDP.Rung0.primes.toFinset, d.Coprime p)
    (hw : ∀ t<L, c*(d*t+r)≤M) :
    (L : ℝ)*goldbachDensity M LogGridDP.Rung0.primes.toFinset-8 ≤
      (survivorCount (Finset.range L) LogGridDP.Rung0.primes.toFinset (fun _ => True)
        (productBad M c d r) : ℝ) := by
  apply (sub_le_sub_left (LogGridDP.Rung0.linear_error_le_eight M) _).trans
  exact empty_seed_survivor_lower M c d r L (by simpa using LogGridDP.Rung0.primes_valid)
    Wq prefix_levels_full hc hd hw

theorem relative_core_error (M L : ℕ) (hL : 263520≤L) :
    8/((L : ℝ)*goldbachDensity M LogGridDP.Rung0.primes.toFinset)≤(71/1000000 : ℝ) := by
  have hd : (263520*(428571428571428/1000000000000000) : ℝ)≤
      (L : ℝ)*goldbachDensity M LogGridDP.Rung0.primes.toFinset :=
    mul_le_mul (by exact_mod_cast hL) (LogGridDP.Rung0.density_lower_all_M M)
      (by norm_num) (Nat.cast_nonneg _)
  have h := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ)≤8)
    (by norm_num : (0 : ℝ)<263520*(428571428571428/1000000000000000)) hd
  exact h.trans (by norm_num)

theorem normalized_core_survivor_lower (M c d r L : ℕ) (hL : 263520≤L)
    (hc : ∀ p ∈ LogGridDP.Rung0.primes.toFinset, c.Coprime p)
    (hd : ∀ p ∈ LogGridDP.Rung0.primes.toFinset, d.Coprime p)
    (hw : ∀ t<L, c*(d*t+r)≤M) :
    (999929/1000000 : ℝ)≤
      (survivorCount (Finset.range L) LogGridDP.Rung0.primes.toFinset (fun _ => True)
        (productBad M c d r) : ℝ)/((L : ℝ)*goldbachDensity M LogGridDP.Rung0.primes.toFinset) := by
  have hD := LogGridDP.Rung0.core_denominator_pos M L (by omega)
  have h := div_le_div_of_nonneg_right (core_survivor_lower M c d r L hc hd hw) hD.le
  rw [sub_div,div_self (ne_of_gt hD)] at h
  have herr := relative_core_error M L hL
  linarith

theorem source_even_core_count {N : ℕ} (hN : sourceBottom≤(N : ℝ)) (he : N%2=0) :
    (999929/1000000 : ℝ)≤
      (survivorCount (Finset.range (evenLength N)) LogGridDP.Rung0.primes.toFinset (fun _ => True)
        (productBad N 1 6 (6+evenRho N)) : ℝ)/
        ((evenLength N : ℝ)*goldbachDensity N LogGridDP.Rung0.primes.toFinset) := by
  have hn : 1000000≤N := by
    have : (1000000 : ℝ)≤N := by norm_num [sourceBottom] at hN; linarith
    exact_mod_cast this
  exact normalized_core_survivor_lower N 1 6 (6+evenRho N) (evenLength N)
    (source_wheel_lengths hN).1 (fun p _ => Nat.coprime_one_left p)
    LogGridDP.Rung0.wheel_coprime_six (even_shifted_window (by omega) he)

theorem source_odd_core_count {N : ℕ} (hN : sourceBottom≤(N : ℝ)) (ho : N%2=1) :
    (999929/1000000 : ℝ)≤
      (survivorCount (Finset.range (oddLength N)) LogGridDP.Rung0.primes.toFinset (fun _ => True)
        (productBad N 2 6 (6+oddRho N)) : ℝ)/
        ((oddLength N : ℝ)*goldbachDensity N LogGridDP.Rung0.primes.toFinset) := by
  have hn : 1000000≤N := by
    have : (1000000 : ℝ)≤N := by norm_num [sourceBottom] at hN; linarith
    exact_mod_cast this
  exact normalized_core_survivor_lower N 2 6 (6+oddRho N) (oddLength N)
    (source_wheel_lengths hN).2 LogGridDP.Rung0.wheel_coprime_two
    LogGridDP.Rung0.wheel_coprime_six (odd_shifted_window (by omega) ho)

end Rung1
end SourcePower
end Goldbach
