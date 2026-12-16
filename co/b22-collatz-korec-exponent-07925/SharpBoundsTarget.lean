import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Function.Iterate
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.NormNum.BigOperators
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Topology.Instances.Nat

/- Source: shaikidris/FirstPassageLinearTransport-Palomar @ 39a6ba1940a1523e7491e32889f61afd235bb8df (Apache License 2.0).
   Flattened to a single source for the CrowdSharp checker.
   Contributor credit and per-file notices are retained. -/

/- From FirstPassageLinearTransport.Basic.lean. -/
section

/-
Copyright (c) 2026 Idris Ali Shaik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Idris Ali Shaik
-/






/-!
# First-passage V2: independent basic definitions

This module restates the shortcut Collatz dynamics and the quantitative
density language used by the standalone V2 paper.  It imports only Mathlib.
-/

namespace FirstPassageLinearTransport

/-- The shortcut Collatz map.  The value at zero makes the map total. -/
def shortcut (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- The `k`-fold shortcut iterate. -/
def orbit (k n : ℕ) : ℕ := (shortcut^[k]) n

/-- The parity bit at time `i`, represented as a member of `Fin 2`. -/
def parityBit (n i : ℕ) : Fin 2 :=
  ⟨orbit i n % 2, Nat.mod_lt _ (by omega)⟩

/-- Number of odd states among times `0, ..., k-1`. -/
def oddCount (n k : ℕ) : ℕ :=
  ∑ i ∈ Finset.range k, (parityBit n i : ℕ)

/-- The complete dyadic shell `[2^M, 2^(M+1))`. -/
def dyadicShell (M : ℕ) : Finset ℕ :=
  Finset.Ico (2 ^ M) (2 ^ (M + 1))

/-- Number of missing positive integers up to `X`. -/
noncomputable def badCount (S : Set ℕ) (X : ℕ) : ℕ := by
  classical
  exact ((Finset.Icc 1 X).filter fun n => n ∉ S).card

/-- The quantitative density convention of the V2 paper. -/
def PowerDense (S : Set ℕ) (C D : ℝ) : Prop :=
  0 < C ∧ 0 < D ∧ D ≤ 1 ∧
    ∀ X : ℕ, 1 ≤ X → (badCount S X : ℝ) ≤ C * (X : ℝ) ^ (1 - D)

/-- Natural density one, expressed through the missing-count ratio. -/
def NaturalDensityOne (S : Set ℕ) : Prop :=
  Filter.Tendsto (fun X : ℕ => (badCount S X : ℝ) / (X : ℝ))
    Filter.atTop (nhds 0)

/-- An orbit of `n` reaches the real threshold `Y`. -/
def ReachesBelow (n : ℕ) (Y : ℝ) : Prop :=
  ∃ k : ℕ, (orbit k n : ℝ) ≤ Y

/-- The stretched-logarithmic conclusion at exponent `delta`. -/
def HasStretchedLogDescent (δ : ℝ) (n : ℕ) : Prop :=
  ReachesBelow n (Real.exp ((Real.log n) ^ (1 - δ)))

/-- Descent below a fixed power of the starting value. -/
def HasFixedPowerDescent (alpha : ℝ) (n : ℕ) : Prop :=
  ReachesBelow n ((n : ℝ) ^ alpha)

/-- The least value attained by the full shortcut orbit.  This is the literal
formal counterpart of the manuscript's `T_min`. -/
noncomputable def orbitMinimum (n : ℕ) : ℕ :=
  sInf (Set.range fun k : ℕ => orbit k n)

theorem orbitMinimum_eq_orbit (n : ℕ) :
    ∃ k : ℕ, orbitMinimum n = orbit k n := by
  obtain ⟨k, hk⟩ :=
    Nat.sInf_mem (Set.range_nonempty fun k : ℕ => orbit k n)
  exact ⟨k, by simpa [orbitMinimum] using hk.symm⟩

theorem orbitMinimum_le_iff_reachesBelow {n : ℕ} {Y : ℝ} :
    (orbitMinimum n : ℝ) ≤ Y ↔ ReachesBelow n Y := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := orbitMinimum_eq_orbit n
    exact ⟨k, by simpa [hk] using h⟩
  · rintro ⟨k, hk⟩
    calc
      (orbitMinimum n : ℝ) ≤ orbit k n := by
        exact_mod_cast Nat.sInf_le (Set.mem_range_self k)
      _ ≤ Y := hk

theorem orbitMinimum_le_power_iff_hasFixedPowerDescent {alpha : ℝ} {n : ℕ} :
    (orbitMinimum n : ℝ) ≤ (n : ℝ) ^ alpha ↔
      HasFixedPowerDescent alpha n := by
  exact orbitMinimum_le_iff_reachesBelow

/-- The same conclusion together with a shortcut-time clock. -/
def HasTimedStretchedLogDescent (δ clock : ℝ) (n : ℕ) : Prop :=
  ∃ k : ℕ,
    (k : ℝ) < clock * Real.log n ∧
      (orbit k n : ℝ) ≤ Real.exp ((Real.log n) ^ (1 - δ))

@[simp] theorem shortcut_zero : shortcut 0 = 0 := by
  simp [shortcut]

theorem shortcut_of_even {n : ℕ} (hn : n % 2 = 0) :
    shortcut n = n / 2 := by
  simp [shortcut, hn]

theorem shortcut_of_odd {n : ℕ} (hn : n % 2 = 1) :
    shortcut n = (3 * n + 1) / 2 := by
  simp [shortcut, hn]

theorem shortcut_pos {n : ℕ} (hn : 0 < n) : 0 < shortcut n := by
  rcases Nat.mod_two_eq_zero_or_one n with heven | hodd
  · rw [shortcut_of_even heven]
    apply Nat.div_pos
    · omega
    · omega
  · rw [shortcut_of_odd hodd]
    apply Nat.div_pos
    · omega
    · omega

@[simp] theorem orbit_zero (n : ℕ) : orbit 0 n = n := by
  simp [orbit]

theorem orbit_succ (k n : ℕ) : orbit (k + 1) n = shortcut (orbit k n) := by
  simp [orbit, Function.iterate_succ_apply']

theorem orbit_add (j k n : ℕ) : orbit (j + k) n = orbit j (orbit k n) := by
  simp [orbit, Function.iterate_add_apply]

theorem orbit_pos {n : ℕ} (hn : 0 < n) (k : ℕ) : 0 < orbit k n := by
  induction k with
  | zero => simpa
  | succ k ih =>
      rw [orbit_succ]
      exact shortcut_pos ih

@[simp] theorem parityBit_zero (n : ℕ) : (parityBit n 0 : ℕ) = n % 2 := by
  simp [parityBit]

theorem parityBit_lt_two (n i : ℕ) : (parityBit n i : ℕ) < 2 :=
  (parityBit n i).isLt

@[simp] theorem oddCount_zero (n : ℕ) : oddCount n 0 = 0 := by
  simp [oddCount]

theorem oddCount_succ (n k : ℕ) :
    oddCount n (k + 1) = oddCount n k + (parityBit n k : ℕ) := by
  simp [oddCount, Finset.sum_range_succ]


@[simp] theorem mem_dyadicShell {M n : ℕ} :
    n ∈ dyadicShell M ↔ 2 ^ M ≤ n ∧ n < 2 ^ (M + 1) := by
  simp [dyadicShell]

theorem card_dyadicShell (M : ℕ) : (dyadicShell M).card = 2 ^ M := by
  simp [dyadicShell, pow_succ]
  omega


end FirstPassageLinearTransport

end

/- From FirstPassageLinearTransport.RawDynamics.lean. -/
section

/-
Copyright (c) 2026 Idris Ali Shaik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Idris Ali Shaik
-/


/-!
# Raw and shortcut Collatz clocks

Exact comparison between the raw Collatz map and the shortcut map.  The raw
time of a shortcut segment is its shortcut length plus the number of odd
shortcut states in that segment.
-/

namespace FirstPassageLinearTransport

/-- The raw Collatz map, totalized at zero by the same formula. -/
def rawCollatz (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else 3 * n + 1

/-- The `j`-fold raw Collatz iterate. -/
def rawOrbit (j n : ℕ) : ℕ := (rawCollatz^[j]) n

@[simp] theorem rawOrbit_zero (n : ℕ) : rawOrbit 0 n = n := by
  simp [rawOrbit]

theorem rawOrbit_succ (j n : ℕ) :
    rawOrbit (j + 1) n = rawCollatz (rawOrbit j n) := by
  simp [rawOrbit, Function.iterate_succ_apply']

theorem rawOrbit_add (j k n : ℕ) :
    rawOrbit (j + k) n = rawOrbit j (rawOrbit k n) := by
  simp [rawOrbit, Function.iterate_add_apply]

theorem rawCollatz_of_even {n : ℕ} (hn : n % 2 = 0) :
    rawCollatz n = n / 2 := by
  simp [rawCollatz, hn]

theorem rawCollatz_of_odd {n : ℕ} (hn : n % 2 = 1) :
    rawCollatz n = 3 * n + 1 := by
  simp [rawCollatz, hn]

/-- One even shortcut step is one raw step. -/
theorem rawCollatz_eq_shortcut_of_even {n : ℕ} (hn : n % 2 = 0) :
    rawCollatz n = shortcut n := by
  rw [rawCollatz_of_even hn, shortcut_of_even hn]

/-- One odd shortcut step is exactly two raw steps. -/
theorem rawOrbit_two_eq_shortcut_of_odd {n : ℕ} (hn : n % 2 = 1) :
    rawOrbit 2 n = shortcut n := by
  have heven : (3 * n + 1) % 2 = 0 := by omega
  rw [show 2 = 1 + 1 by omega, rawOrbit_succ, rawOrbit_succ,
    rawOrbit_zero, rawCollatz_of_odd hn, rawCollatz_of_even heven,
    shortcut_of_odd hn]

/-- Exact raw time represented by a shortcut prefix. -/
def rawTime (n k : ℕ) : ℕ := k + oddCount n k

/-- The raw iterate at `k + oddCount n k` is the `k`-th shortcut iterate. -/
theorem rawOrbit_rawTime_eq_orbit (n k : ℕ) :
    rawOrbit (rawTime n k) n = orbit k n := by
  induction k with
  | zero => simp [rawTime]
  | succ k ih =>
      rcases Nat.mod_two_eq_zero_or_one (orbit k n) with heven | hodd
      · have hbit : (parityBit n k : ℕ) = 0 := by
          simpa [parityBit] using heven
        have ih' : rawOrbit (k + oddCount n k) n = orbit k n := by
          simpa [rawTime] using ih
        rw [rawTime, oddCount_succ, hbit, add_zero]
        rw [show k + 1 + oddCount n k = 1 + (k + oddCount n k) by omega,
          rawOrbit_add, ih', rawOrbit_succ, rawOrbit_zero, orbit_succ,
          rawCollatz_eq_shortcut_of_even heven]
      · have hbit : (parityBit n k : ℕ) = 1 := by
          simpa [parityBit] using hodd
        have ih' : rawOrbit (k + oddCount n k) n = orbit k n := by
          simpa [rawTime] using ih
        rw [rawTime, oddCount_succ, hbit]
        rw [show k + 1 + (oddCount n k + 1) =
            2 + (k + oddCount n k) by omega,
          rawOrbit_add, ih', orbit_succ,
          rawOrbit_two_eq_shortcut_of_odd hodd]

/-- Parity bits shift with the source after a shortcut prefix. -/
theorem parityBit_add (n k j : ℕ) :
    parityBit n (k + j) = parityBit (orbit k n) j := by
  apply Fin.ext
  simp [parityBit, Nat.add_comm k j, orbit_add]

/-- Odd counts split exactly under concatenation of shortcut segments. -/
theorem oddCount_add (n k j : ℕ) :
    oddCount n (k + j) = oddCount n k + oddCount (orbit k n) j := by
  induction j with
  | zero => simp
  | succ j ih =>
      rw [show k + (j + 1) = (k + j) + 1 by omega,
        oddCount_succ, ih, oddCount_succ, parityBit_add]
      omega

end FirstPassageLinearTransport

end

/- From FirstPassageLinearTransport.Parity.lean. -/
section

/-
Copyright (c) 2026 Idris Ali Shaik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Idris Ali Shaik
-/




/-!
# Parity coding and exact affine iterates

This module formalizes Propositions 2.2 and 2.3 of the V2 manuscript without
using any result from the released endpoint/CEP development.
-/

namespace FirstPassageLinearTransport

open scoped BigOperators

theorem two_mul_shortcut_of_even {n : ℕ} (hn : n % 2 = 0) :
    2 * shortcut n = n := by
  rw [shortcut_of_even hn]
  exact Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hn)

theorem two_mul_shortcut_of_odd {n : ℕ} (hn : n % 2 = 1) :
    2 * shortcut n = 3 * n + 1 := by
  rw [shortcut_of_odd hn]
  apply Nat.mul_div_cancel'
  rw [Nat.dvd_iff_mod_eq_zero]
  omega

/-- A division-free form of one shortcut step. -/
theorem two_mul_shortcut (n : ℕ) :
    2 * shortcut n = 3 ^ (n % 2) * n + n % 2 := by
  rcases Nat.mod_two_eq_zero_or_one n with hn | hn
  · simp [hn, two_mul_shortcut_of_even hn]
  · simp [hn, two_mul_shortcut_of_odd hn]

/-- Halving a congruence modulo the next power of two consumes one bit. -/
theorem modEq_of_two_mul {H a b : ℕ}
    (h : 2 * a ≡ 2 * b [MOD 2 ^ (H + 1)]) :
    a ≡ b [MOD 2 ^ H] := by
  rw [Nat.modEq_iff_dvd] at h ⊢
  push_cast at h ⊢
  obtain ⟨k, hk⟩ := h
  refine ⟨k, ?_⟩
  have hp : ((2 : ℤ)) ^ (H + 1) = 2 * 2 ^ H := by ring
  rw [hp] at hk
  linarith

/-- One shortcut step consumes exactly one bit of modular information. -/
theorem shortcut_modEq {H n n' : ℕ}
    (h : n ≡ n' [MOD 2 ^ (H + 1)]) :
    shortcut n ≡ shortcut n' [MOD 2 ^ H] := by
  have hdvd : (2 : ℕ) ∣ 2 ^ (H + 1) :=
    dvd_pow_self 2 (Nat.succ_ne_zero H)
  have h2 : n % 2 = n' % 2 := h.of_dvd hdvd
  apply modEq_of_two_mul
  rcases Nat.mod_two_eq_zero_or_one n with hn | hn
  · have hn' : n' % 2 = 0 := by omega
    rw [two_mul_shortcut_of_even hn, two_mul_shortcut_of_even hn']
    exact h
  · have hn' : n' % 2 = 1 := by omega
    rw [two_mul_shortcut_of_odd hn, two_mul_shortcut_of_odd hn']
    exact Nat.ModEq.add_right 1 (Nat.ModEq.mul_left 3 h)

/-- After `i` shortcut steps, `i` bits of modular information have been
consumed. -/
theorem orbit_modEq :
    ∀ i j n n' : ℕ, n ≡ n' [MOD 2 ^ (i + j)] →
      orbit i n ≡ orbit i n' [MOD 2 ^ j] := by
  intro i
  induction i with
  | zero =>
      intro j n n' h
      simpa using h
  | succ i ih =>
      intro j n n' h
      rw [orbit_succ, orbit_succ]
      apply shortcut_modEq
      apply ih
      rwa [show i + (j + 1) = i + 1 + j by omega]

/-- The first `M` parity bits depend only on the residue modulo `2^M`. -/
theorem parityPrefix_congr {M n n' : ℕ}
    (h : n ≡ n' [MOD 2 ^ M]) :
    (fun i : Fin M => parityBit n i) =
      (fun i : Fin M => parityBit n' i) := by
  funext i
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_lt i.isLt
  have hstep : orbit i n ≡ orbit i n' [MOD 2 ^ (j + 1)] := by
    apply orbit_modEq
    rwa [show (i : ℕ) + (j + 1) = M by omega]
  have hdvd : (2 : ℕ) ∣ 2 ^ (j + 1) :=
    dvd_pow_self 2 (Nat.succ_ne_zero j)
  apply Fin.ext
  exact hstep.of_dvd hdvd

/-- Iterating after one step agrees with shifting the orbit index. -/
theorem orbit_shortcut (i n : ℕ) : orbit i (shortcut n) = orbit (i + 1) n := by
  simp [orbit, Function.iterate_succ_apply]

/-- Equal parity prefixes force congruence modulo the corresponding power of
two.  This is the injective half of the parity-vector bijection. -/
theorem modEq_of_same_parity_prefix :
    ∀ M n n' : ℕ,
      (∀ i : ℕ, i < M → orbit i n % 2 = orbit i n' % 2) →
        n ≡ n' [MOD 2 ^ M] := by
  intro M
  induction M with
  | zero =>
      intro n n' _h
      simpa using Nat.modEq_one
  | succ M ih =>
      intro n n' h
      have hzero : n % 2 = n' % 2 := by
        simpa using h 0 (by omega)
      have htail :
          ∀ i : ℕ, i < M →
            orbit i (shortcut n) % 2 = orbit i (shortcut n') % 2 := by
        intro i hi
        simpa [orbit_shortcut] using h (i + 1) (by omega)
      have hstep : shortcut n ≡ shortcut n' [MOD 2 ^ M] :=
        ih (shortcut n) (shortcut n') htail
      rcases Nat.mod_two_eq_zero_or_one n with hn | hn
      · have hn' : n' % 2 = 0 := by omega
        have hscaled := hstep.mul_left' 2
        rw [two_mul_shortcut_of_even hn, two_mul_shortcut_of_even hn'] at hscaled
        simpa [pow_succ, Nat.mul_comm] using hscaled
      · have hn' : n' % 2 = 1 := by omega
        have hscaled := hstep.mul_left' 2
        rw [two_mul_shortcut_of_odd hn, two_mul_shortcut_of_odd hn'] at hscaled
        have hthree : 3 * n ≡ 3 * n' [MOD 2 ^ (M + 1)] := by
          apply Nat.ModEq.add_right_cancel' 1
          simpa [pow_succ, Nat.mul_comm] using hscaled
        have hcoprime : Nat.Coprime (2 ^ (M + 1)) 3 := by
          exact (by norm_num : Nat.Coprime 2 3).pow_left (M + 1)
        exact hthree.cancel_left_of_coprime hcoprime

/-- The first `M` orbit parities of a residue modulo `2^M`. -/
def parityCode (M : ℕ) (n : Fin (2 ^ M)) : Fin M → Fin 2 :=
  fun i => parityBit n i

theorem parityCode_injective (M : ℕ) : Function.Injective (parityCode M) := by
  intro n n' hcode
  apply Fin.ext
  have hprefix :
      ∀ i : ℕ, i < M → orbit i n % 2 = orbit i n' % 2 := by
    intro i hi
    have hbit := congrFun hcode ⟨i, hi⟩
    exact congrArg Fin.val hbit
  exact (modEq_of_same_parity_prefix M n n' hprefix).eq_of_lt_of_lt n.isLt n'.isLt

/-- Parity vectors give a bijection on every complete dyadic
residue block. -/
theorem parityCode_bijective (M : ℕ) : Function.Bijective (parityCode M) := by
  apply (Fintype.bijective_iff_injective_and_card (parityCode M)).2
  constructor
  · exact parityCode_injective M
  · simp

/-- The parity-vector equivalence, packaged for downstream counting. -/
noncomputable def parityEquiv (M : ℕ) : Fin (2 ^ M) ≃ (Fin M → Fin 2) :=
  Equiv.ofBijective (parityCode M) (parityCode_bijective M)

/-- Integer correction term obtained after multiplying the affine iterate by
`2^k`. -/
def affineCorrection (n k : ℕ) : ℕ :=
  ∑ i ∈ Finset.range k,
    (parityBit n i : ℕ) * 2 ^ i *
      3 ^ (oddCount n k - oddCount n (i + 1))

theorem oddCount_mono {n a b : ℕ} (hab : a ≤ b) :
    oddCount n a ≤ oddCount n b := by
  unfold oddCount
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hab)
  intro i _hi _hib
  omega

theorem affineCorrection_succ (n k : ℕ) :
    affineCorrection n (k + 1) =
      3 ^ (parityBit n k : ℕ) * affineCorrection n k +
        (parityBit n k : ℕ) * 2 ^ k := by
  rw [affineCorrection, Finset.sum_range_succ, affineCorrection]
  simp only [Nat.sub_self, pow_zero, mul_one]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hik : i + 1 ≤ k := by
    simpa using Finset.mem_range.mp hi
  have hmono : oddCount n (i + 1) ≤ oddCount n k :=
    oddCount_mono hik
  have hexponent :
      oddCount n (k + 1) - oddCount n (i + 1) =
        (oddCount n k - oddCount n (i + 1)) + (parityBit n k : ℕ) := by
    rw [oddCount_succ]
    omega
  rw [hexponent, pow_add]
  ring

/-- Exact affine iteration in division-free form. -/
theorem exact_affine_iterate_scaled (n k : ℕ) :
    2 ^ k * orbit k n =
      3 ^ (oddCount n k) * n + affineCorrection n k := by
  induction k with
  | zero => simp [affineCorrection]
  | succ k ih =>
      have hstep :
          2 * orbit (k + 1) n =
            3 ^ (parityBit n k : ℕ) * orbit k n +
              (parityBit n k : ℕ) := by
        rw [orbit_succ, two_mul_shortcut]
        rfl
      calc
        2 ^ (k + 1) * orbit (k + 1) n =
            2 ^ k * (2 * orbit (k + 1) n) := by
              rw [pow_succ]
              ring
        _ = 2 ^ k *
            (3 ^ (parityBit n k : ℕ) * orbit k n +
              (parityBit n k : ℕ)) := by rw [hstep]
        _ = 3 ^ (parityBit n k : ℕ) * (2 ^ k * orbit k n) +
              (parityBit n k : ℕ) * 2 ^ k := by ring
        _ = 3 ^ (parityBit n k : ℕ) *
              (3 ^ (oddCount n k) * n + affineCorrection n k) +
              (parityBit n k : ℕ) * 2 ^ k := by rw [ih]
        _ = 3 ^ (oddCount n (k + 1)) * n +
              affineCorrection n (k + 1) := by
                rw [oddCount_succ, affineCorrection_succ, pow_add]
                ring

/-- The correction term in the rational normalization printed in the paper. -/
def affineCorrectionQ (n k : ℕ) : ℚ :=
  ∑ i ∈ Finset.range k,
    ((parityBit n i : ℕ) : ℚ) *
      (3 : ℚ) ^ (oddCount n k - oddCount n (i + 1)) /
        (2 : ℚ) ^ (k - i)

theorem affineCorrection_cast_div (n k : ℕ) :
    (affineCorrection n k : ℚ) / (2 : ℚ) ^ k = affineCorrectionQ n k := by
  unfold affineCorrection affineCorrectionQ
  push_cast
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  have hik : i ≤ k := by
    exact Nat.le_of_lt (Finset.mem_range.mp hi)
  have hk : k = i + (k - i) := by omega
  rw [hk, pow_add]
  field_simp
  simp

/-- Exact affine iteration in the literal rational form used by the manuscript. -/
theorem exact_affine_iterate (n k : ℕ) :
    (orbit k n : ℚ) =
      (3 : ℚ) ^ (oddCount n k) / (2 : ℚ) ^ k * (n : ℚ) +
        affineCorrectionQ n k := by
  rw [← affineCorrection_cast_div]
  rw [div_mul_eq_mul_div, ← add_div]
  have hpow : (2 : ℚ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
  apply (eq_div_iff hpow).2
  have hscaled :
      (2 : ℚ) ^ k * (orbit k n : ℚ) =
        (3 : ℚ) ^ (oddCount n k) * (n : ℚ) +
          (affineCorrection n k : ℚ) := by
    exact_mod_cast exact_affine_iterate_scaled n k
  simpa [mul_comm] using hscaled

/-- Real-valued exact affine iteration, used by the analytic barrier and
bootstrap layers. -/
theorem exact_affine_iterate_real (n k : ℕ) :
    (orbit k n : ℝ) =
      (3 : ℝ) ^ (oddCount n k) / (2 : ℝ) ^ k * (n : ℝ) +
        ∑ i ∈ Finset.range k,
          ((parityBit n i : ℕ) : ℝ) *
            (3 : ℝ) ^ (oddCount n k - oddCount n (i + 1)) /
              (2 : ℝ) ^ (k - i) := by
  have hcorrection :
      (affineCorrection n k : ℝ) / (2 : ℝ) ^ k =
        ∑ i ∈ Finset.range k,
          ((parityBit n i : ℕ) : ℝ) *
            (3 : ℝ) ^ (oddCount n k - oddCount n (i + 1)) /
              (2 : ℝ) ^ (k - i) := by
    unfold affineCorrection
    push_cast
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i hi
    have hik : i ≤ k := by
      exact Nat.le_of_lt (Finset.mem_range.mp hi)
    have hk : k = i + (k - i) := by omega
    rw [hk, pow_add]
    field_simp
    simp
  rw [← hcorrection]
  rw [div_mul_eq_mul_div, ← add_div]
  have hpow : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
  apply (eq_div_iff hpow).2
  have hscaled :
      (2 : ℝ) ^ k * (orbit k n : ℝ) =
        (3 : ℝ) ^ (oddCount n k) * (n : ℝ) +
          (affineCorrection n k : ℝ) := by
    exact_mod_cast exact_affine_iterate_scaled n k
  simpa [mul_comm] using hscaled

end FirstPassageLinearTransport

end

/- From FirstPassageLinearTransport.Density.lean. -/
section

/-
Copyright (c) 2026 Idris Ali Shaik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Idris Ali Shaik
-/



/-!
# Quantitative density bridges

Reusable dyadic shell-to-prefix counting for the V2 `PowerDense` convention.
This is source-adapted from CET's generic density layer and imports no CET
module.
-/

namespace FirstPassageLinearTransport

open scoped Real

noncomputable section

theorem PowerDense.C_pos {S : Set ℕ} {C D : ℝ}
    (h : PowerDense S C D) : 0 < C := h.1

theorem PowerDense.D_pos {S : Set ℕ} {C D : ℝ}
    (h : PowerDense S C D) : 0 < D := h.2.1

theorem PowerDense.D_le_one {S : Set ℕ} {C D : ℝ}
    (h : PowerDense S C D) : D ≤ 1 := h.2.2.1

theorem PowerDense.bad_bound {S : Set ℕ} {C D : ℝ}
    (h : PowerDense S C D) (X : ℕ) (hX : 1 ≤ X) :
    (badCount S X : ℝ) ≤ C * (X : ℝ) ^ (1 - D) :=
  h.2.2.2 X hX

theorem PowerDense.mono_constant {S : Set ℕ} {C C' D : ℝ}
    (h : PowerDense S C D) (hCC' : C ≤ C') :
    PowerDense S C' D := by
  refine ⟨lt_of_lt_of_le h.C_pos hCC', h.D_pos, h.D_le_one, ?_⟩
  intro X hX
  exact (h.bad_bound X hX).trans
    (mul_le_mul_of_nonneg_right hCC'
      (Real.rpow_nonneg (by positivity) _))

theorem PowerDense.degrade_exponent {S : Set ℕ} {C D D' : ℝ}
    (h : PowerDense S C D) (hD' : 0 < D') (hD'D : D' ≤ D) :
    PowerDense S C D' := by
  refine ⟨h.C_pos, hD', hD'D.trans h.D_le_one, ?_⟩
  intro X hX
  have hXR : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hpow : (X : ℝ) ^ (1 - D) ≤ (X : ℝ) ^ (1 - D') :=
    Real.rpow_le_rpow_of_exponent_le hXR (by linarith)
  exact (h.bad_bound X hX).trans
    (mul_le_mul_of_nonneg_left hpow h.C_pos.le)

theorem PowerDense.mono_set {S T : Set ℕ} {C D : ℝ}
    (h : PowerDense S C D) (hST : S ⊆ T) :
    PowerDense T C D := by
  classical
  refine ⟨h.C_pos, h.D_pos, h.D_le_one, ?_⟩
  intro X hX
  have hsub :
      ((Finset.Icc 1 X).filter fun n => n ∉ T) ⊆
        ((Finset.Icc 1 X).filter fun n => n ∉ S) := by
    intro n hn
    simp only [Finset.mem_filter] at hn ⊢
    exact ⟨hn.1, fun hnS => hn.2 (hST hnS)⟩
  have hcard : badCount T X ≤ badCount S X := by
    unfold badCount
    exact Finset.card_le_card hsub
  have hcardR : (badCount T X : ℝ) ≤ (badCount S X : ℝ) := by
    exact_mod_cast hcard
  exact hcardR.trans (h.bad_bound X hX)

/-- Every positive power-saving exceptional-count estimate implies natural
density one. -/
theorem PowerDense.naturalDensityOne {S : Set ℕ} {C D : ℝ}
    (h : PowerDense S C D) : NaturalDensityOne S := by
  have hpow : Filter.Tendsto (fun X : ℕ => (X : ℝ) ^ (-D))
      Filter.atTop (nhds 0) := by
    exact (tendsto_rpow_neg_atTop h.D_pos).comp
      tendsto_natCast_atTop_atTop
  have hupper : ∀ᶠ X : ℕ in Filter.atTop,
      (badCount S X : ℝ) / X ≤ C * (X : ℝ) ^ (-D) := by
    filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with X hX
    have hXR : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
    have hbad := h.bad_bound X hX
    calc
      (badCount S X : ℝ) / X ≤
          (C * (X : ℝ) ^ (1 - D)) / X :=
        div_le_div_of_nonneg_right hbad hXR.le
      _ = C * (X : ℝ) ^ (-D) := by
        rw [show (1 : ℝ) - D = 1 + (-D) by ring,
          Real.rpow_add hXR, Real.rpow_one]
        field_simp
  have hnonneg : ∀ X : ℕ, 0 ≤ (badCount S X : ℝ) / X := by
    intro X
    positivity
  unfold NaturalDensityOne
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds (by
      simpa using (tendsto_const_nhds.mul hpow :
        Filter.Tendsto (fun X : ℕ => C * (X : ℝ) ^ (-D))
          Filter.atTop (nhds (C * 0))))
  · filter_upwards with X
    exact hnonneg X
  · exact hupper

/-- Nonmembers of `S` in the `M`-th dyadic shell. -/
noncomputable def shellBad (S : Set ℕ) (M : ℕ) : Finset ℕ := by
  classical
  exact (dyadicShell M).filter (fun n => n ∉ S)

/-- Nonmembers of `S` in the positive prefix `[1,X]`. -/
noncomputable def prefixBad (S : Set ℕ) (X : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 X).filter (fun n => n ∉ S)

@[simp] theorem mem_prefixBad {S : Set ℕ} {X n : ℕ} :
    n ∈ prefixBad S X ↔ 1 ≤ n ∧ n ≤ X ∧ n ∉ S := by
  classical
  simp [prefixBad, and_assoc]

/-- Every positive bad integer up to `X` lies in a shell of index at most
`Nat.log 2 X`. -/
theorem badCount_subset_biUnion (S : Set ℕ) (X : ℕ) :
    prefixBad S X ⊆
      (Finset.range (Nat.log 2 X + 1)).biUnion (shellBad S) := by
  classical
  intro n hn
  rw [mem_prefixBad] at hn
  obtain ⟨hn1, hnX, hnS⟩ := hn
  have hn0 : n ≠ 0 := by omega
  refine Finset.mem_biUnion.2 ⟨Nat.log 2 n, ?_, ?_⟩
  · exact Finset.mem_range.2
      (Nat.lt_succ_of_le (Nat.log_mono_right hnX))
  · rw [shellBad, Finset.mem_filter, mem_dyadicShell]
    exact ⟨⟨Nat.pow_log_le_self 2 hn0,
      Nat.lt_pow_succ_log_self (by norm_num) n⟩, hnS⟩

theorem badCount_le_shell_sum (S : Set ℕ) (X : ℕ) :
    badCount S X ≤
      ∑ M ∈ Finset.range (Nat.log 2 X + 1), (shellBad S M).card := by
  classical
  unfold badCount
  calc
    ((Finset.Icc 1 X).filter fun n => n ∉ S).card ≤
        ((Finset.range (Nat.log 2 X + 1)).biUnion (shellBad S)).card :=
      Finset.card_le_card (by
        simpa [prefixBad] using badCount_subset_biUnion S X)
    _ ≤ ∑ M ∈ Finset.range (Nat.log 2 X + 1), (shellBad S M).card :=
      Finset.card_biUnion_le

theorem shellBad_card_le_badCount (S : Set ℕ) (M : ℕ) :
    (shellBad S M).card ≤ badCount S (2 ^ (M + 1)) := by
  classical
  unfold badCount
  apply Finset.card_le_card
  intro n hn
  rw [shellBad, Finset.mem_filter, mem_dyadicShell] at hn
  simp only [Finset.mem_filter, Finset.mem_Icc]
  have hnpos : 1 ≤ n := by
    have hp : 0 < 2 ^ M := by positivity
    omega
  exact ⟨⟨hnpos, hn.1.2.le⟩, hn.2⟩

/-- Shell-to-global power-density transport. -/
theorem powerDense_of_shell_bound
    {S : Set ℕ} {K c : ℝ}
    (hK : 0 < K) (hc : 0 < c) (hclt : c < Real.log 2)
    (hshell : ∀ M : ℕ,
      ((shellBad S M).card : ℝ) ≤
        K * Real.exp (-c * M) * (2 : ℝ) ^ M) :
    PowerDense S
      (2 * K / (2 * Real.exp (-c) - 1))
      (c / Real.log 2) := by
  classical
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set r : ℝ := 2 * Real.exp (-c) with hr_def
  have hr1 : 1 < r := by
    have h2 : Real.exp (-Real.log 2) = (2 : ℝ)⁻¹ := by
      rw [Real.exp_neg, Real.exp_log (by norm_num)]
    have h : Real.exp (-Real.log 2) < Real.exp (-c) :=
      Real.exp_lt_exp.2 (by linarith)
    rw [h2] at h
    rw [hr_def]
    linarith
  have hrm1 : 0 < r - 1 := by linarith
  refine ⟨by positivity, by positivity, ?_, ?_⟩
  · rw [div_le_one hlog2]
    exact le_of_lt hclt
  intro X hX
  have hXpos : 0 < X := by omega
  set L := Nat.log 2 X with hL_def
  have hsum := badCount_le_shell_sum S X
  have hsumR :
      (badCount S X : ℝ) ≤
        ∑ M ∈ Finset.range (L + 1), ((shellBad S M).card : ℝ) := by
    exact_mod_cast hsum
  have hgeom :
      ∑ M ∈ Finset.range (L + 1), ((shellBad S M).card : ℝ) ≤
        K * ∑ M ∈ Finset.range (L + 1), r ^ M := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro M _
    have hrw : K * r ^ M =
        K * Real.exp (-c * M) * (2 : ℝ) ^ M := by
      rw [hr_def, mul_pow, ← Real.exp_nat_mul]
      ring_nf
    rw [hrw]
    exact hshell M
  have hgs :
      ∑ M ∈ Finset.range (L + 1), r ^ M =
        (r ^ (L + 1) - 1) / (r - 1) :=
    geom_sum_eq (by linarith) _
  have hgs' :
      ∑ M ∈ Finset.range (L + 1), r ^ M ≤
        r ^ (L + 1) / (r - 1) := by
    rw [hgs]
    gcongr
    linarith
  have hXL : (2 : ℝ) ^ L ≤ (X : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 hXpos.ne'
  have hLX : (X : ℝ) < 2 ^ (L + 1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num) X
  have hXRpos : (0 : ℝ) < X := by exact_mod_cast hXpos
  have hpow2 : (2 : ℝ) ^ (L + 1) ≤ 2 * X := by
    rw [pow_succ]
    nlinarith [hXL]
  have hexp :
      Real.exp (-c) ^ (L + 1) ≤
        (X : ℝ) ^ (-(c / Real.log 2)) := by
    have hlnX : Real.log X ≤ ((L : ℝ) + 1) * Real.log 2 := by
      have h := Real.log_le_log hXRpos (le_of_lt hLX)
      rwa [Real.log_pow, Nat.cast_add, Nat.cast_one] at h
    rw [← Real.exp_nat_mul, Real.rpow_def_of_pos hXRpos]
    apply Real.exp_le_exp.2
    have hmul :
        c / Real.log 2 * Real.log X ≤ ((L : ℝ) + 1) * c := by
      have h := mul_le_mul_of_nonneg_left hlnX
        (le_of_lt (div_pos hc hlog2))
      calc
        c / Real.log 2 * Real.log X ≤
            c / Real.log 2 * (((L : ℝ) + 1) * Real.log 2) := h
        _ = ((L : ℝ) + 1) * c := by field_simp
    push_cast
    nlinarith [hmul]
  have hrL :
      r ^ (L + 1) ≤
        2 * X * (X : ℝ) ^ (-(c / Real.log 2)) := by
    rw [hr_def, mul_pow]
    calc
      (2 : ℝ) ^ (L + 1) * Real.exp (-c) ^ (L + 1) ≤
          (2 * X) * Real.exp (-c) ^ (L + 1) :=
        mul_le_mul_of_nonneg_right hpow2 (by positivity)
      _ ≤ (2 * X) * (X : ℝ) ^ (-(c / Real.log 2)) := by
        exact mul_le_mul_of_nonneg_left hexp (by positivity)
  have hXrpow :
      (X : ℝ) * (X : ℝ) ^ (-(c / Real.log 2)) =
        (X : ℝ) ^ (1 - c / Real.log 2) := by
    rw [show (1 : ℝ) - c / Real.log 2 =
        1 + -(c / Real.log 2) by ring,
      Real.rpow_add hXRpos, Real.rpow_one]
  calc
    (badCount S X : ℝ) ≤ K * ∑ M ∈ Finset.range (L + 1), r ^ M :=
      hsumR.trans hgeom
    _ ≤ K * (r ^ (L + 1) / (r - 1)) :=
      mul_le_mul_of_nonneg_left hgs' hK.le
    _ ≤ K * ((2 * X * (X : ℝ) ^ (-(c / Real.log 2))) /
          (r - 1)) := by gcongr
    _ = 2 * K / (r - 1) *
          ((X : ℝ) * (X : ℝ) ^ (-(c / Real.log 2))) := by
      field_simp
    _ = 2 * K / (r - 1) * (X : ℝ) ^ (1 - c / Real.log 2) := by
      rw [hXrpow]

end

end FirstPassageLinearTransport

end

/- From FirstPassageLinearTransport.Barrier.lean. -/
section

/-
Copyright (c) 2026 Idris Ali Shaik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Idris Ali Shaik
-/







/-!
# Maximal parity barrier

This is the finite pruned-tree cosh-potential proof of the maximal Boolean
barrier estimate, together with the exact adapter from the V2 parity-vector
bijection to Boolean words.
It is source-adapted from the independent maximal-barrier component of CET;
no CET module is imported.
-/

namespace FirstPassageLinearTransport

open scoped BigOperators

/-- A Boolean parity digit as a centered walk increment in `{-1,1}`. -/
def boolWalkStep (b : Bool) : ℤ :=
  if b then 1 else -1

@[simp] theorem boolWalkStep_false : boolWalkStep false = -1 := rfl
@[simp] theorem boolWalkStep_true : boolWalkStep true = 1 := rfl

/-- Whether a continuation hits the open absolute barrier `a`, including the
current position among the inspected vertices. -/
def hitsBarrierFrom (a : ℝ) :
    (r : ℕ) → ℤ → (Fin r → Bool) → Prop
  | 0, y, _ => a < |(y : ℝ)|
  | r + 1, y, v =>
      a < |(y : ℝ)| ∨
        hitsBarrierFrom a r (y + boolWalkStep (v 0))
          (fun i => v i.succ)

/-- Exact number of `r`-bit continuations that hit the barrier. -/
noncomputable def barrierHitCount (a : ℝ) (r : ℕ) (y : ℤ) : ℕ := by
  classical
  exact (Finset.univ.filter (hitsBarrierFrom a r y)).card

theorem hitsBarrierFrom_of_bad {a : ℝ} {r : ℕ} {y : ℤ}
    (hy : a < |(y : ℝ)|) (v : Fin r → Bool) :
    hitsBarrierFrom a r y v := by
  cases r <;> simp [hitsBarrierFrom, hy]

theorem barrierHitCount_of_bad {a : ℝ} {r : ℕ} {y : ℤ}
    (hy : a < |(y : ℝ)|) :
    barrierHitCount a r y = 2 ^ r := by
  classical
  rw [barrierHitCount]
  have hfilter :
      Finset.univ.filter (hitsBarrierFrom a r y) = Finset.univ := by
    exact Finset.filter_eq_self.mpr (fun v _ => hitsBarrierFrom_of_bad hy v)
  rw [hfilter]
  simp

/-- On a safe current state, expose the first bit of a hitting word. -/
noncomputable def safeHitSuccEquiv {a : ℝ} {r : ℕ} {y : ℤ}
    (hy : ¬a < |(y : ℝ)|) :
    {v : Fin (r + 1) → Bool // hitsBarrierFrom a (r + 1) y v} ≃
      Σ b : Bool,
        {w : Fin r → Bool //
          hitsBarrierFrom a r (y + boolWalkStep b) w} :=
  ((Fin.consEquiv (fun _ : Fin (r + 1) => Bool)).symm.subtypeEquiv (fun v => by
      change
        hitsBarrierFrom a (r + 1) y v ↔
          hitsBarrierFrom a r (y + boolWalkStep (v 0))
            (fun i => v i.succ)
      simp [hitsBarrierFrom, hy])).trans
    (Equiv.subtypeProdEquivSigmaSubtype
      (fun b w => hitsBarrierFrom a r (y + boolWalkStep b) w))

theorem barrierHitCount_succ_of_safe {a : ℝ} {r : ℕ} {y : ℤ}
    (hy : ¬a < |(y : ℝ)|) :
    barrierHitCount a (r + 1) y =
      barrierHitCount a r (y - 1) + barrierHitCount a r (y + 1) := by
  classical
  have hc :
      Fintype.card
          {v : Fin (r + 1) → Bool // hitsBarrierFrom a (r + 1) y v} =
        Fintype.card
          (Σ b : Bool,
            {w : Fin r → Bool //
              hitsBarrierFrom a r (y + boolWalkStep b) w}) :=
    Fintype.card_congr (safeHitSuccEquiv (r := r) hy)
  rw [Fintype.card_sigma, Fintype.sum_bool] at hc
  have hcard (s : ℕ) (z : ℤ) :
      Fintype.card {v : Fin s → Bool // hitsBarrierFrom a s z v} =
        barrierHitCount a s z := by
    rw [barrierHitCount, Fintype.card_subtype]
  rw [hcard, hcard, hcard] at hc
  simpa [sub_eq_add_neg, add_comm] using hc

theorem cosh_int_children (θ : ℝ) (y : ℤ) :
    Real.cosh (θ * ((y - 1 : ℤ) : ℝ)) +
        Real.cosh (θ * ((y + 1 : ℤ) : ℝ)) =
      2 * Real.cosh (θ * (y : ℝ)) * Real.cosh θ := by
  rw [show θ * ((y - 1 : ℤ) : ℝ) = θ * (y : ℝ) - θ by push_cast; ring]
  rw [show θ * ((y + 1 : ℤ) : ℝ) = θ * (y : ℝ) + θ by push_cast; ring]
  rw [Real.cosh_sub, Real.cosh_add]
  ring

private theorem cosh_barrier_le_position {a θ : ℝ} {y : ℤ}
    (ha : 0 ≤ a) (hθ : 0 ≤ θ) (hy : a < |(y : ℝ)|) :
    Real.cosh (θ * a) ≤ Real.cosh (θ * (y : ℝ)) := by
  rw [Real.cosh_le_cosh]
  rw [abs_mul, abs_mul, abs_of_nonneg hθ, abs_of_nonneg ha]
  exact mul_le_mul_of_nonneg_left (le_of_lt hy) hθ

/-- Finite pruned-tree cosh potential. -/
theorem barrierHitCount_mul_cosh_le
    (a θ : ℝ) (r : ℕ) (y : ℤ) (ha : 0 ≤ a) (hθ : 0 ≤ θ) :
    (barrierHitCount a r y : ℝ) * Real.cosh (θ * a) ≤
      (2 : ℝ) ^ r * Real.cosh (θ * (y : ℝ)) * Real.cosh θ ^ r := by
  induction r generalizing y with
  | zero =>
      by_cases hy : a < |(y : ℝ)|
      · rw [barrierHitCount_of_bad hy]
        simp only [pow_zero, Nat.cast_one, one_mul, mul_one]
        exact cosh_barrier_le_position ha hθ hy
      · simp [barrierHitCount, hitsBarrierFrom, hy, (Real.cosh_pos _).le]
  | succ r ihr =>
      by_cases hy : a < |(y : ℝ)|
      · rw [barrierHitCount_of_bad hy]
        have hcosh := cosh_barrier_le_position ha hθ hy
        have hpow : (1 : ℝ) ≤ Real.cosh θ ^ (r + 1) :=
          one_le_pow₀ (Real.one_le_cosh θ)
        have hcast : (((2 ^ (r + 1) : ℕ) : ℝ)) = (2 : ℝ) ^ (r + 1) := by
          norm_num
        calc
          ((2 ^ (r + 1) : ℕ) : ℝ) * Real.cosh (θ * a)
              ≤ (2 : ℝ) ^ (r + 1) * Real.cosh (θ * (y : ℝ)) := by
                rw [hcast]
                exact mul_le_mul_of_nonneg_left hcosh (by positivity)
          _ ≤ (2 : ℝ) ^ (r + 1) * Real.cosh (θ * (y : ℝ)) *
                Real.cosh θ ^ (r + 1) := by
              have hnonneg :
                  0 ≤ (2 : ℝ) ^ (r + 1) * Real.cosh (θ * (y : ℝ)) := by
                positivity
              simpa only [mul_one] using
                mul_le_mul_of_nonneg_left hpow hnonneg
      · rw [barrierHitCount_succ_of_safe hy]
        push_cast
        have hminus := ihr (y := y - 1)
        have hplus := ihr (y := y + 1)
        calc
          ((barrierHitCount a r (y - 1) : ℝ) +
                (barrierHitCount a r (y + 1) : ℝ)) * Real.cosh (θ * a) =
              (barrierHitCount a r (y - 1) : ℝ) * Real.cosh (θ * a) +
                (barrierHitCount a r (y + 1) : ℝ) * Real.cosh (θ * a) := by
                  ring
          _ ≤ (2 : ℝ) ^ r * Real.cosh (θ * ((y - 1 : ℤ) : ℝ)) *
                  Real.cosh θ ^ r +
                (2 : ℝ) ^ r * Real.cosh (θ * ((y + 1 : ℤ) : ℝ)) *
                  Real.cosh θ ^ r := add_le_add hminus hplus
          _ = (2 : ℝ) ^ (r + 1) * Real.cosh (θ * (y : ℝ)) *
                Real.cosh θ ^ (r + 1) := by
              calc
                _ = (2 : ℝ) ^ r *
                      (Real.cosh (θ * ((y - 1 : ℤ) : ℝ)) +
                        Real.cosh (θ * ((y + 1 : ℤ) : ℝ))) *
                      Real.cosh θ ^ r := by ring
                _ = (2 : ℝ) ^ r *
                      (2 * Real.cosh (θ * (y : ℝ)) * Real.cosh θ) *
                      Real.cosh θ ^ r := by rw [cosh_int_children]
                _ = _ := by rw [pow_succ, pow_succ]; ring

theorem barrierHitCount_le_chernoff
    (a θ : ℝ) (r : ℕ) (ha : 0 ≤ a) (hθ : 0 ≤ θ) :
    (barrierHitCount a r 0 : ℝ) ≤
      (2 : ℝ) ^ (r + 1) *
        Real.exp (((r : ℝ) * θ ^ 2 / 2) - θ * a) := by
  have hpot := barrierHitCount_mul_cosh_le a θ r 0 ha hθ
  have hlower : Real.exp (θ * a) / 2 ≤ Real.cosh (θ * a) := by
    rw [Real.cosh_eq]
    nlinarith [Real.exp_pos (-(θ * a))]
  have hleft :
      (barrierHitCount a r 0 : ℝ) * (Real.exp (θ * a) / 2) ≤
        (barrierHitCount a r 0 : ℝ) * Real.cosh (θ * a) :=
    mul_le_mul_of_nonneg_left hlower (by positivity)
  have hcoshpow :
      Real.cosh θ ^ r ≤ Real.exp ((r : ℝ) * (θ ^ 2 / 2)) := by
    calc
      Real.cosh θ ^ r ≤ Real.exp (θ ^ 2 / 2) ^ r :=
        pow_le_pow_left₀ (Real.cosh_pos θ).le
          (Real.cosh_le_exp_half_sq θ) r
      _ = Real.exp ((r : ℝ) * (θ ^ 2 / 2)) := by
        rw [← Real.exp_nat_mul]
  have hmain :
      (barrierHitCount a r 0 : ℝ) * (Real.exp (θ * a) / 2) ≤
        (2 : ℝ) ^ r * Real.exp ((r : ℝ) * (θ ^ 2 / 2)) := by
    calc
      _ ≤ (barrierHitCount a r 0 : ℝ) * Real.cosh (θ * a) := hleft
      _ ≤ (2 : ℝ) ^ r * Real.cosh (θ * (0 : ℝ)) * Real.cosh θ ^ r := by
        simpa only [Int.cast_zero] using hpot
      _ = (2 : ℝ) ^ r * Real.cosh θ ^ r := by norm_num
      _ ≤ (2 : ℝ) ^ r * Real.exp ((r : ℝ) * (θ ^ 2 / 2)) :=
        mul_le_mul_of_nonneg_left hcoshpow (by positivity)
  have hmul :
      (barrierHitCount a r 0 : ℝ) * Real.exp (θ * a) ≤
        2 * ((2 : ℝ) ^ r * Real.exp ((r : ℝ) * (θ ^ 2 / 2))) := by
    nlinarith
  have hdiv :
      (barrierHitCount a r 0 : ℝ) ≤
        (2 * ((2 : ℝ) ^ r * Real.exp ((r : ℝ) * (θ ^ 2 / 2)))) /
          Real.exp (θ * a) :=
    (le_div_iff₀ (Real.exp_pos (θ * a))).2 (by simpa [mul_comm] using hmul)
  calc
    (barrierHitCount a r 0 : ℝ) ≤
        (2 * ((2 : ℝ) ^ r * Real.exp ((r : ℝ) * (θ ^ 2 / 2)))) /
          Real.exp (θ * a) := hdiv
    _ = (2 : ℝ) ^ (r + 1) *
          Real.exp (((r : ℝ) * θ ^ 2 / 2) - θ * a) := by
      rw [Real.exp_sub]
      ring

/-- Optimized two-sided maximal Boolean-walk estimate. -/
theorem barrierHitCount_le_exp
    (h : ℝ) (M : ℕ) (hh : 0 ≤ h) (hM : 0 < M) :
    (barrierHitCount (2 * h) M 0 : ℝ) ≤
      (2 : ℝ) ^ (M + 1) * Real.exp (-(2 * h ^ 2 / (M : ℝ))) := by
  have hMreal : 0 < (M : ℝ) := by exact_mod_cast hM
  have hchernoff :=
    barrierHitCount_le_chernoff (2 * h) (2 * h / (M : ℝ)) M
      (by positivity) (by positivity)
  convert hchernoff using 1
  all_goals field_simp
  all_goals ring

/-- Convert the V2 `Fin 2` parity word to the Boolean word used by the finite
barrier count. -/
def boolParityCode (M : ℕ) (n : Fin (2 ^ M)) : Fin M → Bool :=
  fun i => finTwoEquiv (parityCode M n i)

/-- Boolean form of the exact parity-vector bijection. -/
noncomputable def boolParityEquiv (M : ℕ) :
    Fin (2 ^ M) ≃ (Fin M → Bool) :=
  (parityEquiv M).trans (Equiv.piCongrRight fun _ => finTwoEquiv)

@[simp] theorem boolParityEquiv_apply (M : ℕ) (n : Fin (2 ^ M)) :
    boolParityEquiv M n = boolParityCode M n := rfl

/-- Bad residues in one complete parity block. -/
noncomputable def barrierResidues (M : ℕ) (h : ℝ) :
    Finset (Fin (2 ^ M)) := by
  classical
  exact Finset.univ.filter
    (fun x => hitsBarrierFrom (2 * h) M 0 (boolParityCode M x))

/-- The parity bijection restricted to the barrier-hitting residues. -/
noncomputable def barrierResidueEquiv (M : ℕ) (h : ℝ) :
    {x : Fin (2 ^ M) //
      hitsBarrierFrom (2 * h) M 0 (boolParityCode M x)} ≃
      {v : Fin M → Bool // hitsBarrierFrom (2 * h) M 0 v} :=
  (boolParityEquiv M).subtypeEquiv (fun x => by
    rw [boolParityEquiv_apply])

theorem card_barrierResidues (M : ℕ) (h : ℝ) :
    (barrierResidues M h).card = barrierHitCount (2 * h) M 0 := by
  classical
  have hc := Fintype.card_congr (barrierResidueEquiv M h)
  simpa [barrierResidues, barrierHitCount, Fintype.card_subtype] using hc

/-- The Boolean parity word of an arbitrary natural starting value. -/
def boolParityWord (M n : ℕ) : Fin M → Bool :=
  fun i => finTwoEquiv (parityBit n i)

theorem boolParityWord_congr {M n n' : ℕ}
    (h : n ≡ n' [MOD 2 ^ M]) :
    boolParityWord M n = boolParityWord M n' := by
  exact congrArg (fun f : Fin M → Fin 2 => fun i => finTwoEquiv (f i))
    (parityPrefix_congr h)

theorem boolParityWord_mod (M n : ℕ) :
    boolParityWord M (n % (2 ^ M)) = boolParityWord M n := by
  apply boolParityWord_congr
  show n % 2 ^ M % 2 ^ M = n % 2 ^ M
  exact Nat.mod_mod _ _

@[simp] theorem boolParityCode_eq_word (M : ℕ) (n : Fin (2 ^ M)) :
    boolParityCode M n = boolParityWord M n := rfl

/-- A predicate on one complete residue block has the same cardinality on
the corresponding dyadic shell. -/
theorem card_dyadicShell_filter_mod_mem
    (M : ℕ) (S : Finset (Fin (2 ^ M))) :
    ((dyadicShell M).filter
      (fun n =>
        (⟨n % (2 ^ M), Nat.mod_lt _ (pow_pos (by omega) _)⟩ :
          Fin (2 ^ M)) ∈ S)).card = S.card := by
  classical
  let q := 2 ^ M
  have hq : 0 < q := pow_pos (by omega) _
  apply Finset.card_bij
      (fun n hn =>
        (⟨n - q, by
          have hnShell := (Finset.mem_filter.mp hn).1
          have hnBounds := mem_dyadicShell.mp hnShell
          have hupper : n < q + q := by
            dsimp [q]
            simpa [pow_succ, Nat.mul_comm, Nat.two_mul] using hnBounds.2
          omega⟩ : Fin q))
  · intro n hn
    have hnS := (Finset.mem_filter.mp hn).2
    have hnShell := (Finset.mem_filter.mp hn).1
    have hnLower := (mem_dyadicShell.mp hnShell).1
    have hnEq : q + (n - q) = n := Nat.add_sub_of_le hnLower
    have hmod : n % q = n - q := by
      calc
        n % q = (q + (n - q)) % q := by rw [hnEq]
        _ = (n - q) % q := by simp [Nat.add_mod]
        _ = n - q := Nat.mod_eq_of_lt (by
          have hnBounds := mem_dyadicShell.mp hnShell
          have hupper : n < q + q := by
            dsimp [q]
            simpa [pow_succ, Nat.mul_comm, Nat.two_mul] using hnBounds.2
          omega)
    simpa [q, hmod] using hnS
  · intro n hn m hm hnm
    have hnLower := (mem_dyadicShell.mp (Finset.mem_filter.mp hn).1).1
    have hmLower := (mem_dyadicShell.mp (Finset.mem_filter.mp hm).1).1
    have hval : n - q = m - q := congrArg Fin.val hnm
    omega
  · intro x hx
    refine ⟨q + (x : ℕ), ?_, ?_⟩
    · simp only [Finset.mem_filter]
      constructor
      · rw [mem_dyadicShell]
        constructor
        · dsimp [q]
          omega
        · have hxlt := x.isLt
          dsimp [q] at hxlt ⊢
          rw [pow_succ]
          omega
      · have hmod : (q + (x : ℕ)) % q = (x : ℕ) := by
          simp [Nat.add_mod, Nat.mod_eq_of_lt x.isLt]
        simpa [q, hmod] using hx
    · apply Fin.ext
      simp

/-- Shell points whose actual shortcut parity word hits the barrier. -/
noncomputable def shellBarrierHit (M : ℕ) (h : ℝ) : Finset ℕ := by
  classical
  exact (dyadicShell M).filter
    (fun n => hitsBarrierFrom (2 * h) M 0 (boolParityWord M n))

theorem card_shellBarrierHit (M : ℕ) (h : ℝ) :
    (shellBarrierHit M h).card = barrierHitCount (2 * h) M 0 := by
  classical
  have heq :
      shellBarrierHit M h =
        (dyadicShell M).filter
          (fun n =>
            (⟨n % (2 ^ M), Nat.mod_lt _ (pow_pos (by omega) _)⟩ :
              Fin (2 ^ M)) ∈ barrierResidues M h) := by
    ext n
    simp only [shellBarrierHit, barrierResidues, Finset.mem_filter,
      Finset.mem_univ, true_and]
    exact and_congr_right (fun _ => by
      rw [boolParityCode_eq_word, boolParityWord_mod])
  rw [heq, card_dyadicShell_filter_mod_mem, card_barrierResidues]

theorem boolWalkStep_finTwo (b : Fin 2) :
    boolWalkStep (finTwoEquiv b) = 2 * (b : ℤ) - 1 := by
  fin_cases b <;> norm_num [boolWalkStep, finTwoEquiv]

theorem oddCount_succ_shift (H n : ℕ) :
    oddCount n (H + 1) =
      (parityBit n 0 : ℕ) + oddCount (shortcut n) H := by
  calc
    oddCount n (H + 1) =
        (parityBit n 0 : ℕ) +
          ∑ i ∈ Finset.range H, (parityBit n (i + 1) : ℕ) := by
      unfold oddCount
      rw [Finset.sum_range_succ']
      ac_rfl
    _ = (parityBit n 0 : ℕ) +
          ∑ i ∈ Finset.range H, (parityBit (shortcut n) i : ℕ) := by
      congr 1
    _ = (parityBit n 0 : ℕ) + oddCount (shortcut n) H := by
      rfl

theorem boolParityWord_tail (r n : ℕ) :
    (fun i : Fin r => boolParityWord (r + 1) n i.succ) =
      boolParityWord r (shortcut n) := by
  funext i
  unfold boolParityWord
  congr 1

/-- Avoiding the recursive barrier keeps every prefix position inside it. -/
theorem prefix_position_le_of_not_hitsBarrier :
    ∀ {r n : ℕ} {a : ℝ} {y : ℤ},
      ¬hitsBarrierFrom a r y (boolParityWord r n) →
      ∀ H : ℕ, H ≤ r →
        |(y : ℝ) + 2 * oddCount n H - H| ≤ a := by
  intro r
  induction r with
  | zero =>
      intro n a y hsafe H hHr
      have hy : ¬a < |(y : ℝ)| := by
        simpa [hitsBarrierFrom] using hsafe
      have hH : H = 0 := by omega
      subst H
      simpa using le_of_not_gt hy
  | succ r ihr =>
      intro n a y hsafe H hHr
      have hdecomp :
          ¬a < |(y : ℝ)| ∧
            ¬hitsBarrierFrom a r
              (y + boolWalkStep (boolParityWord (r + 1) n 0))
              (boolParityWord r (shortcut n)) := by
        have hraw :
            ¬a < |(y : ℝ)| ∧
              ¬hitsBarrierFrom a r
                (y + boolWalkStep (boolParityWord (r + 1) n 0))
                (fun i => boolParityWord (r + 1) n i.succ) := by
          simpa [hitsBarrierFrom] using hsafe
        simpa [boolParityWord_tail] using hraw
      rcases hdecomp with ⟨hy, htail⟩
      cases H with
      | zero => simpa using le_of_not_gt hy
      | succ H =>
          have hHr' : H ≤ r := by omega
          have hchild := ihr htail H hHr'
          rw [oddCount_succ_shift]
          have hstep := boolWalkStep_finTwo (parityBit n 0)
          change
            boolWalkStep (boolParityWord (r + 1) n 0) =
              2 * ((parityBit n 0 : ℕ) : ℤ) - 1 at hstep
          have hstepR :
              (boolWalkStep (boolParityWord (r + 1) n 0) : ℝ) =
                2 * ((parityBit n 0 : ℕ) : ℝ) - 1 := by
            exact_mod_cast hstep
          convert hchild using 1
          all_goals
            push_cast
            rw [hstepR]
            ring

/-- Two-sided parity regularity at every prefix through `M`. -/
def MaximalParityRegular (n M : ℕ) (h : ℝ) : Prop :=
  ∀ H : ℕ, H ≤ M →
    |(oddCount n H : ℝ) - (H : ℝ) / 2| ≤ h

theorem maximalParityRegular_of_not_hitsBarrier {M n : ℕ} {h : ℝ}
    (hgood : ¬hitsBarrierFrom (2 * h) M 0 (boolParityWord M n)) :
    MaximalParityRegular n M h := by
  intro H hHM
  have hp := prefix_position_le_of_not_hitsBarrier hgood H hHM
  have habs :
      |(2 : ℝ) * ((oddCount n H : ℝ) - (H : ℝ) / 2)| ≤ 2 * h := by
    convert hp using 1
    all_goals ring
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at habs
  nlinarith

/-- Shell members that fail two-sided parity regularity. -/
noncomputable def shellMaximalParityBad (M : ℕ) (h : ℝ) : Finset ℕ := by
  classical
  exact (dyadicShell M).filter (fun n => ¬MaximalParityRegular n M h)

theorem shellMaximalParityBad_subset_hit (M : ℕ) (h : ℝ) :
    shellMaximalParityBad M h ⊆ shellBarrierHit M h := by
  classical
  intro n hn
  rw [shellMaximalParityBad, Finset.mem_filter] at hn
  rw [shellBarrierHit, Finset.mem_filter]
  refine ⟨hn.1, ?_⟩
  by_contra hnot
  exact hn.2 (maximalParityRegular_of_not_hitsBarrier hnot)

/-- The shellwise maximal-parity exceptional set obeys the optimized
two-sided Boolean-barrier estimate. -/
theorem card_shellMaximalParityBad_le {M : ℕ} {h : ℝ}
    (hh : 0 ≤ h) (hM : 0 < M) :
    ((shellMaximalParityBad M h).card : ℝ) ≤
      (2 : ℝ) ^ (M + 1) *
        Real.exp (-(2 * h ^ 2 / (M : ℝ))) := by
  have hcard :
      (shellMaximalParityBad M h).card ≤ (shellBarrierHit M h).card :=
    Finset.card_le_card (shellMaximalParityBad_subset_hit M h)
  have hcardR :
      ((shellMaximalParityBad M h).card : ℝ) ≤
        ((shellBarrierHit M h).card : ℝ) := by exact_mod_cast hcard
  rw [card_shellBarrierHit] at hcardR
  exact hcardR.trans (barrierHitCount_le_exp h M hh hM)

end FirstPassageLinearTransport

end

/- From FirstPassageLinearTransport.Envelope.lean. -/
section

/-
Copyright (c) 2026 Idris Ali Shaik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Idris Ali Shaik
-/



/-!
# Maximal-barrier orbit envelope

This module formalizes the deterministic payload of Section 3: a maximal
parity barrier gives a uniform geometric bound for the affine correction and
hence a two-sided orbit envelope.  The geometric argument is source-adapted
from CET, but is connected to V2's independently proved affine iterate.
-/

namespace FirstPassageLinearTransport

open scoped Real BigOperators

noncomputable section

/-- Base-two logarithm of three. -/
def logTwoThree : ℝ := Real.log 3 / Real.log 2

/-- Central exponent `a₀ = log₂(3)/2`. -/
def a0 : ℝ := logTwoThree / 2

/-- Central multiplicative ratio `ρ = sqrt(3)/2`. -/
def rho : ℝ := Real.sqrt 3 / 2

/-- Deterministic central scale `3^(k/2)/2^k`. -/
def centralOrbitScale (k : ℕ) : ℝ :=
  (3 : ℝ) ^ ((k : ℝ) / 2) / (2 : ℝ) ^ k

theorem logTwoThree_pos : 0 < logTwoThree := by
  unfold logTwoThree
  exact div_pos (Real.log_pos (by norm_num)) (Real.log_pos (by norm_num))

theorem logTwoThree_one_lt : 1 < logTwoThree := by
  unfold logTwoThree
  rw [one_lt_div (Real.log_pos (by norm_num : (1 : ℝ) < 2))]
  exact Real.strictMonoOn_log
    (Set.mem_Ioi.mpr (by norm_num : (0 : ℝ) < 2))
    (Set.mem_Ioi.mpr (by norm_num : (0 : ℝ) < 3))
    (by norm_num)

theorem a0_pos : 0 < a0 := by
  unfold a0
  exact div_pos logTwoThree_pos (by norm_num)

theorem rho_pos : 0 < rho := by
  unfold rho
  positivity

theorem rho_lt_one : rho < 1 := by
  unfold rho
  have hs0 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have hs2 : (Real.sqrt 3) ^ 2 = (3 : ℝ) := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  nlinarith

theorem centralOrbitScale_pos (k : ℕ) : 0 < centralOrbitScale k := by
  unfold centralOrbitScale
  positivity

theorem centralOrbitScale_eq_rho_pow (k : ℕ) :
    centralOrbitScale k = rho ^ k := by
  unfold centralOrbitScale rho
  rw [Real.rpow_div_two_eq_sqrt (k : ℝ) (by norm_num),
    Real.rpow_natCast, div_pow]

/-- The `0/1` parity digit as a real number. -/
def parityDigitR (n i : ℕ) : ℝ := (parityBit n i : ℕ)

theorem parityDigitR_nonneg (n i : ℕ) : 0 ≤ parityDigitR n i := by
  unfold parityDigitR
  positivity

theorem parityDigitR_le_one (n i : ℕ) : parityDigitR n i ≤ 1 := by
  unfold parityDigitR
  exact_mod_cast (show (parityBit n i : ℕ) ≤ 1 by omega)

/-- One summand of the paper's normalized correction `r_k(n)`. -/
def normalizedCorrectionTerm (k n i : ℕ) : ℝ :=
  parityDigitR n i /
    ((3 : ℝ) ^ oddCount n (i + 1) * (2 : ℝ) ^ (k - i))

/-- The normalized correction `r_k(n)` from equation (3.3). -/
def normalizedCorrection (k n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range k, normalizedCorrectionTerm k n i

theorem normalizedCorrectionTerm_nonneg (k n i : ℕ) :
    0 ≤ normalizedCorrectionTerm k n i := by
  unfold normalizedCorrectionTerm
  exact div_nonneg (parityDigitR_nonneg n i) (by positivity)

theorem normalizedCorrection_nonneg (k n : ℕ) :
    0 ≤ normalizedCorrection k n := by
  exact Finset.sum_nonneg fun i _ => normalizedCorrectionTerm_nonneg k n i

theorem normalizedCorrectionTerm_mul_pow {k n i : ℕ} (hi : i < k) :
    normalizedCorrectionTerm k n i * (3 : ℝ) ^ oddCount n k =
      parityDigitR n i *
        (3 : ℝ) ^ (oddCount n k - oddCount n (i + 1)) /
          (2 : ℝ) ^ (k - i) := by
  have hmono : oddCount n (i + 1) ≤ oddCount n k :=
    oddCount_mono (by omega)
  have hsplit : oddCount n k =
      oddCount n (i + 1) +
        (oddCount n k - oddCount n (i + 1)) := by omega
  unfold normalizedCorrectionTerm
  rw [hsplit, pow_add]
  field_simp
  simp

/-- V2 exact affine iterate in the normalized correction coordinate used by
the paper. -/
theorem orbit_eq_normalizedCorrection (k n : ℕ) :
    (orbit k n : ℝ) =
      ((n : ℝ) / (2 : ℝ) ^ k + normalizedCorrection k n) *
        (3 : ℝ) ^ oddCount n k := by
  rw [exact_affine_iterate_real]
  unfold normalizedCorrection
  calc
    (3 : ℝ) ^ oddCount n k / (2 : ℝ) ^ k * (n : ℝ) +
          ∑ i ∈ Finset.range k,
            parityDigitR n i *
              (3 : ℝ) ^ (oddCount n k - oddCount n (i + 1)) /
                (2 : ℝ) ^ (k - i) =
        (n : ℝ) / (2 : ℝ) ^ k * (3 : ℝ) ^ oddCount n k +
          ∑ i ∈ Finset.range k,
            normalizedCorrectionTerm k n i *
              (3 : ℝ) ^ oddCount n k := by
      congr 1
      · ring
      · apply Finset.sum_congr rfl
        intro i hi
        exact (normalizedCorrectionTerm_mul_pow
          (Finset.mem_range.mp hi)).symm
    _ = ((n : ℝ) / (2 : ℝ) ^ k + normalizedCorrection k n) *
          (3 : ℝ) ^ oddCount n k := by
      unfold normalizedCorrection
      rw [add_mul, Finset.sum_mul]

theorem oddCount_lower_of_maximalRegular {n M H : ℕ} {h : ℝ}
    (hreg : MaximalParityRegular n M h) (hHM : H ≤ M) :
    (H : ℝ) / 2 - h ≤ oddCount n H := by
  have habs := hreg H hHM
  have hlower := (abs_le.mp habs).1
  linarith

/-- A single normalized correction term is bounded by one term of the fixed
geometric series with ratio `rho`. -/
theorem normalizedCorrectionTerm_scaled_le_maximal
    {n M k i : ℕ} {h : ℝ}
    (hik : i < k) (hkM : k ≤ M)
    (hreg : MaximalParityRegular n M h) :
    normalizedCorrectionTerm k n i * (3 : ℝ) ^ ((k : ℝ) / 2) ≤
      (3 : ℝ) ^ h / 2 * rho ^ (k - 1 - i) := by
  have hiM : i + 1 ≤ M := by omega
  have hS := oddCount_lower_of_maximalRegular hreg hiM
  have hki : k = (i + 1) + (k - 1 - i) := by omega
  have hExp :
      (k : ℝ) / 2 ≤
        oddCount n (i + 1) + h + ((k - 1 - i : ℕ) : ℝ) / 2 := by
    have hkiR :
        (k : ℝ) = (i + 1 : ℕ) + (k - 1 - i : ℕ) := by
      exact_mod_cast hki
    push_cast at hS hkiR
    nlinarith
  have hbase :
      (3 : ℝ) ^ ((k : ℝ) / 2) ≤
        (3 : ℝ) ^ oddCount n (i + 1) *
          (3 : ℝ) ^ h *
          (3 : ℝ) ^ (((k - 1 - i : ℕ) : ℝ) / 2) := by
    calc
      (3 : ℝ) ^ ((k : ℝ) / 2) ≤
          (3 : ℝ) ^
            ((oddCount n (i + 1) : ℝ) + h +
              ((k - 1 - i : ℕ) : ℝ) / 2) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hExp
      _ = (3 : ℝ) ^ oddCount n (i + 1) *
          (3 : ℝ) ^ h *
          (3 : ℝ) ^ (((k - 1 - i : ℕ) : ℝ) / 2) := by
        rw [Real.rpow_add (by norm_num), Real.rpow_add (by norm_num),
          Real.rpow_natCast]
  have hden :
      0 < (3 : ℝ) ^ oddCount n (i + 1) * (2 : ℝ) ^ (k - i) := by
    positivity
  have hraw :
      normalizedCorrectionTerm k n i * (3 : ℝ) ^ ((k : ℝ) / 2) ≤
        (3 : ℝ) ^ h *
          (3 : ℝ) ^ (((k - 1 - i : ℕ) : ℝ) / 2) /
            (2 : ℝ) ^ (k - i) := by
    unfold normalizedCorrectionTerm
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hden).2
    calc
      parityDigitR n i * (3 : ℝ) ^ ((k : ℝ) / 2) ≤
          (3 : ℝ) ^ ((k : ℝ) / 2) := by
        simpa only [one_mul] using
          mul_le_mul_of_nonneg_right (parityDigitR_le_one n i)
            (Real.rpow_nonneg (by norm_num) _)
      _ ≤ (3 : ℝ) ^ oddCount n (i + 1) *
          (3 : ℝ) ^ h *
          (3 : ℝ) ^ (((k - 1 - i : ℕ) : ℝ) / 2) := hbase
      _ = ((3 : ℝ) ^ h *
          (3 : ℝ) ^ (((k - 1 - i : ℕ) : ℝ) / 2) /
            (2 : ℝ) ^ (k - i)) *
          ((3 : ℝ) ^ oddCount n (i + 1) *
            (2 : ℝ) ^ (k - i)) := by
        field_simp
  calc
    _ ≤ (3 : ℝ) ^ h *
          (3 : ℝ) ^ (((k - 1 - i : ℕ) : ℝ) / 2) /
            (2 : ℝ) ^ (k - i) := hraw
    _ = (3 : ℝ) ^ h / 2 * rho ^ (k - 1 - i) := by
      have hd : k - i = (k - 1 - i) + 1 := by omega
      rw [hd, pow_succ, Real.rpow_div_two_eq_sqrt _ (by norm_num),
        Real.rpow_natCast]
      unfold rho
      rw [div_pow]
      field_simp

/-- The affine-correction estimate in the uniform form consumed downstream. -/
theorem normalizedCorrection_scaled_le_maximal
    {n M k : ℕ} {h : ℝ}
    (hkM : k ≤ M)
    (hreg : MaximalParityRegular n M h) :
    normalizedCorrection k n * (3 : ℝ) ^ ((k : ℝ) / 2) ≤
      (2 + Real.sqrt 3) * (3 : ℝ) ^ h := by
  have hterm :
      ∀ i ∈ Finset.range k,
        normalizedCorrectionTerm k n i * (3 : ℝ) ^ ((k : ℝ) / 2) ≤
          (3 : ℝ) ^ h / 2 * rho ^ (k - 1 - i) := by
    intro i hi
    exact normalizedCorrectionTerm_scaled_le_maximal
      (Finset.mem_range.mp hi) hkM hreg
  have hsum :
      normalizedCorrection k n * (3 : ℝ) ^ ((k : ℝ) / 2) ≤
        (3 : ℝ) ^ h / 2 * ∑ j ∈ Finset.range k, rho ^ j := by
    calc
      normalizedCorrection k n * (3 : ℝ) ^ ((k : ℝ) / 2) =
          ∑ i ∈ Finset.range k,
            normalizedCorrectionTerm k n i *
              (3 : ℝ) ^ ((k : ℝ) / 2) := by
        simp only [normalizedCorrection, Finset.sum_mul]
      _ ≤ ∑ i ∈ Finset.range k,
          ((3 : ℝ) ^ h / 2 * rho ^ (k - 1 - i)) :=
        Finset.sum_le_sum hterm
      _ = (3 : ℝ) ^ h / 2 *
          ∑ j ∈ Finset.range k, rho ^ (k - 1 - j) := by
        rw [Finset.mul_sum]
      _ = (3 : ℝ) ^ h / 2 *
          ∑ j ∈ Finset.range k, rho ^ j := by
        rw [Finset.sum_range_reflect]
  have hgeom :
      ∑ j ∈ Finset.range k, rho ^ j < (1 - rho)⁻¹ := by
    rw [inv_eq_one_div, lt_div_iff₀ (sub_pos.mpr rho_lt_one)]
    rw [geom_sum_mul_neg]
    have hpow : 0 < rho ^ k := pow_pos rho_pos k
    linarith
  have hconstant : ((1 - rho)⁻¹ : ℝ) = 2 * (2 + Real.sqrt 3) := by
    unfold rho
    have hs2 : (Real.sqrt 3) ^ 2 = (3 : ℝ) := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    have hden : 2 - Real.sqrt 3 ≠ 0 := by
      nlinarith [rho_lt_one]
    field_simp
    nlinarith
  calc
    _ ≤ (3 : ℝ) ^ h / 2 * ∑ j ∈ Finset.range k, rho ^ j := hsum
    _ ≤ (3 : ℝ) ^ h / 2 * (1 - rho)⁻¹ :=
      mul_le_mul_of_nonneg_left hgeom.le (by positivity)
    _ = (2 + Real.sqrt 3) * (3 : ℝ) ^ h := by
      rw [hconstant]
      ring

/-- Change of base specialized to `log₂ 3`. -/
theorem three_rpow_eq_two_rpow_logTwoThree (x : ℝ) :
    (3 : ℝ) ^ x = (2 : ℝ) ^ (logTwoThree * x) := by
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3),
    Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  congr 1
  have hlog2 : Real.log 2 ≠ 0 :=
    ne_of_gt (Real.log_pos (by norm_num))
  unfold logTwoThree
  field_simp

theorem a0_lt_one : a0 < 1 := by
  unfold a0 logTwoThree
  rw [div_div, div_lt_one (by positivity)]
  have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    calc
      Real.log (4 : ℝ) = Real.log ((2 : ℝ) ^ 2) := by norm_num
      _ = 2 * Real.log 2 := by rw [Real.log_pow]; norm_num
  calc
    Real.log 3 < Real.log 4 := Real.strictMonoOn_log
      (Set.mem_Ioi.mpr (by norm_num : (0 : ℝ) < 3))
      (Set.mem_Ioi.mpr (by norm_num : (0 : ℝ) < 4))
      (by norm_num)
    _ = Real.log 2 * 2 := by rw [hlog4]; ring

/-- Strict logarithmic contraction gap at the central parity drift. -/
def driftGap : ℝ := 1 - a0

theorem driftGap_pos : 0 < driftGap := by
  unfold driftGap
  linarith [a0_lt_one]

theorem centralOrbitScale_eq_two_rpow_neg_gap (k : ℕ) :
    centralOrbitScale k = (2 : ℝ) ^ (-driftGap * k) := by
  unfold centralOrbitScale
  rw [three_rpow_eq_two_rpow_logTwoThree, ← Real.rpow_natCast,
    ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
  congr 1
  unfold driftGap a0
  ring

theorem centralOrbitScale_ge_n_rpow_neg_gap
    {n k M : ℕ} (hkM : k ≤ M) (hnShell : n ∈ dyadicShell M) :
    (n : ℝ) ^ (-driftGap) ≤ centralOrbitScale k := by
  have hb := driftGap_pos
  have hkMR : (k : ℝ) ≤ M := by exact_mod_cast hkM
  have hExp : -driftGap * M ≤ -driftGap * k := by nlinarith
  have hScaleM :
      (2 : ℝ) ^ (-driftGap * M) ≤ centralOrbitScale k := by
    rw [centralOrbitScale_eq_two_rpow_neg_gap]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hExp
  have hnLowerNat : 2 ^ M ≤ n := (mem_dyadicShell.mp hnShell).1
  have hnLower : (2 : ℝ) ^ M ≤ n := by exact_mod_cast hnLowerNat
  have hBase :
      (n : ℝ) ^ (-driftGap) ≤ ((2 : ℝ) ^ M) ^ (-driftGap) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) hnLower (by linarith)
  have hEq :
      ((2 : ℝ) ^ M) ^ (-driftGap) =
        (2 : ℝ) ^ (-driftGap * M) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 1
    ring
  rw [hEq] at hBase
  exact hBase.trans hScaleM

/-- Barrier height chosen on shell `M` for tolerance `t`. -/
def maximalBarrierHeight (t : ℝ) (M : ℕ) : ℝ :=
  t * M / (2 * logTwoThree)

theorem maximalBarrierHeight_nonneg {t : ℝ} {M : ℕ} (ht : 0 ≤ t) :
    0 ≤ maximalBarrierHeight t M := by
  unfold maximalBarrierHeight
  exact div_nonneg (mul_nonneg ht (Nat.cast_nonneg M))
    (mul_nonneg (by norm_num) logTwoThree_pos.le)

theorem three_rpow_maximalBarrierHeight (t : ℝ) (M : ℕ) :
    (3 : ℝ) ^ maximalBarrierHeight t M =
      (2 : ℝ) ^ (t * (M : ℝ) / 2) := by
  rw [three_rpow_eq_two_rpow_logTwoThree]
  congr 1
  unfold maximalBarrierHeight
  have hlog : logTwoThree ≠ 0 := ne_of_gt logTwoThree_pos
  field_simp [hlog]

theorem maximalBarrier_phase_half {n M : ℕ} {t : ℝ}
    (ht : 0 ≤ t) (hnShell : n ∈ dyadicShell M) :
    (3 : ℝ) ^ maximalBarrierHeight t M ≤ (n : ℝ) ^ (t / 2) := by
  have hnLowerNat : 2 ^ M ≤ n := (mem_dyadicShell.mp hnShell).1
  have hnLower : (2 : ℝ) ^ M ≤ n := by exact_mod_cast hnLowerNat
  rw [three_rpow_maximalBarrierHeight]
  calc
    (2 : ℝ) ^ (t * (M : ℝ) / 2) =
        ((2 : ℝ) ^ M) ^ (t / 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      congr 1
      ring
    _ ≤ (n : ℝ) ^ (t / 2) :=
      Real.rpow_le_rpow (by positivity) hnLower (by positivity)

theorem maximalBarrier_phase_two {n M : ℕ} {t : ℝ}
    (ht : 0 < t) (hstart : 2 ≤ t * M)
    (hnShell : n ∈ dyadicShell M) :
    2 * (3 : ℝ) ^ maximalBarrierHeight t M ≤ (n : ℝ) ^ t := by
  have hhalf := maximalBarrier_phase_half ht.le hnShell
  have htwoExp : (1 : ℝ) ≤ t * (M : ℝ) / 2 := by
    linarith
  have htwo : (2 : ℝ) ≤ (n : ℝ) ^ (t / 2) := by
    have h2pow : (2 : ℝ) ≤ (2 : ℝ) ^ (t * (M : ℝ) / 2) := by
      simpa using Real.rpow_le_rpow_of_exponent_le
        (show (1 : ℝ) ≤ 2 by norm_num) htwoExp
    exact h2pow.trans (by
      rw [← three_rpow_maximalBarrierHeight]
      exact hhalf)
  have hnPos : 0 < n := by
    have hp : 0 < 2 ^ M := by positivity
    exact lt_of_lt_of_le hp (mem_dyadicShell.mp hnShell).1
  have hnR : (0 : ℝ) < n := by exact_mod_cast hnPos
  calc
    2 * (3 : ℝ) ^ maximalBarrierHeight t M ≤
        (n : ℝ) ^ (t / 2) * (n : ℝ) ^ (t / 2) :=
      mul_le_mul htwo hhalf (by positivity) (by positivity)
    _ = (n : ℝ) ^ t := by
      rw [← Real.rpow_add hnR]
      congr 1
      ring

theorem two_affineConstant_le_n_mul_central
    {n k M : ℕ} (hM : 4 ≤ M) (hkM : k ≤ M)
    (hnShell : n ∈ dyadicShell M) :
    2 * (2 + Real.sqrt 3) ≤ (n : ℝ) * centralOrbitScale k := by
  have hs2 : (Real.sqrt 3) ^ 2 = (3 : ℝ) := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  have hconst : 2 * (2 + Real.sqrt 3) ≤ (9 : ℝ) := by
    nlinarith [Real.sqrt_nonneg 3]
  have hnLowerNat : 2 ^ M ≤ n := (mem_dyadicShell.mp hnShell).1
  have hnLower : (2 : ℝ) ^ M ≤ n := by exact_mod_cast hnLowerNat
  have hnPos : 0 < n := by
    exact lt_of_lt_of_le (pow_pos (by omega) M) hnLowerNat
  have hnR : (0 : ℝ) < n := by exact_mod_cast hnPos
  have hscale := centralOrbitScale_ge_n_rpow_neg_gap hkM hnShell
  have h16 : (16 : ℝ) ≤ n := by
    calc
      (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
      _ ≤ (2 : ℝ) ^ M := pow_le_pow_right₀ (by norm_num) hM
      _ ≤ n := hnLower
  have hnA0 : (16 : ℝ) ^ a0 ≤ (n : ℝ) ^ a0 :=
    Real.rpow_le_rpow (by norm_num) h16 a0_pos.le
  have h16a0 : (16 : ℝ) ^ a0 = 9 := by
    calc
      (16 : ℝ) ^ a0 = (2 : ℝ) ^ (4 * a0) := by
        rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num,
          ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        norm_num
      _ = (3 : ℝ) ^ (2 : ℝ) := by
        rw [three_rpow_eq_two_rpow_logTwoThree]
        congr 1
        unfold a0
        ring
      _ = 9 := by norm_num
  have hA0Scale : (n : ℝ) ^ a0 ≤ (n : ℝ) * centralOrbitScale k := by
    have hExp : a0 = 1 + (-driftGap) := by
      unfold driftGap
      ring
    rw [hExp, Real.rpow_add hnR, Real.rpow_one]
    exact mul_le_mul_of_nonneg_left hscale hnR.le
  calc
    2 * (2 + Real.sqrt 3) ≤ 9 := hconst
    _ = (16 : ℝ) ^ a0 := h16a0.symm
    _ ≤ (n : ℝ) ^ a0 := hnA0
    _ ≤ (n : ℝ) * centralOrbitScale k := hA0Scale

theorem orbit_lower_of_fixed_barrier {n k : ℕ} {h t : ℝ}
    (hn : 0 < n)
    (hS : (k : ℝ) / 2 - h ≤ (oddCount n k : ℝ))
    (hphase : (3 : ℝ) ^ h ≤ (n : ℝ) ^ t) :
    centralOrbitScale k * (n : ℝ) ^ (1 - t) ≤ (orbit k n : ℝ) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hInv : (n : ℝ) / (n : ℝ) ^ t ≤ (n : ℝ) / (3 : ℝ) ^ h :=
    div_le_div_of_nonneg_left hnR.le (by positivity) hphase
  have hThree :
      (3 : ℝ) ^ ((k : ℝ) / 2 - h) ≤ (3 : ℝ) ^ oddCount n k := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hS
  rw [orbit_eq_normalizedCorrection]
  calc
    centralOrbitScale k * (n : ℝ) ^ (1 - t) =
        centralOrbitScale k * ((n : ℝ) / (n : ℝ) ^ t) := by
      rw [Real.rpow_sub hnR, Real.rpow_one]
    _ ≤ centralOrbitScale k * ((n : ℝ) / (3 : ℝ) ^ h) :=
      mul_le_mul_of_nonneg_left hInv (centralOrbitScale_pos k).le
    _ = (n : ℝ) / (2 : ℝ) ^ k *
        (3 : ℝ) ^ ((k : ℝ) / 2 - h) := by
      unfold centralOrbitScale
      rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 3)]
      ring
    _ ≤ (n : ℝ) / (2 : ℝ) ^ k * (3 : ℝ) ^ oddCount n k :=
      mul_le_mul_of_nonneg_left hThree (by positivity)
    _ ≤ ((n : ℝ) / (2 : ℝ) ^ k + normalizedCorrection k n) *
        (3 : ℝ) ^ oddCount n k :=
      mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right (normalizedCorrection_nonneg k n))
        (by positivity)

theorem orbit_upper_of_fixed_barrier {n k : ℕ} {h t C : ℝ}
    (hn : 0 < n)
    (hS : (oddCount n k : ℝ) ≤ (k : ℝ) / 2 + h)
    (hphase : 2 * (3 : ℝ) ^ h ≤ (n : ℝ) ^ t)
    (hcorr : normalizedCorrection k n * (3 : ℝ) ^ ((k : ℝ) / 2) ≤
      C * (3 : ℝ) ^ h)
    (hcorrAbsorb :
      2 * (C * (3 : ℝ) ^ h * (3 : ℝ) ^ h) ≤
        centralOrbitScale k * (n : ℝ) ^ (1 + t)) :
    (orbit k n : ℝ) ≤ centralOrbitScale k * (n : ℝ) ^ (1 + t) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hThree :
      (3 : ℝ) ^ oddCount n k ≤ (3 : ℝ) ^ ((k : ℝ) / 2 + h) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hS
  have hMain :
      (n : ℝ) / (2 : ℝ) ^ k * (3 : ℝ) ^ oddCount n k ≤
        (centralOrbitScale k * (n : ℝ) ^ (1 + t)) / 2 := by
    calc
      _ ≤ (n : ℝ) / (2 : ℝ) ^ k * (3 : ℝ) ^ ((k : ℝ) / 2 + h) :=
        mul_le_mul_of_nonneg_left hThree (by positivity)
      _ = centralOrbitScale k * ((n : ℝ) * (3 : ℝ) ^ h) := by
        unfold centralOrbitScale
        rw [Real.rpow_add (by norm_num)]
        ring
      _ ≤ centralOrbitScale k * ((n : ℝ) * ((n : ℝ) ^ t / 2)) := by
        apply mul_le_mul_of_nonneg_left _ (centralOrbitScale_pos k).le
        apply mul_le_mul_of_nonneg_left _ hnR.le
        linarith
      _ = (centralOrbitScale k * (n : ℝ) ^ (1 + t)) / 2 := by
        rw [Real.rpow_add hnR, Real.rpow_one]
        ring
  have hCorr :
      normalizedCorrection k n * (3 : ℝ) ^ oddCount n k ≤
        (centralOrbitScale k * (n : ℝ) ^ (1 + t)) / 2 := by
    calc
      _ ≤ normalizedCorrection k n * (3 : ℝ) ^ ((k : ℝ) / 2 + h) :=
        mul_le_mul_of_nonneg_left hThree
          (normalizedCorrection_nonneg k n)
      _ = (normalizedCorrection k n * (3 : ℝ) ^ ((k : ℝ) / 2)) *
          (3 : ℝ) ^ h := by
        rw [Real.rpow_add (by norm_num)]
        ring
      _ ≤ (C * (3 : ℝ) ^ h) * (3 : ℝ) ^ h :=
        mul_le_mul_of_nonneg_right hcorr (by positivity)
      _ ≤ (centralOrbitScale k * (n : ℝ) ^ (1 + t)) / 2 := by
        linarith
  rw [orbit_eq_normalizedCorrection]
  calc
    _ = (n : ℝ) / (2 : ℝ) ^ k * (3 : ℝ) ^ oddCount n k +
        normalizedCorrection k n * (3 : ℝ) ^ oddCount n k := by ring
    _ ≤ (centralOrbitScale k * (n : ℝ) ^ (1 + t)) / 2 +
        (centralOrbitScale k * (n : ℝ) ^ (1 + t)) / 2 :=
      add_le_add hMain hCorr
    _ = _ := by ring

/-- The maximal barrier supplies the complete two-sided orbit envelope. -/
theorem orbit_envelope_of_maximalBarrier
    {n k M : ℕ} {t : ℝ}
    (ht : 0 < t) (hM : 4 ≤ M) (hstart : 2 ≤ t * M)
    (hkM : k ≤ M) (hnShell : n ∈ dyadicShell M)
    (hreg : MaximalParityRegular n M (maximalBarrierHeight t M)) :
    centralOrbitScale k * (n : ℝ) ^ (1 - t) ≤ (orbit k n : ℝ) ∧
      (orbit k n : ℝ) ≤ centralOrbitScale k * (n : ℝ) ^ (1 + t) := by
  have hnPos : 0 < n := by
    have hp : 0 < 2 ^ M := by positivity
    exact lt_of_lt_of_le hp (mem_dyadicShell.mp hnShell).1
  have hbounds := hreg k hkM
  have hSlo :
      (k : ℝ) / 2 - maximalBarrierHeight t M ≤ oddCount n k := by
    have := (abs_le.mp hbounds).1
    linarith
  have hShi :
      (oddCount n k : ℝ) ≤ (k : ℝ) / 2 + maximalBarrierHeight t M := by
    have := (abs_le.mp hbounds).2
    linarith
  have hphaseHalf := maximalBarrier_phase_half ht.le hnShell
  have hphase :
      (3 : ℝ) ^ maximalBarrierHeight t M ≤ (n : ℝ) ^ t := by
    have hnOne : (1 : ℝ) ≤ n := by exact_mod_cast hnPos
    exact hphaseHalf.trans
      (Real.rpow_le_rpow_of_exponent_le hnOne (by linarith))
  have hphaseTwo := maximalBarrier_phase_two ht hstart hnShell
  have hcorr := normalizedCorrection_scaled_le_maximal
    (n := n) (M := M) (k := k) (h := maximalBarrierHeight t M)
    hkM hreg
  have hscale := two_affineConstant_le_n_mul_central hM hkM hnShell
  have hcorrAbsorb :
      2 * ((2 + Real.sqrt 3) *
          (3 : ℝ) ^ maximalBarrierHeight t M *
          (3 : ℝ) ^ maximalBarrierHeight t M) ≤
        centralOrbitScale k * (n : ℝ) ^ (1 + t) := by
    have hphaseSq :
        (3 : ℝ) ^ maximalBarrierHeight t M *
            (3 : ℝ) ^ maximalBarrierHeight t M ≤ (n : ℝ) ^ t := by
      calc
        _ = (3 : ℝ) ^ (2 * maximalBarrierHeight t M) := by
          rw [← Real.rpow_add (by norm_num)]
          congr 1
          ring
        _ = (2 : ℝ) ^ (t * M) := by
          rw [three_rpow_eq_two_rpow_logTwoThree]
          congr 1
          unfold maximalBarrierHeight
          have hlog : logTwoThree ≠ 0 := ne_of_gt logTwoThree_pos
          field_simp [hlog]
        _ = ((2 : ℝ) ^ M) ^ t := by
          rw [mul_comm, Real.rpow_mul (by norm_num), Real.rpow_natCast]
        _ ≤ (n : ℝ) ^ t := by
          have hnLower : (2 : ℝ) ^ M ≤ n := by
            exact_mod_cast (mem_dyadicShell.mp hnShell).1
          exact Real.rpow_le_rpow (by positivity) hnLower ht.le
    have hmul :
        2 * (2 + Real.sqrt 3) *
            ((3 : ℝ) ^ maximalBarrierHeight t M *
              (3 : ℝ) ^ maximalBarrierHeight t M) ≤
          ((n : ℝ) * centralOrbitScale k) * (n : ℝ) ^ t :=
      mul_le_mul hscale hphaseSq (by positivity)
        (mul_nonneg (Nat.cast_nonneg n) (centralOrbitScale_pos k).le)
    rw [Real.rpow_add (by exact_mod_cast hnPos : (0 : ℝ) < n),
      Real.rpow_one]
    nlinarith
  exact ⟨orbit_lower_of_fixed_barrier hnPos hSlo hphase,
    orbit_upper_of_fixed_barrier hnPos hShi hphaseTwo hcorr hcorrAbsorb⟩

end

end FirstPassageLinearTransport

end

/- From FirstPassageLinearTransport.BarrierDensity.lean. -/
section

/-
Copyright (c) 2026 Idris Ali Shaik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Idris Ali Shaik
-/



/-!
# Density of the maximal-barrier orbit envelope

This module transfers the finite Boolean-walk tail through the parity
bijection, absorbs the finite startup regime, and applies the generic V2
shell-to-global density bridge.
-/

namespace FirstPassageLinearTransport

open scoped Real

noncomputable section

/-- The paper's set `W_t`: every time through the dyadic scale of `n`
satisfies the two-sided central orbit envelope. -/
def initialWindowGood (t : ℝ) : Set ℕ :=
  {n | ∀ k : ℕ, k ≤ Nat.log 2 n →
    centralOrbitScale k * (n : ℝ) ^ (1 - t) ≤ (orbit k n : ℝ) ∧
      (orbit k n : ℝ) ≤ centralOrbitScale k * (n : ℝ) ^ (1 + t)}

/-- Failure of the orbit envelope somewhere in one shell. -/
noncomputable def shellInitialWindowBad (M : ℕ) (t : ℝ) : Finset ℕ := by
  classical
  exact (dyadicShell M).filter (fun n =>
    ∃ k : ℕ, k ≤ M ∧
      ((orbit k n : ℝ) < centralOrbitScale k * (n : ℝ) ^ (1 - t) ∨
        centralOrbitScale k * (n : ℝ) ^ (1 + t) < (orbit k n : ℝ)))

theorem log_two_eq_of_mem_dyadicShell {M n : ℕ}
    (hn : n ∈ dyadicShell M) : Nat.log 2 n = M := by
  have hb := mem_dyadicShell.mp hn
  exact Nat.log_eq_of_pow_le_of_lt_pow hb.1 hb.2

theorem shellBad_initialWindowGood (t : ℝ) (M : ℕ) :
    shellBad (initialWindowGood t) M = shellInitialWindowBad M t := by
  classical
  ext n
  constructor
  · intro hn
    rw [shellBad, Finset.mem_filter] at hn
    have hlog := log_two_eq_of_mem_dyadicShell hn.1
    rw [initialWindowGood, Set.mem_setOf_eq] at hn
    push_neg at hn
    rcases hn.2 with ⟨k, hk, hfail⟩
    rw [shellInitialWindowBad, Finset.mem_filter]
    refine ⟨hn.1, k, by simpa [hlog] using hk, ?_⟩
    by_cases hlower :
        centralOrbitScale k * (n : ℝ) ^ (1 - t) ≤ (orbit k n : ℝ)
    · exact Or.inr (hfail hlower)
    · exact Or.inl (lt_of_not_ge hlower)
  · intro hn
    rw [shellInitialWindowBad, Finset.mem_filter] at hn
    have hlog := log_two_eq_of_mem_dyadicShell hn.1
    rw [shellBad, Finset.mem_filter]
    refine ⟨hn.1, ?_⟩
    rw [initialWindowGood, Set.mem_setOf_eq]
    push_neg
    rcases hn.2 with ⟨k, hk, hfail⟩
    refine ⟨k, by simpa [hlog] using hk, ?_⟩
    intro hlower
    rcases hfail with hfail | hfail
    · exact False.elim ((not_lt_of_ge hlower) hfail)
    · exact hfail

/-- Shell-rate constant from the optimized maximal barrier. -/
def maximalBarrierC0 : ℝ := 1 / (2 * logTwoThree ^ 2)

theorem maximalBarrierC0_pos : 0 < maximalBarrierC0 := by
  unfold maximalBarrierC0
  exact div_pos (by norm_num)
    (mul_pos (by norm_num) (sq_pos_of_pos logTwoThree_pos))

theorem maximalBarrierC0_lt_log_two :
    maximalBarrierC0 < Real.log 2 := by
  have hlg : 1 < logTwoThree := logTwoThree_one_lt
  have hc : maximalBarrierC0 < 1 / 2 := by
    unfold maximalBarrierC0
    have hsq : 1 < logTwoThree ^ 2 := by nlinarith
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  have hlogLower : (1 / 2 : ℝ) < Real.log 2 := by
    exact (by norm_num : (1 / 2 : ℝ) < 0.6931471803).trans
      Real.log_two_gt_d9
  exact hc.trans hlogLower

/-- Concrete all-depth shell tail at the barrier height selected by `t`. -/
theorem card_shellMaximalParityBad_le_concrete
    {M : ℕ} {t : ℝ} (ht : 0 ≤ t) :
    ((shellMaximalParityBad M (maximalBarrierHeight t M)).card : ℝ) ≤
      2 * Real.exp (-(maximalBarrierC0 * t ^ 2 * M)) *
        (2 : ℝ) ^ M := by
  classical
  cases M with
  | zero =>
      have hcard :
          (shellMaximalParityBad 0 (maximalBarrierHeight t 0)).card ≤ 1 := by
        calc
          _ ≤ (dyadicShell 0).card := by
            apply Finset.card_le_card
            intro n hn
            exact (Finset.mem_filter.mp hn).1
          _ = 1 := by norm_num [card_dyadicShell]
      have hcardR :
          ((shellMaximalParityBad 0
            (maximalBarrierHeight t 0)).card : ℝ) ≤ 1 := by
        exact_mod_cast hcard
      norm_num at hcardR ⊢
      linarith
  | succ M =>
      have hraw := card_shellMaximalParityBad_le
        (M := M + 1) (h := maximalBarrierHeight t (M + 1))
        (maximalBarrierHeight_nonneg ht) (Nat.succ_pos M)
      have hlog : logTwoThree ≠ 0 := ne_of_gt logTwoThree_pos
      have hexp :
          -(2 * maximalBarrierHeight t (M + 1) ^ 2 /
              ((M + 1 : ℕ) : ℝ)) =
            -(maximalBarrierC0 * t ^ 2 * ((M + 1 : ℕ) : ℝ)) := by
        unfold maximalBarrierHeight maximalBarrierC0
        have hM : (0 : ℝ) < M + 1 := by positivity
        field_simp [hlog]
      calc
        ((shellMaximalParityBad (M + 1)
          (maximalBarrierHeight t (M + 1))).card : ℝ) ≤
            (2 : ℝ) ^ (M + 1 + 1) *
              Real.exp (-(2 * maximalBarrierHeight t (M + 1) ^ 2 /
                ((M + 1 : ℕ) : ℝ))) := hraw
        _ = 2 * Real.exp
              (-(maximalBarrierC0 * t ^ 2 * ((M + 1 : ℕ) : ℝ))) *
              (2 : ℝ) ^ (M + 1) := by
          rw [hexp, pow_succ]
          ring

theorem shellInitialWindowBad_subset_maximal
    {M : ℕ} {t : ℝ}
    (ht : 0 < t) (hM : 4 ≤ M) (hstart : 2 ≤ t * M) :
    shellInitialWindowBad M t ⊆
      shellMaximalParityBad M (maximalBarrierHeight t M) := by
  classical
  intro n hn
  rw [shellInitialWindowBad, Finset.mem_filter] at hn
  rw [shellMaximalParityBad, Finset.mem_filter]
  refine ⟨hn.1, ?_⟩
  intro hreg
  rcases hn.2 with ⟨k, hkM, hfail⟩
  have henv := orbit_envelope_of_maximalBarrier
    ht hM hstart hkM hn.1 hreg
  rcases hfail with hlower | hupper
  · exact (not_lt_of_ge henv.1) hlower
  · exact (not_lt_of_ge henv.2) hupper

/-- Uniform shell prefactor after absorbing the finite startup regime. -/
def quadraticWindowShellConstant : ℝ :=
  2 * Real.exp (4 * maximalBarrierC0)

theorem quadraticWindowShellConstant_pos :
    0 < quadraticWindowShellConstant := by
  unfold quadraticWindowShellConstant
  positivity

theorem quadratic_startup_exponent_le
    {M : ℕ} {t : ℝ}
    (ht0 : 0 < t) (ht1 : t ≤ 1)
    (hsmall : ¬(4 ≤ M ∧ 2 ≤ t * M)) :
    maximalBarrierC0 * t ^ 2 * M ≤ 4 * maximalBarrierC0 := by
  rcases not_and_or.mp hsmall with hM | htM
  · have hMR : (M : ℝ) ≤ 4 := by exact_mod_cast (by omega : M ≤ 4)
    have ht2 : t ^ 2 ≤ (1 : ℝ) := by nlinarith [sq_nonneg t]
    have hprod : t ^ 2 * (M : ℝ) ≤ 1 * 4 :=
      mul_le_mul ht2 hMR (Nat.cast_nonneg M) (by norm_num)
    nlinarith [maximalBarrierC0_pos.le]
  · have htMR : t * (M : ℝ) ≤ 2 := le_of_not_ge htM
    have hprod : t * (t * (M : ℝ)) ≤ 1 * 2 :=
      mul_le_mul ht1 htMR
        (mul_nonneg ht0.le (Nat.cast_nonneg M)) (by norm_num)
    nlinarith [maximalBarrierC0_pos.le]

theorem one_le_quadratic_startup_factor
    {M : ℕ} {t : ℝ}
    (ht0 : 0 < t) (ht1 : t ≤ 1)
    (hsmall : ¬(4 ≤ M ∧ 2 ≤ t * M)) :
    1 ≤ quadraticWindowShellConstant *
      Real.exp (-(maximalBarrierC0 * t ^ 2 * M)) := by
  have hexp := quadratic_startup_exponent_le ht0 ht1 hsmall
  have hnonneg :
      0 ≤ 4 * maximalBarrierC0 - maximalBarrierC0 * t ^ 2 * (M : ℝ) := by
    linarith
  unfold quadraticWindowShellConstant
  have hone :
      1 ≤ Real.exp
        (4 * maximalBarrierC0 - maximalBarrierC0 * t ^ 2 * (M : ℝ)) :=
    Real.one_le_exp hnonneg
  calc
    1 ≤ 2 * Real.exp
        (4 * maximalBarrierC0 - maximalBarrierC0 * t ^ 2 * (M : ℝ)) := by
      nlinarith
    _ = 2 * Real.exp (4 * maximalBarrierC0) *
        Real.exp (-(maximalBarrierC0 * t ^ 2 * (M : ℝ))) := by
      rw [show
        4 * maximalBarrierC0 - maximalBarrierC0 * t ^ 2 * (M : ℝ) =
          4 * maximalBarrierC0 +
            (-(maximalBarrierC0 * t ^ 2 * (M : ℝ))) by ring,
        Real.exp_add]
      ring

/-- All-shell quadratic exceptional count. -/
theorem card_shellInitialWindowBad_le_quadratic
    {M : ℕ} {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    ((shellInitialWindowBad M t).card : ℝ) ≤
      quadraticWindowShellConstant *
        Real.exp (-(maximalBarrierC0 * t ^ 2 * M)) *
        (2 : ℝ) ^ M := by
  classical
  by_cases hlarge : 4 ≤ M ∧ 2 ≤ t * M
  · have hsubset := shellInitialWindowBad_subset_maximal
      ht0 hlarge.1 hlarge.2
    have hcard :
        (shellInitialWindowBad M t).card ≤
          (shellMaximalParityBad M (maximalBarrierHeight t M)).card :=
      Finset.card_le_card hsubset
    have hcardR :
        ((shellInitialWindowBad M t).card : ℝ) ≤
          ((shellMaximalParityBad M
            (maximalBarrierHeight t M)).card : ℝ) := by exact_mod_cast hcard
    have htail := card_shellMaximalParityBad_le_concrete (M := M) ht0.le
    calc
      _ ≤ ((shellMaximalParityBad M
          (maximalBarrierHeight t M)).card : ℝ) := hcardR
      _ ≤ 2 * Real.exp (-(maximalBarrierC0 * t ^ 2 * M)) *
          (2 : ℝ) ^ M := htail
      _ ≤ quadraticWindowShellConstant *
          Real.exp (-(maximalBarrierC0 * t ^ 2 * M)) *
          (2 : ℝ) ^ M := by
        have hK : (2 : ℝ) ≤ quadraticWindowShellConstant := by
          unfold quadraticWindowShellConstant
          have := Real.one_le_exp
            (mul_nonneg (show (0 : ℝ) ≤ 4 by norm_num)
              maximalBarrierC0_pos.le)
          nlinarith
        gcongr
  · have hcard :
        (shellInitialWindowBad M t).card ≤ (dyadicShell M).card := by
      apply Finset.card_le_card
      intro n hn
      exact (Finset.mem_filter.mp hn).1
    have hcardR :
        ((shellInitialWindowBad M t).card : ℝ) ≤ (2 : ℝ) ^ M := by
      rw [card_dyadicShell] at hcard
      exact_mod_cast hcard
    have hfactor := one_le_quadratic_startup_factor ht0 ht1 hlarge
    calc
      _ ≤ (2 : ℝ) ^ M := hcardR
      _ = 1 * (2 : ℝ) ^ M := by ring
      _ ≤ (quadraticWindowShellConstant *
          Real.exp (-(maximalBarrierC0 * t ^ 2 * M))) *
          (2 : ℝ) ^ M :=
        mul_le_mul_of_nonneg_right hfactor (by positivity)
      _ = _ := by ring

/-- Density exponent supplied by a quadratic-width maximal barrier. -/
def quadraticWindowDensityRate (t : ℝ) : ℝ :=
  maximalBarrierC0 * t ^ 2 / Real.log 2

/-- Global missing-count prefactor obtained by summing the shell estimates. -/
def quadraticWindowGlobalConstant (t : ℝ) : ℝ :=
  2 * quadraticWindowShellConstant /
    (2 * Real.exp (-(maximalBarrierC0 * t ^ 2)) - 1)

/-- The maximal-barrier set is quantitatively dense. -/
theorem initialWindowGood_powerDense
    {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    PowerDense (initialWindowGood t)
      (quadraticWindowGlobalConstant t)
      (quadraticWindowDensityRate t) := by
  have hc : 0 < maximalBarrierC0 * t ^ 2 :=
    mul_pos maximalBarrierC0_pos (sq_pos_of_pos ht0)
  have hclt : maximalBarrierC0 * t ^ 2 < Real.log 2 := by
    have ht2 : t ^ 2 ≤ 1 := by nlinarith [sq_nonneg t]
    have hle : maximalBarrierC0 * t ^ 2 ≤ maximalBarrierC0 :=
      mul_le_of_le_one_right maximalBarrierC0_pos.le ht2
    exact hle.trans_lt maximalBarrierC0_lt_log_two
  unfold quadraticWindowGlobalConstant quadraticWindowDensityRate
  apply powerDense_of_shell_bound
    quadraticWindowShellConstant_pos hc hclt
  intro M
  rw [shellBad_initialWindowGood]
  simpa [mul_assoc] using
    (card_shellInitialWindowBad_le_quadratic (M := M) ht0 ht1)

end

end FirstPassageLinearTransport

end

/- From FirstPassageLinearTransport.FirstPassage.lean. -/
section

/-
Copyright (c) 2026 Idris Ali Shaik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Idris Ali Shaik
-/


/-!
# First-passage reversal

This module begins the independent formalization of Section 4.  It first
records the exact stopped-path algebra; estimates and fiber counting are added
only after these identities compile.
-/

namespace FirstPassageLinearTransport

/-- `h` is the first time that the orbit of `n` reaches `[0,Y]`. -/
def IsFirstPassage (Y n h : ℕ) : Prop :=
  orbit h n ≤ Y ∧ ∀ j : ℕ, j < h → Y < orbit j n



/-- The final crossing cannot be an odd shortcut step. -/
theorem firstPassage_final_even {Y n k : ℕ}
    (hfp : IsFirstPassage Y n (k + 1)) :
    orbit k n % 2 = 0 := by
  rcases Nat.mod_two_eq_zero_or_one (orbit k n) with heven | hodd
  · exact heven
  · have hprev : Y < orbit k n := hfp.2 k (by omega)
    have hland : orbit (k + 1) n ≤ Y := hfp.1
    have hstep := two_mul_shortcut_of_odd hodd
    rw [← orbit_succ] at hstep
    omega

/-- The first-passage landing band in the division-free integer form
`Y < 2y` and `y ≤ Y`. -/
theorem firstPassage_band {Y n h : ℕ} (hh : 0 < h)
    (hfp : IsFirstPassage Y n h) :
    Y < 2 * orbit h n ∧ orbit h n ≤ Y := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : h ≠ 0)
  have heven := firstPassage_final_even hfp
  have hstep : 2 * orbit (k + 1) n = orbit k n := by
    simpa [orbit_succ] using two_mul_shortcut_of_even heven
  constructor
  · have hprev : Y < orbit k n := hfp.2 k (by omega)
    have hband : Y < 2 * orbit (k + 1) n := by omega
    simpa [Nat.succ_eq_add_one] using hband
  · simpa [Nat.succ_eq_add_one] using hfp.1

/-- The correction factor attached to reversing one odd shortcut step. -/
def reverseOddFactor (x : ℕ) : ℚ :=
  1 - 1 / (2 * (x : ℚ))

/-- The factor attached to the state at time `i`; even states contribute one. -/
def reverseStepFactor (n i : ℕ) : ℚ :=
  if (parityBit n i : ℕ) = 1 then reverseOddFactor (orbit (i + 1) n) else 1

/-- Product of all reverse factors through time `h`. -/
def reverseProduct (n h : ℕ) : ℚ :=
  ∏ i ∈ Finset.range h, reverseStepFactor n i

theorem reverseProduct_succ (n h : ℕ) :
    reverseProduct n (h + 1) =
      reverseProduct n h * reverseStepFactor n h := by
  simp [reverseProduct, Finset.prod_range_succ]

/-- Exact one-step reverse identity, cleared only of the power of three. -/
theorem reverse_step_scaled {n : ℕ} (hn : 0 < n) :
    (3 : ℚ) ^ (n % 2) * (n : ℚ) =
      2 * (shortcut n : ℚ) *
        (if n % 2 = 1 then reverseOddFactor (shortcut n) else 1) := by
  rcases Nat.mod_two_eq_zero_or_one n with heven | hodd
  · have hstep := two_mul_shortcut_of_even heven
    simp [heven]
    exact_mod_cast hstep.symm
  · have hstep := two_mul_shortcut_of_odd hodd
    have hspos : (shortcut n : ℚ) ≠ 0 := by
      exact_mod_cast (Nat.ne_of_gt (shortcut_pos hn))
    simp only [hodd, pow_one, if_pos, reverseOddFactor]
    have hstepQ :
        (2 : ℚ) * (shortcut n : ℚ) = (3 : ℚ) * (n : ℚ) + 1 := by
      exact_mod_cast hstep
    calc
      (3 : ℚ) * (n : ℚ) = 2 * (shortcut n : ℚ) - 1 := by linarith
      _ = 2 * (shortcut n : ℚ) *
          (1 - 1 / (2 * (shortcut n : ℚ))) := by
            field_simp [hspos]

/-- Exact reverse-product identity with the power of three cleared. -/
theorem reverse_product_scaled {n : ℕ} (hn : 0 < n) (h : ℕ) :
    (3 : ℚ) ^ (oddCount n h) * (n : ℚ) =
      (2 : ℚ) ^ h * (orbit h n : ℚ) * reverseProduct n h := by
  induction h with
  | zero => simp [reverseProduct]
  | succ h ih =>
      have hlocal :
          (3 : ℚ) ^ (parityBit n h : ℕ) * (orbit h n : ℚ) =
            2 * (orbit (h + 1) n : ℚ) * reverseStepFactor n h := by
        simpa [reverseStepFactor, parityBit, orbit_succ] using
          reverse_step_scaled (orbit_pos hn h)
      rw [oddCount_succ, reverseProduct_succ]
      calc
        (3 : ℚ) ^ (oddCount n h + (parityBit n h : ℕ)) * (n : ℚ) =
            (3 : ℚ) ^ (parityBit n h : ℕ) *
              ((3 : ℚ) ^ (oddCount n h) * (n : ℚ)) := by
                rw [pow_add]
                ring
        _ = (3 : ℚ) ^ (parityBit n h : ℕ) *
              ((2 : ℚ) ^ h * (orbit h n : ℚ) * reverseProduct n h) := by
                rw [ih]
        _ = (2 : ℚ) ^ h *
              ((3 : ℚ) ^ (parityBit n h : ℕ) * (orbit h n : ℚ)) *
                reverseProduct n h := by ring
        _ = (2 : ℚ) ^ h *
              (2 * (orbit (h + 1) n : ℚ) * reverseStepFactor n h) *
                reverseProduct n h := by rw [hlocal]
        _ = (2 : ℚ) ^ (h + 1) * (orbit (h + 1) n : ℚ) *
              (reverseProduct n h * reverseStepFactor n h) := by
                rw [pow_succ]
                ring

/-- Exact reverse product in the manuscript normalization. -/
theorem reverse_product_identity {n : ℕ} (hn : 0 < n) (h : ℕ) :
    (n : ℚ) =
      ((2 : ℚ) ^ h * (orbit h n : ℚ) /
        (3 : ℚ) ^ (oddCount n h)) * reverseProduct n h := by
  have hthree : (3 : ℚ) ^ (oddCount n h) ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [div_mul_eq_mul_div]
  apply (eq_div_iff hthree).2
  simpa [mul_assoc, mul_comm, mul_left_comm] using reverse_product_scaled hn h

/-- The loss variable in one reverse step. -/
def reverseLoss (n i : ℕ) : ℚ :=
  if (parityBit n i : ℕ) = 1 then
    1 / (2 * (orbit (i + 1) n : ℚ))
  else 0

theorem reverseStepFactor_eq_one_sub_reverseLoss (n i : ℕ) :
    reverseStepFactor n i = 1 - reverseLoss n i := by
  by_cases hodd : (parityBit n i : ℕ) = 1
  · simp [reverseStepFactor, reverseOddFactor, reverseLoss, hodd]
  · simp [reverseStepFactor, reverseOddFactor, reverseLoss, hodd]

theorem reverseProduct_eq_prod_loss (n h : ℕ) :
    reverseProduct n h =
      ∏ i ∈ Finset.range h, (1 - reverseLoss n i) := by
  simp [reverseProduct, reverseStepFactor_eq_one_sub_reverseLoss]

theorem shortcut_gt_of_odd {x : ℕ} (hodd : x % 2 = 1) : x < shortcut x := by
  have hstep := two_mul_shortcut_of_odd hodd
  omega

theorem firstPassage_odd_following_gt {Y n h i : ℕ}
    (hfp : IsFirstPassage Y n h) (hi : i < h)
    (hodd : (parityBit n i : ℕ) = 1) :
    Y < orbit (i + 1) n := by
  have hprev : Y < orbit i n := hfp.2 i hi
  have hparity : orbit i n % 2 = 1 := hodd
  have hinc := shortcut_gt_of_odd hparity
  simpa [orbit_succ] using hprev.trans hinc

theorem reverseLoss_nonneg (n i : ℕ) : 0 ≤ reverseLoss n i := by
  by_cases hodd : (parityBit n i : ℕ) = 1
  · simp [reverseLoss, hodd]
  · simp [reverseLoss, hodd]

theorem reverseLoss_le_one {n : ℕ} (hn : 0 < n) (i : ℕ) :
    reverseLoss n i ≤ 1 := by
  by_cases hodd : (parityBit n i : ℕ) = 1
  · simp only [reverseLoss, hodd, if_pos]
    have hxpos : 0 < orbit (i + 1) n := orbit_pos hn (i + 1)
    have hden : (1 : ℚ) ≤ 2 * (orbit (i + 1) n : ℚ) := by
      exact_mod_cast (show 1 ≤ 2 * orbit (i + 1) n by omega)
    simpa using one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 1) hden
  · simp [reverseLoss, hodd]

theorem reverseLoss_le_firstPassage {Y n h i : ℕ}
    (hY : 0 < Y) (hfp : IsFirstPassage Y n h) (hi : i < h) :
    reverseLoss n i ≤ 1 / (2 * (Y : ℚ)) := by
  by_cases hodd : (parityBit n i : ℕ) = 1
  · simp only [reverseLoss, hodd, if_pos]
    have hnext := firstPassage_odd_following_gt hfp hi hodd
    have hdenpos : (0 : ℚ) < 2 * (Y : ℚ) := by positivity
    have hdenle :
        (2 : ℚ) * (Y : ℚ) ≤ 2 * (orbit (i + 1) n : ℚ) := by
      exact_mod_cast (show 2 * Y ≤ 2 * orbit (i + 1) n by omega)
    exact one_div_le_one_div_of_le hdenpos hdenle
  · simp [reverseLoss, hodd]

/-- Elementary finite-product form of `prod (1-u_i) ≥ 1-sum u_i`. -/
theorem one_sub_sum_le_prod {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (u : ι → ℚ)
    (hu : ∀ i ∈ s, 0 ≤ u i ∧ u i ≤ 1) :
    1 - ∑ i ∈ s, u i ≤ ∏ i ∈ s, (1 - u i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      have hua := hu a (by simp)
      have hus : ∀ i ∈ s, 0 ≤ u i ∧ u i ≤ 1 := by
        intro i hi
        exact hu i (by simp [hi])
      have hsum : 0 ≤ ∑ i ∈ s, u i :=
        Finset.sum_nonneg fun i hi => (hus i hi).1
      have hfactor : 0 ≤ 1 - u a := sub_nonneg.mpr hua.2
      rw [Finset.sum_insert ha, Finset.prod_insert ha]
      calc
        1 - (u a + ∑ i ∈ s, u i) ≤
            (1 - u a) * (1 - ∑ i ∈ s, u i) := by
              nlinarith [hua.1]
        _ ≤ (1 - u a) * ∏ i ∈ s, (1 - u i) :=
          mul_le_mul_of_nonneg_left (ih hus) hfactor

theorem reverseProduct_bounds {Y n h : ℕ}
    (hn : 0 < n) (hY : 0 < Y) (hfp : IsFirstPassage Y n h) :
    1 - (h : ℚ) / (2 * (Y : ℚ)) ≤ reverseProduct n h ∧
      reverseProduct n h ≤ 1 := by
  have hloss :
      ∀ i ∈ Finset.range h, 0 ≤ reverseLoss n i ∧ reverseLoss n i ≤ 1 := by
    intro i hi
    exact ⟨reverseLoss_nonneg n i, reverseLoss_le_one hn i⟩
  have hsum :
      ∑ i ∈ Finset.range h, reverseLoss n i ≤
        (h : ℚ) / (2 * (Y : ℚ)) := by
    calc
      ∑ i ∈ Finset.range h, reverseLoss n i ≤
          ∑ _i ∈ Finset.range h, (1 / (2 * (Y : ℚ)) : ℚ) := by
            apply Finset.sum_le_sum
            intro i hi
            exact reverseLoss_le_firstPassage hY hfp (Finset.mem_range.mp hi)
      _ = (h : ℚ) / (2 * (Y : ℚ)) := by
        simp
        ring
  rw [reverseProduct_eq_prod_loss]
  constructor
  · calc
      1 - (h : ℚ) / (2 * (Y : ℚ)) ≤
          1 - ∑ i ∈ Finset.range h, reverseLoss n i := by linarith
      _ ≤ ∏ i ∈ Finset.range h, (1 - reverseLoss n i) :=
        one_sub_sum_le_prod _ _ hloss
  · apply Finset.prod_le_one₀
    · intro i hi
      exact sub_nonneg.mpr (hloss i hi).2
    · intro i hi
      linarith [(hloss i hi).1]

/-- The uncorrected reverse scale `2^h y / 3^s`. -/
def reverseScale (n h : ℕ) : ℚ :=
  (2 : ℚ) ^ h * (orbit h n : ℚ) / (3 : ℚ) ^ (oddCount n h)

theorem reverseScale_nonneg (n h : ℕ) : 0 ≤ reverseScale n h := by
  unfold reverseScale
  positivity

/-- First-passage reverse bounds in exact rational arithmetic. -/
theorem firstPassage_reverse_bounds {Y n h : ℕ}
    (hn : 0 < n) (hY : 0 < Y) (hfp : IsFirstPassage Y n h) :
    (1 - (h : ℚ) / (2 * (Y : ℚ))) * reverseScale n h ≤ (n : ℚ) ∧
      (n : ℚ) ≤ reverseScale n h := by
  have hp := reverseProduct_bounds hn hY hfp
  have hA := reverseScale_nonneg n h
  have hid : (n : ℚ) = reverseScale n h * reverseProduct n h := by
    simpa [reverseScale] using reverse_product_identity hn h
  rw [hid]
  constructor
  · simpa [mul_comm] using mul_le_mul_of_nonneg_left hp.1 hA
  · simpa using mul_le_mul_of_nonneg_left hp.2 hA

theorem reverseScale_three_le_of_same_landing {n₁ n₂ h y : ℕ}
    (hy₁ : orbit h n₁ = y) (hy₂ : orbit h n₂ = y)
    (hs : oddCount n₁ h < oddCount n₂ h) :
    3 * reverseScale n₂ h ≤ reverseScale n₁ h := by
  let N : ℚ := (2 : ℚ) ^ h * (y : ℚ)
  let d₁ : ℚ := (3 : ℚ) ^ (oddCount n₁ h)
  let d₂ : ℚ := (3 : ℚ) ^ (oddCount n₂ h)
  have hd₁ : 0 < d₁ := by
    dsimp [d₁]
    positivity
  have hd₂ : 0 < d₂ := by
    dsimp [d₂]
    positivity
  have hN : 0 ≤ N := by
    dsimp [N]
    positivity
  have hpow : 3 * d₁ ≤ d₂ := by
    dsimp [d₁, d₂]
    have hp :
        (3 : ℚ) ^ (oddCount n₁ h + 1) ≤
          (3 : ℚ) ^ (oddCount n₂ h) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    simpa [pow_succ, mul_comm] using hp
  have hcross : 3 * N * d₁ ≤ N * d₂ := by
    have := mul_le_mul_of_nonneg_left hpow hN
    simpa [mul_assoc, mul_comm, mul_left_comm] using this
  simp only [reverseScale, hy₁, hy₂]
  change 3 * (N / d₂) ≤ N / d₁
  rw [← mul_div_assoc]
  exact (div_le_div_iff₀ hd₂ hd₁).2 hcross

/-- A nonempty tagged fiber in one half-open dyadic shell has one
odd count. -/
theorem oddCount_rigidity {M Y h y n₁ n₂ : ℕ}
    (hn₁ : n₁ ∈ dyadicShell M) (hn₂ : n₂ ∈ dyadicShell M)
    (hY : 0 < Y)
    (hsmall : (h : ℚ) / (2 * (Y : ℚ)) ≤ 1 / 3)
    (hfp₁ : IsFirstPassage Y n₁ h) (hy₁ : orbit h n₁ = y)
    (hfp₂ : IsFirstPassage Y n₂ h) (hy₂ : orbit h n₂ = y) :
    oddCount n₁ h = oddCount n₂ h := by
  have hn₁pos : 0 < n₁ := by
    have := (mem_dyadicShell.mp hn₁).1
    have hpowpos : 0 < 2 ^ M := pow_pos (by omega) M
    omega
  have hn₂pos : 0 < n₂ := by
    have := (mem_dyadicShell.mp hn₂).1
    have hpowpos : 0 < 2 ^ M := pow_pos (by omega) M
    omega
  have hb₁ := firstPassage_reverse_bounds hn₁pos hY hfp₁
  have hb₂ := firstPassage_reverse_bounds hn₂pos hY hfp₂
  have hA₁ := reverseScale_nonneg n₁ h
  have hA₂ := reverseScale_nonneg n₂ h
  rcases lt_trichotomy (oddCount n₁ h) (oddCount n₂ h) with hs | hs | hs
  · have hscale := reverseScale_three_le_of_same_landing hy₁ hy₂ hs
    have htwiceQ : (2 : ℚ) * (n₂ : ℚ) ≤ (n₁ : ℚ) := by
      nlinarith
    have htwice : 2 * n₂ ≤ n₁ := by exact_mod_cast htwiceQ
    have hn₁lt : n₁ < 2 ^ (M + 1) := (mem_dyadicShell.mp hn₁).2
    have hn₂lo : 2 ^ M ≤ n₂ := (mem_dyadicShell.mp hn₂).1
    rw [pow_succ] at hn₁lt
    omega
  · exact hs
  · have hscale := reverseScale_three_le_of_same_landing hy₂ hy₁ hs
    have htwiceQ : (2 : ℚ) * (n₁ : ℚ) ≤ (n₂ : ℚ) := by
      nlinarith
    have htwice : 2 * n₁ ≤ n₂ := by exact_mod_cast htwiceQ
    have hn₂lt : n₂ < 2 ^ (M + 1) := (mem_dyadicShell.mp hn₂).2
    have hn₁lo : 2 ^ M ≤ n₁ := (mem_dyadicShell.mp hn₁).1
    rw [pow_succ] at hn₂lt
    omega

/-- Sources in one dyadic shell with one first-passage time and landing. -/
noncomputable def taggedFiber (M Y h y : ℕ) : Finset ℕ := by
  classical
  exact (dyadicShell M).filter fun n => IsFirstPassage Y n h ∧ orbit h n = y

@[simp] theorem mem_taggedFiber {M Y h y n : ℕ} :
    n ∈ taggedFiber M Y h y ↔
      n ∈ dyadicShell M ∧ IsFirstPassage Y n h ∧ orbit h n = y := by
  classical
  simp [taggedFiber, and_assoc]

theorem finset_card_le_one_add_span (s : Finset ℕ) (hs : s.Nonempty) :
    (s.card : ℚ) ≤
      1 + (s.max' hs : ℚ) - (s.min' hs : ℚ) := by
  let a := s.min' hs
  let b := s.max' hs
  have hab : a ≤ b := by
    rcases hs with ⟨x, hx⟩
    exact (s.min'_le x hx).trans (s.le_max' x hx)
  have hsub : s ⊆ Finset.Icc a b := by
    intro x hx
    exact Finset.mem_Icc.mpr ⟨s.min'_le x hx, s.le_max' x hx⟩
  have hcardNat : s.card ≤ b + 1 - a := by
    have := Finset.card_le_card hsub
    simpa using this
  have hcast : (s.card : ℚ) ≤ ((b + 1 - a : ℕ) : ℚ) := by
    exact_mod_cast hcardNat
  have hsubcast : ((b + 1 - a : ℕ) : ℚ) = (b : ℚ) + 1 - (a : ℚ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_add]
    norm_num
  change (s.card : ℚ) ≤ 1 + (b : ℚ) - (a : ℚ)
  linarith

theorem taggedFiber_algebra {M Y h : ℕ}
    (hY : 0 < Y)
    (hsmall : (h : ℚ) / (2 * (Y : ℚ)) ≤ 1 / 3) :
    ((h : ℚ) / (2 * (Y : ℚ))) *
          ((2 : ℚ) ^ (M + 1) /
            (1 - (h : ℚ) / (2 * (Y : ℚ)))) =
      2 * (h : ℚ) * (2 : ℚ) ^ M /
        (2 * (Y : ℚ) - (h : ℚ)) := by
  have hYQ : (0 : ℚ) < 2 * (Y : ℚ) := by positivity
  have hden : (0 : ℚ) < 2 * (Y : ℚ) - (h : ℚ) := by
    have hscaled := (div_le_iff₀ hYQ).mp hsmall
    have : (h : ℚ) ≤ (2 * (Y : ℚ)) / 3 := by
      nlinarith
    nlinarith
  field_simp
  rw [pow_succ]
  ring

/-- The tagged-fiber estimate as a rational cardinality bound. -/
theorem taggedFiber_bound {M Y h y : ℕ}
    (hY : 0 < Y)
    (hsmall : (h : ℚ) / (2 * (Y : ℚ)) ≤ 1 / 3) :
    ((taggedFiber M Y h y).card : ℚ) ≤
      1 + 2 * (h : ℚ) * (2 : ℚ) ^ M /
        (2 * (Y : ℚ) - (h : ℚ)) := by
  classical
  by_cases hf : (taggedFiber M Y h y).Nonempty
  · rcases hf with ⟨n₀, hn₀⟩
    let A : ℚ := reverseScale n₀ h
    let ε : ℚ := (h : ℚ) / (2 * (Y : ℚ))
    have htag₀ := mem_taggedFiber.mp hn₀
    have hn₀pos : 0 < n₀ := by
      have hlo := (mem_dyadicShell.mp htag₀.1).1
      have hp : 0 < 2 ^ M := pow_pos (by omega) M
      omega
    have hb₀ := firstPassage_reverse_bounds hn₀pos hY htag₀.2.1
    have hεnonneg : 0 ≤ ε := by
      dsimp [ε]
      positivity
    have hεle : ε ≤ 1 / 3 := hsmall
    have hfactor : 0 < 1 - ε := by linarith
    have hAupper : A < (2 : ℚ) ^ (M + 1) / (1 - ε) := by
      have hn₀ltNat := (mem_dyadicShell.mp htag₀.1).2
      have hn₀lt : (n₀ : ℚ) < (2 : ℚ) ^ (M + 1) := by
        exact_mod_cast hn₀ltNat
      apply (lt_div_iff₀ hfactor).2
      dsimp [A, ε] at hb₀ ⊢
      nlinarith
    have hsameScale :
        ∀ n ∈ taggedFiber M Y h y, reverseScale n h = A := by
      intro n hn
      have htag := mem_taggedFiber.mp hn
      have hs := oddCount_rigidity htag₀.1 htag.1 hY hsmall
        htag₀.2.1 htag₀.2.2 htag.2.1 htag.2.2
      simp only [reverseScale, htag₀.2.2, htag.2.2, hs, A]
    have hbounds :
        ∀ n ∈ taggedFiber M Y h y,
          (1 - ε) * A ≤ (n : ℚ) ∧ (n : ℚ) ≤ A := by
      intro n hn
      have htag := mem_taggedFiber.mp hn
      have hnpos : 0 < n := by
        have hlo := (mem_dyadicShell.mp htag.1).1
        have hp : 0 < 2 ^ M := pow_pos (by omega) M
        omega
      have hb := firstPassage_reverse_bounds hnpos hY htag.2.1
      rw [hsameScale n hn] at hb
      simpa [ε] using hb
    have hmaxmem : (taggedFiber M Y h y).max' ⟨n₀, hn₀⟩ ∈
        taggedFiber M Y h y := Finset.max'_mem _ _
    have hminmem : (taggedFiber M Y h y).min' ⟨n₀, hn₀⟩ ∈
        taggedFiber M Y h y := Finset.min'_mem _ _
    have hspan := finset_card_le_one_add_span
      (taggedFiber M Y h y) ⟨n₀, hn₀⟩
    have hcardA : ((taggedFiber M Y h y).card : ℚ) ≤ 1 + ε * A := by
      have hmax := (hbounds _ hmaxmem).2
      have hmin := (hbounds _ hminmem).1
      nlinarith
    have hmul : ε * A ≤ ε *
        ((2 : ℚ) ^ (M + 1) / (1 - ε)) :=
      mul_le_mul_of_nonneg_left (le_of_lt hAupper) hεnonneg
    calc
      ((taggedFiber M Y h y).card : ℚ) ≤ 1 + ε * A := hcardA
      _ ≤ 1 + ε * ((2 : ℚ) ^ (M + 1) / (1 - ε)) := by linarith
      _ = 1 + 2 * (h : ℚ) * (2 : ℚ) ^ M /
          (2 * (Y : ℚ) - (h : ℚ)) := by
            rw [taggedFiber_algebra hY hsmall]
  · have hempty : taggedFiber M Y h y = ∅ := Finset.not_nonempty_iff_eq_empty.mp hf
    rw [hempty]
    simp
    have hden : (0 : ℚ) < 2 * (Y : ℚ) - (h : ℚ) := by
      have hYQ : (0 : ℚ) < 2 * (Y : ℚ) := by positivity
      have hscaled := (div_le_iff₀ hYQ).mp hsmall
      have : (h : ℚ) ≤ (2 * (Y : ℚ)) / 3 := by
        nlinarith
      nlinarith
    positivity

end FirstPassageLinearTransport

end

/- From FirstPassageLinearTransport.Transport.lean. -/
section

/-
Copyright (c) 2026 Idris Ali Shaik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Idris Ali Shaik
-/


/-!
# Arbitrary-target first-passage transport

This module formalizes the uniform tagged-fiber bound and arbitrary-target
linear transport.
-/

namespace FirstPassageLinearTransport

/-- A tagged first-passage fiber has uniformly bounded cardinality. -/
theorem taggedFiber_bound_uniform {M Y H h y : ℕ}
    (hY : 0 < Y) (hpos : 1 ≤ h) (hhH : h ≤ H)
    (hHY : (H : ℚ) / (2 * (Y : ℚ)) ≤ 1 / 3)
    (hYM : Y < 2 ^ M) :
    ((taggedFiber M Y h y).card : ℚ) ≤
      (5 / 2 : ℚ) * (H : ℚ) * (2 : ℚ) ^ M / (Y : ℚ) := by
  have hYQ : (0 : ℚ) < (Y : ℚ) := by exact_mod_cast hY
  have htwoY : (0 : ℚ) < 2 * (Y : ℚ) := by positivity
  have hhHq : (h : ℚ) ≤ (H : ℚ) := by exact_mod_cast hhH
  have hsmall : (h : ℚ) / (2 * (Y : ℚ)) ≤ 1 / 3 := by
    exact (div_le_div_of_nonneg_right hhHq (by positivity)).trans hHY
  have hscaled := (div_le_iff₀ htwoY).mp hHY
  have hHupper : (H : ℚ) ≤ 2 * (Y : ℚ) / 3 := by
    nlinarith
  have hden : (0 : ℚ) < 2 * (Y : ℚ) - (h : ℚ) := by
    nlinarith
  have hdenLower : (4 / 3 : ℚ) * (Y : ℚ) ≤
      2 * (Y : ℚ) - (h : ℚ) := by
    nlinarith
  have hratioCross :
      (2 * (h : ℚ)) * (Y : ℚ) ≤
        ((3 / 2 : ℚ) * (H : ℚ)) *
          (2 * (Y : ℚ) - (h : ℚ)) := by
    have hleft :
        (2 * (h : ℚ)) * (Y : ℚ) ≤
          (2 * (H : ℚ)) * (Y : ℚ) := by
      exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    have hright :
        (2 * (H : ℚ)) * (Y : ℚ) ≤
          ((3 / 2 : ℚ) * (H : ℚ)) *
            (2 * (Y : ℚ) - (h : ℚ)) := by
      have := mul_le_mul_of_nonneg_left hdenLower
        (show 0 ≤ (3 / 2 : ℚ) * (H : ℚ) by positivity)
      nlinarith
    exact hleft.trans hright
  have hratio :
      (2 * (h : ℚ)) / (2 * (Y : ℚ) - (h : ℚ)) ≤
        ((3 / 2 : ℚ) * (H : ℚ)) / (Y : ℚ) := by
    exact (div_le_div_iff₀ hden hYQ).2 hratioCross
  have hpowNonneg : (0 : ℚ) ≤ (2 : ℚ) ^ M := by positivity
  have hterm :
      2 * (h : ℚ) * (2 : ℚ) ^ M /
          (2 * (Y : ℚ) - (h : ℚ)) ≤
        (3 / 2 : ℚ) * (H : ℚ) * (2 : ℚ) ^ M / (Y : ℚ) := by
    have := mul_le_mul_of_nonneg_right hratio hpowNonneg
    simpa [div_mul_eq_mul_div, mul_assoc] using this
  have hYMq : (Y : ℚ) < (2 : ℚ) ^ M := by exact_mod_cast hYM
  have hone : (1 : ℚ) ≤ (H : ℚ) * (2 : ℚ) ^ M / (Y : ℚ) := by
    apply (le_div_iff₀ hYQ).2
    have hHone : (1 : ℚ) ≤ (H : ℚ) := by exact_mod_cast (hpos.trans hhH)
    have hPowLe : (2 : ℚ) ^ M ≤ (H : ℚ) * (2 : ℚ) ^ M := by
      simpa using mul_le_mul_of_nonneg_right hHone hpowNonneg
    simpa using (le_of_lt hYMq).trans hPowLe
  have hraw := taggedFiber_bound (M := M) (Y := Y) (h := h) (y := y) hY hsmall
  have hterm' :
      2 * (h : ℚ) * (2 : ℚ) ^ M /
          (2 * (Y : ℚ) - (h : ℚ)) ≤
        (3 / 2 : ℚ) * ((H : ℚ) * (2 : ℚ) ^ M / (Y : ℚ)) := by
    calc
      2 * (h : ℚ) * (2 : ℚ) ^ M /
          (2 * (Y : ℚ) - (h : ℚ)) ≤
          (3 / 2 : ℚ) * (H : ℚ) * (2 : ℚ) ^ M / (Y : ℚ) := hterm
      _ = (3 / 2 : ℚ) * ((H : ℚ) * (2 : ℚ) ^ M / (Y : ℚ)) := by ring
  have hfinal :
      ((taggedFiber M Y h y).card : ℚ) ≤
        (5 / 2 : ℚ) * ((H : ℚ) * (2 : ℚ) ^ M / (Y : ℚ)) := by
    nlinarith
  convert hfinal using 1
  ring

theorem card_biUnion_le_sum {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s : Finset α) (f : α → Finset β) :
    (s.biUnion f).card ≤ ∑ a ∈ s, (f a).card := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.biUnion_insert]
      calc
        (f a ∪ s.biUnion f).card ≤ (f a).card + (s.biUnion f).card :=
          Finset.card_union_le _ _
        _ ≤ (f a).card + ∑ x ∈ s, (f x).card := by omega
        _ = ∑ x ∈ insert a s, (f x).card := by simp [ha]

/-- All sources represented by a target cell with passage time in `1,...,H`.
The `range H` parametrization uses the actual time `t+1`. -/
noncomputable def transportedSources (M Y H : ℕ) (B : Finset ℕ) : Finset ℕ := by
  classical
  exact (Finset.range H).biUnion fun t =>
    B.biUnion fun y => taggedFiber M Y (t + 1) y

@[simp] theorem mem_transportedSources {M Y H n : ℕ} {B : Finset ℕ} :
    n ∈ transportedSources M Y H B ↔
      n ∈ dyadicShell M ∧
        ∃ h : ℕ, 1 ≤ h ∧ h ≤ H ∧ IsFirstPassage Y n h ∧ orbit h n ∈ B := by
  classical
  constructor
  · intro hn
    unfold transportedSources at hn
    rcases Finset.mem_biUnion.mp hn with ⟨t, ht, hn⟩
    rcases Finset.mem_biUnion.mp hn with ⟨y, hy, hn⟩
    have htag := mem_taggedFiber.mp hn
    refine ⟨htag.1, t + 1, by omega, ?_, htag.2.1, ?_⟩
    · exact Finset.mem_range.mp ht
    · simpa [htag.2.2] using hy
  · rintro ⟨hShell, h, hpos, hhH, hfp, hB⟩
    unfold transportedSources
    have ht : h - 1 < H := by omega
    have htime : h - 1 + 1 = h := by omega
    apply Finset.mem_biUnion.mpr
    refine ⟨h - 1, Finset.mem_range.mpr ht, ?_⟩
    apply Finset.mem_biUnion.mpr
    refine ⟨orbit h n, hB, ?_⟩
    simpa [htime] using
      (mem_taggedFiber.mpr ⟨hShell, hfp, rfl⟩ :
        n ∈ taggedFiber M Y h (orbit h n))

/-- Arbitrary-target linear transport. -/
theorem arbitraryTarget_linear_transport {M Y H : ℕ} (B : Finset ℕ)
    (hY : 0 < Y) (_hH : 1 ≤ H)
    (hHY : (H : ℚ) / (2 * (Y : ℚ)) ≤ 1 / 3)
    (hYM : Y < 2 ^ M) :
    ((transportedSources M Y H B).card : ℚ) ≤
      (5 / 2 : ℚ) * (H : ℚ) ^ 2 * (2 : ℚ) ^ M /
        (Y : ℚ) * (B.card : ℚ) := by
  classical
  have houter := card_biUnion_le_sum (Finset.range H)
    (fun t => B.biUnion fun y => taggedFiber M Y (t + 1) y)
  have hinner :
      ∀ t ∈ Finset.range H,
        (B.biUnion fun y => taggedFiber M Y (t + 1) y).card ≤
          ∑ y ∈ B, (taggedFiber M Y (t + 1) y).card := by
    intro t _ht
    exact card_biUnion_le_sum B fun y => taggedFiber M Y (t + 1) y
  have hcardNat :
      (transportedSources M Y H B).card ≤
        ∑ t ∈ Finset.range H, ∑ y ∈ B,
          (taggedFiber M Y (t + 1) y).card := by
    unfold transportedSources
    calc
      ((Finset.range H).biUnion fun t =>
          B.biUnion fun y => taggedFiber M Y (t + 1) y).card ≤
          ∑ t ∈ Finset.range H,
            (B.biUnion fun y => taggedFiber M Y (t + 1) y).card := houter
      _ ≤ ∑ t ∈ Finset.range H, ∑ y ∈ B,
          (taggedFiber M Y (t + 1) y).card := by
            apply Finset.sum_le_sum
            intro t ht
            exact hinner t ht
  have hcardQ :
      ((transportedSources M Y H B).card : ℚ) ≤
        ∑ t ∈ Finset.range H, ∑ y ∈ B,
          ((taggedFiber M Y (t + 1) y).card : ℚ) := by
    exact_mod_cast hcardNat
  let K : ℚ := (5 / 2 : ℚ) * (H : ℚ) * (2 : ℚ) ^ M / (Y : ℚ)
  calc
    ((transportedSources M Y H B).card : ℚ) ≤
        ∑ t ∈ Finset.range H, ∑ y ∈ B,
          ((taggedFiber M Y (t + 1) y).card : ℚ) := hcardQ
    _ ≤ ∑ _t ∈ Finset.range H, ∑ _y ∈ B, K := by
      apply Finset.sum_le_sum
      intro t ht
      apply Finset.sum_le_sum
      intro y _hy
      exact taggedFiber_bound_uniform hY (by omega)
        (by simpa using Finset.mem_range.mp ht) hHY hYM
    _ = (5 / 2 : ℚ) * (H : ℚ) ^ 2 * (2 : ℚ) ^ M /
        (Y : ℚ) * (B.card : ℚ) := by
      simp [K]
      ring


end FirstPassageLinearTransport

end

/- From FirstPassageLinearTransport.Pullback.lean. -/
section

/-
Copyright (c) 2026 Idris Ali Shaik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Idris Ali Shaik
-/



/-!
# Closed stopped map and first-passage pullback

This module formalizes the exact stopped-map algebra of Section 5 before any
density estimate is applied.  A `StageSetup` records the eventual scalar
shell inequalities; the parameter-choice module will construct it.
-/

namespace FirstPassageLinearTransport

open scoped Real

noncomputable section

/-- Shell-scaled first-passage target `2^floor(rM)`. -/
noncomputable def targetScale (r : ℝ) (M : ℕ) : ℕ :=
  2 ^ ⌊r * M⌋₊

/-- The exact scalar interface required by one stopped-map stage. -/
structure StageSetup (r eta : ℝ) where
  M0 : ℕ
  r_pos : 0 < r
  r_lt_one : r < 1
  eta_pos : 0 < eta
  eta_le_one : eta ≤ 1
  target_one_lt : ∀ M, M0 ≤ M → 1 < targetScale r M
  target_lt_shell : ∀ M, M0 ≤ M → targetScale r M < 2 ^ M
  horizon_small : ∀ M, M0 ≤ M →
    (M : ℚ) / (2 * (targetScale r M : ℚ)) ≤ 1 / 3
  terminal_budget : ∀ M, M0 ≤ M →
    centralOrbitScale M * ((2 : ℝ) ^ (M + 1)) ^ (1 + eta) ≤
      targetScale r M

/-- Least passage time at most `H`, totalized as zero if no such time
exists. -/
noncomputable def boundedFirstPassage (Y H n : ℕ) : ℕ := by
  classical
  exact if h : ∃ k : ℕ, k ≤ H ∧ orbit k n ≤ Y then Nat.find h else 0

theorem boundedFirstPassage_eq_find {Y H n : ℕ}
    (h : ∃ k : ℕ, k ≤ H ∧ orbit k n ≤ Y) :
    boundedFirstPassage Y H n = Nat.find h := by
  classical
  unfold boundedFirstPassage
  rw [dif_pos h]

theorem boundedFirstPassage_le {Y H n : ℕ}
    (h : ∃ k : ℕ, k ≤ H ∧ orbit k n ≤ Y) :
    boundedFirstPassage Y H n ≤ H := by
  rw [boundedFirstPassage_eq_find h]
  exact (Nat.find_spec h).1

theorem boundedFirstPassage_spec {Y H n : ℕ}
    (h : ∃ k : ℕ, k ≤ H ∧ orbit k n ≤ Y) :
    orbit (boundedFirstPassage Y H n) n ≤ Y := by
  rw [boundedFirstPassage_eq_find h]
  exact (Nat.find_spec h).2

theorem boundedFirstPassage_isFirstPassage {Y H n : ℕ}
    (h : ∃ k : ℕ, k ≤ H ∧ orbit k n ≤ Y) :
    IsFirstPassage Y n (boundedFirstPassage Y H n) := by
  refine ⟨boundedFirstPassage_spec h, ?_⟩
  intro j hj
  by_contra hnot
  have hjle : orbit j n ≤ Y := by omega
  have htime := boundedFirstPassage_le h
  have hmin : boundedFirstPassage Y H n ≤ j := by
    rw [boundedFirstPassage_eq_find h]
    exact Nat.find_min' h ⟨by omega, hjle⟩
  omega

/-- Startup-totalized block length. -/
noncomputable def stageLength {r eta : ℝ} (p : StageSetup r eta)
    (n : ℕ) : ℕ :=
  if p.M0 ≤ Nat.log 2 n then
    boundedFirstPassage (targetScale r (Nat.log 2 n)) (Nat.log 2 n) n
  else 0

/-- Total stopped map; every branch is an actual shortcut iterate. -/
noncomputable def stageMap {r eta : ℝ} (p : StageSetup r eta)
    (n : ℕ) : ℕ :=
  orbit (stageLength p n) n

theorem stageMap_is_actual {r eta : ℝ} (p : StageSetup r eta) (n : ℕ) :
    stageMap p n = orbit (stageLength p n) n := rfl

/-- Finite startup enlargement of the maximal-barrier set. -/
def extendedWindow {r eta : ℝ} (p : StageSetup r eta) : Set ℕ :=
  initialWindowGood eta ∪ {n | n < 2 ^ p.M0}

/-- Pullback of a target set through the total stopped map. -/
def firstPassagePullback {r eta : ℝ} (p : StageSetup r eta)
    (S : Set ℕ) : Set ℕ :=
  extendedWindow p ∩ stageMap p ⁻¹' S

theorem initialWindowGood_subset_extendedWindow {r eta : ℝ}
    (p : StageSetup r eta) :
    initialWindowGood eta ⊆ extendedWindow p :=
  Set.subset_union_left

/-- Adding the finite startup window preserves the quantitative density of
the initial barrier-good set. -/
theorem extendedWindow_powerDense {r eta : ℝ}
    (p : StageSetup r eta) :
    PowerDense (extendedWindow p)
      (quadraticWindowGlobalConstant eta)
      (quadraticWindowDensityRate eta) :=
  (initialWindowGood_powerDense p.eta_pos p.eta_le_one).mono_set
    (initialWindowGood_subset_extendedWindow p)

theorem mem_initialWindowGood_of_mem_extended_of_large
    {r eta : ℝ} (p : StageSetup r eta) {n : ℕ}
    (hn : n ∈ extendedWindow p) (hlarge : p.M0 ≤ Nat.log 2 n) :
    n ∈ initialWindowGood eta := by
  rcases hn with hn | hn
  · exact hn
  · have hnlt : n < 2 ^ p.M0 := hn
    have hpow : 2 ^ p.M0 ≤ 2 ^ Nat.log 2 n :=
      Nat.pow_le_pow_right (by norm_num) hlarge
    have hnpos : 0 < n := by
      by_contra hzero
      have : n = 0 := Nat.eq_zero_of_not_pos hzero
      subst n
      have hlarge0 : p.M0 ≤ 0 := by simpa using hlarge
      have hbad := p.target_one_lt 0 hlarge0
      norm_num [targetScale] at hbad
    have hlogle : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 hnpos.ne'
    omega

theorem terminal_witness {r eta : ℝ} (p : StageSetup r eta)
    {M n : ℕ} (hM : p.M0 ≤ M) (hnShell : n ∈ dyadicShell M)
    (hnGood : n ∈ initialWindowGood eta) :
    orbit M n ≤ targetScale r M := by
  have hlog := log_two_eq_of_mem_dyadicShell hnShell
  have henv := hnGood M (by simp [hlog])
  have hnUpperNat : n < 2 ^ (M + 1) := (mem_dyadicShell.mp hnShell).2
  have hnUpper : (n : ℝ) ≤ (2 : ℝ) ^ (M + 1) := by
    exact_mod_cast hnUpperNat.le
  have hpow :
      (n : ℝ) ^ (1 + eta) ≤ ((2 : ℝ) ^ (M + 1)) ^ (1 + eta) :=
    Real.rpow_le_rpow (by positivity) hnUpper (by linarith [p.eta_pos])
  have hscale : 0 ≤ centralOrbitScale M := (centralOrbitScale_pos M).le
  have hreal :
      (orbit M n : ℝ) ≤ targetScale r M :=
    henv.2.trans ((mul_le_mul_of_nonneg_left hpow hscale).trans
      (p.terminal_budget M hM))
  exact_mod_cast hreal

theorem bounded_passage_exists {r eta : ℝ} (p : StageSetup r eta)
    {M n : ℕ} (hM : p.M0 ≤ M) (hnShell : n ∈ dyadicShell M)
    (hnGood : n ∈ initialWindowGood eta) :
    ∃ k : ℕ, k ≤ M ∧ orbit k n ≤ targetScale r M :=
  ⟨M, le_rfl, terminal_witness p hM hnShell hnGood⟩

theorem stageLength_eq_bounded {r eta : ℝ} (p : StageSetup r eta)
    {M n : ℕ} (hM : p.M0 ≤ M) (hnShell : n ∈ dyadicShell M) :
    stageLength p n = boundedFirstPassage (targetScale r M) M n := by
  have hlog := log_two_eq_of_mem_dyadicShell hnShell
  simp [stageLength, hlog, hM]

theorem stageLength_le_shell {r eta : ℝ} (p : StageSetup r eta)
    {M n : ℕ} (hM : p.M0 ≤ M) (hnShell : n ∈ dyadicShell M)
    (hnGood : n ∈ initialWindowGood eta) :
    stageLength p n ≤ M := by
  rw [stageLength_eq_bounded p hM hnShell]
  exact boundedFirstPassage_le (bounded_passage_exists p hM hnShell hnGood)

theorem stageLength_isFirstPassage {r eta : ℝ} (p : StageSetup r eta)
    {M n : ℕ} (hM : p.M0 ≤ M) (hnShell : n ∈ dyadicShell M)
    (hnGood : n ∈ initialWindowGood eta) :
    IsFirstPassage (targetScale r M) n (stageLength p n) := by
  rw [stageLength_eq_bounded p hM hnShell]
  exact boundedFirstPassage_isFirstPassage
    (bounded_passage_exists p hM hnShell hnGood)

theorem stageLength_pos {r eta : ℝ} (p : StageSetup r eta)
    {M n : ℕ} (hM : p.M0 ≤ M) (hnShell : n ∈ dyadicShell M)
    (hnGood : n ∈ initialWindowGood eta) :
    1 ≤ stageLength p n := by
  have hfp := stageLength_isFirstPassage p hM hnShell hnGood
  by_contra hzero
  have hz : stageLength p n = 0 := by omega
  rw [hz] at hfp
  have hnLower : targetScale r M < n :=
    (p.target_lt_shell M hM).trans_le (mem_dyadicShell.mp hnShell).1
  simpa [IsFirstPassage] using (not_le_of_gt hnLower hfp.1)

/-- Bad target cells below the shell target. -/
noncomputable def badTarget (S : Set ℕ) (Y : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 Y).filter (fun y => y ∉ S)

theorem card_badTarget (S : Set ℕ) (Y : ℕ) :
    (badTarget S Y).card = badCount S Y := by
  rfl

/-- Exact shell decomposition: a failed pullback source is either outside
the retained window or belongs to the already-formalized first-passage
transport set for the bad target cells. -/
theorem shellBad_pullback_subset {r eta : ℝ} (p : StageSetup r eta)
    (S : Set ℕ) {M : ℕ} (hM : p.M0 ≤ M) :
    shellBad (firstPassagePullback p S) M ⊆
      shellBad (extendedWindow p) M ∪
        transportedSources M (targetScale r M) M
          (badTarget S (targetScale r M)) := by
  classical
  intro n hn
  rw [shellBad, Finset.mem_filter] at hn
  by_cases hnW : n ∈ extendedWindow p
  · apply Finset.mem_union_right
    have hnGood := mem_initialWindowGood_of_mem_extended_of_large p hnW (by
      simpa [log_two_eq_of_mem_dyadicShell hn.1] using hM)
    have hfp := stageLength_isFirstPassage p hM hn.1 hnGood
    have hpos := stageLength_pos p hM hn.1 hnGood
    have hle := stageLength_le_shell p hM hn.1 hnGood
    apply mem_transportedSources.mpr
    refine ⟨hn.1, stageLength p n, hpos, hle, hfp, ?_⟩
    have hnPull : n ∉ firstPassagePullback p S := hn.2
    have hnotS : stageMap p n ∉ S := by
      intro hs
      exact hnPull ⟨hnW, hs⟩
    have hlandingPos : 1 ≤ stageMap p n :=
      orbit_pos (by
        have hp : 0 < 2 ^ M := by positivity
        exact lt_of_lt_of_le hp (mem_dyadicShell.mp hn.1).1) _
    have hlandingLe : stageMap p n ≤ targetScale r M := hfp.1
    simpa [badTarget, stageMap] using
      (show stageMap p n ∈ badTarget S (targetScale r M) by
        simp [badTarget, hlandingPos, hlandingLe, hnotS])
  · apply Finset.mem_union_left
    simp [shellBad, hn.1, hnW]

theorem card_shellBad_pullback_le {r eta : ℝ} (p : StageSetup r eta)
    (S : Set ℕ) {M : ℕ} (hM : p.M0 ≤ M) :
    (shellBad (firstPassagePullback p S) M).card ≤
      (shellBad (extendedWindow p) M).card +
        (transportedSources M (targetScale r M) M
          (badTarget S (targetScale r M))).card := by
  calc
    _ ≤ ((shellBad (extendedWindow p) M) ∪
        transportedSources M (targetScale r M) M
          (badTarget S (targetScale r M))).card :=
      Finset.card_le_card (shellBad_pullback_subset p S hM)
    _ ≤ _ := Finset.card_union_le _ _

theorem targetScale_pos (r : ℝ) (M : ℕ) : 0 < targetScale r M := by
  unfold targetScale
  positivity

/-- The floor in `targetScale` costs at most one factor of two. -/
theorem targetScale_rpow_neg_le {r D : ℝ} {M : ℕ}
    (hr : 0 ≤ r) (hD0 : 0 ≤ D) (hD1 : D ≤ 1) :
    (targetScale r M : ℝ) ^ (-D) ≤
      2 * Real.exp (-(r * D * M * Real.log 2)) := by
  have hx0 : 0 ≤ r * (M : ℝ) := mul_nonneg hr (Nat.cast_nonneg M)
  have hfloor : r * (M : ℝ) - 1 < (⌊r * (M : ℝ)⌋₊ : ℝ) :=
    Nat.sub_one_lt_floor _
  have hExp :
      -D * (⌊r * (M : ℝ)⌋₊ : ℝ) ≤ D - r * D * M := by
    nlinarith
  calc
    (targetScale r M : ℝ) ^ (-D) =
        (2 : ℝ) ^ (-D * (⌊r * (M : ℝ)⌋₊ : ℝ)) := by
      unfold targetScale
      rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      congr 1
      ring
    _ ≤ (2 : ℝ) ^ (D - r * D * M) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hExp
    _ ≤ (2 : ℝ) ^ (1 - r * D * M) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    _ = 2 * Real.exp (-(r * D * M * Real.log 2)) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
        show Real.log 2 * (1 - r * D * M) =
          Real.log 2 + -(r * D * M * Real.log 2) by ring,
        Real.exp_add, Real.exp_log (by norm_num)]

/-- Elementary polynomial-versus-exponential payment used in (5.14). -/
theorem square_exp_payment {q x : ℝ} (hq : 0 < q) (hx : 0 ≤ x) :
    x ^ 2 * Real.exp (-(q * x)) ≤ 4 / q ^ 2 := by
  let z := q * x / 2
  have hz : 0 ≤ z := by dsimp [z]; positivity
  have hzexp : z ≤ Real.exp z := by
    have h := Real.add_one_le_exp z
    linarith
  have hsq : z ^ 2 ≤ (Real.exp z) ^ 2 :=
    (sq_le_sq₀ hz (Real.exp_pos z).le).2 hzexp
  have hq2 : 0 < q ^ 2 := sq_pos_of_pos hq
  have hcore : x ^ 2 ≤ (4 / q ^ 2) * Real.exp (q * x) := by
    have hexp : (Real.exp z) ^ 2 = Real.exp (q * x) := by
      rw [pow_two, ← Real.exp_add]
      dsimp [z]
      congr 1
      ring
    rw [hexp] at hsq
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hq2).2
    dsimp [z] at hsq
    nlinarith
  have hexpPos : 0 < Real.exp (q * x) := Real.exp_pos _
  calc
    x ^ 2 * Real.exp (-(q * x)) = x ^ 2 / Real.exp (q * x) := by
      rw [Real.exp_neg]
      ring
    _ ≤ 4 / q ^ 2 := (div_le_iff₀ hexpPos).2 (by
      nlinarith [hcore])

/-- The transported part of a failed shell pullback, with the target density
and floor loss already inserted. -/
theorem transportedBad_le {r eta C D : ℝ} (p : StageSetup r eta)
    (S : Set ℕ) (hS : PowerDense S C D)
    {M : ℕ} (hM : p.M0 ≤ M) :
    ((transportedSources M (targetScale r M) M
      (badTarget S (targetScale r M))).card : ℝ) ≤
      5 * C * (M : ℝ) ^ 2 * (2 : ℝ) ^ M *
        Real.exp (-(r * D * M * Real.log 2)) := by
  let Y := targetScale r M
  have hY : 0 < Y := targetScale_pos r M
  have hYone : 1 ≤ Y := hY
  have hYM := p.target_lt_shell M hM
  have hMpos : 1 ≤ M := by
    have hYgt := p.target_one_lt M hM
    by_contra hzero
    have : M = 0 := by omega
    subst M
    have hbad := p.target_one_lt 0 hM
    norm_num [targetScale] at hbad
  have htransportQ := arbitraryTarget_linear_transport
    (M := M) (Y := Y) (H := M) (badTarget S Y)
    hY hMpos (p.horizon_small M hM) hYM
  have htransport :
      ((transportedSources M Y M (badTarget S Y)).card : ℝ) ≤
        (5 / 2 : ℝ) * (M : ℝ) ^ 2 * (2 : ℝ) ^ M /
          (Y : ℝ) * ((badTarget S Y).card : ℝ) := by
    have hcast :
        (((transportedSources M Y M (badTarget S Y)).card : ℚ) : ℝ) ≤
          (((5 / 2 : ℚ) * (M : ℚ) ^ 2 * (2 : ℚ) ^ M /
            (Y : ℚ) * ((badTarget S Y).card : ℚ) : ℚ) : ℝ) :=
      Rat.cast_le.2 htransportQ
    simpa using hcast
  have hbad : ((badTarget S Y).card : ℝ) ≤
      C * (Y : ℝ) ^ (1 - D) := by
    rw [card_badTarget]
    exact hS.bad_bound Y hYone
  have hYreal : (0 : ℝ) < Y := by exact_mod_cast hY
  have hC : 0 < C := hS.C_pos
  have hmain :
      ((transportedSources M Y M (badTarget S Y)).card : ℝ) ≤
        (5 / 2 : ℝ) * C * (M : ℝ) ^ 2 * (2 : ℝ) ^ M *
          (Y : ℝ) ^ (-D) := by
    calc
      _ ≤ (5 / 2 : ℝ) * (M : ℝ) ^ 2 * (2 : ℝ) ^ M /
          (Y : ℝ) * ((badTarget S Y).card : ℝ) := htransport
      _ ≤ (5 / 2 : ℝ) * (M : ℝ) ^ 2 * (2 : ℝ) ^ M /
          (Y : ℝ) * (C * (Y : ℝ) ^ (1 - D)) := by
        exact mul_le_mul_of_nonneg_left hbad (by positivity)
      _ = (5 / 2 : ℝ) * C * (M : ℝ) ^ 2 * (2 : ℝ) ^ M *
          (Y : ℝ) ^ (-D) := by
        rw [show (1 : ℝ) - D = 1 + (-D) by ring,
          Real.rpow_add hYreal, Real.rpow_one]
        field_simp
  have hfloor := targetScale_rpow_neg_le p.r_pos.le hS.D_pos.le hS.D_le_one
    (M := M)
  calc
    _ ≤ (5 / 2 : ℝ) * C * (M : ℝ) ^ 2 * (2 : ℝ) ^ M *
        (Y : ℝ) ^ (-D) := hmain
    _ ≤ (5 / 2 : ℝ) * C * (M : ℝ) ^ 2 * (2 : ℝ) ^ M *
        (2 * Real.exp (-(r * D * M * Real.log 2))) := by
      exact mul_le_mul_of_nonneg_left hfloor (by positivity)
    _ = 5 * C * (M : ℝ) ^ 2 * (2 : ℝ) ^ M *
        Real.exp (-(r * D * M * Real.log 2)) := by ring

/-- Exponential margin available when transport uses `chi < r`. -/
def transportGap (r chi : ℝ) : ℝ := (r - chi) * Real.log 2

theorem transportGap_pos {r chi : ℝ} (hchi : chi < r) :
    0 < transportGap r chi := by
  unfold transportGap
  exact mul_pos (sub_pos.mpr hchi) (Real.log_pos (by norm_num))

/-- Pay the polynomial transport factor from the strict exponent gap
`chi < r`. -/
theorem transportedBad_le_paid
    {r eta C D chi : ℝ} (p : StageSetup r eta)
    (S : Set ℕ) (hS : PowerDense S C D)
    (hchi : chi < r) {M : ℕ} (hM : p.M0 ≤ M) :
    ((transportedSources M (targetScale r M) M
      (badTarget S (targetScale r M))).card : ℝ) ≤
      (20 / transportGap r chi ^ 2) * C * D⁻¹ ^ 2 *
        Real.exp (-(chi * D * Real.log 2 * M)) * (2 : ℝ) ^ M := by
  have hraw := transportedBad_le p S hS hM
  have hq := transportGap_pos hchi
  have hD := hS.D_pos
  have hx : 0 ≤ D * (M : ℝ) := by positivity
  have hpay := square_exp_payment hq hx
  have hexpSplit :
      Real.exp (-(r * D * M * Real.log 2)) =
        Real.exp (-(transportGap r chi * (D * M))) *
          Real.exp (-(chi * D * Real.log 2 * M)) := by
    rw [← Real.exp_add]
    congr 1
    unfold transportGap
    ring
  have hpoly :
      (M : ℝ) ^ 2 *
          Real.exp (-(transportGap r chi * (D * M))) ≤
        (4 / transportGap r chi ^ 2) * D⁻¹ ^ 2 := by
    have hDne : D ≠ 0 := ne_of_gt hD
    calc
      (M : ℝ) ^ 2 * Real.exp (-(transportGap r chi * (D * M))) =
          D⁻¹ ^ 2 *
            ((D * M) ^ 2 *
              Real.exp (-(transportGap r chi * (D * M)))) := by
        field_simp [hDne]
      _ ≤ D⁻¹ ^ 2 * (4 / transportGap r chi ^ 2) :=
        mul_le_mul_of_nonneg_left hpay (by positivity)
      _ = (4 / transportGap r chi ^ 2) * D⁻¹ ^ 2 := by ring
  rw [hexpSplit] at hraw
  calc
    _ ≤ 5 * C * (M : ℝ) ^ 2 * (2 : ℝ) ^ M *
        (Real.exp (-(transportGap r chi * (D * M))) *
          Real.exp (-(chi * D * Real.log 2 * M))) := hraw
    _ = 5 * C *
        ((M : ℝ) ^ 2 *
          Real.exp (-(transportGap r chi * (D * M)))) *
        Real.exp (-(chi * D * Real.log 2 * M)) * (2 : ℝ) ^ M := by ring
    _ ≤ 5 * C *
        ((4 / transportGap r chi ^ 2) * D⁻¹ ^ 2) *
        Real.exp (-(chi * D * Real.log 2 * M)) * (2 : ℝ) ^ M := by
      have hfiveC : 0 ≤ 5 * C := mul_nonneg (by norm_num) hS.C_pos.le
      gcongr
    _ = (20 / transportGap r chi ^ 2) * C * D⁻¹ ^ 2 *
        Real.exp (-(chi * D * Real.log 2 * M)) * (2 : ℝ) ^ M := by ring

/-- The fixed maximal-barrier complement is cheaper than the requested
`chi*D` shell exponent whenever `chi*D ≤ D_eta`. -/
theorem extendedWindow_shellBad_le
    {r eta D chi Dc : ℝ} (p : StageSetup r eta)
    (hDDc : D ≤ Dc)
    (hchi0 : 0 ≤ chi)
    (hDcRate : chi * Dc ≤ quadraticWindowDensityRate eta)
    (M : ℕ) :
    ((shellBad (extendedWindow p) M).card : ℝ) ≤
      2 * quadraticWindowGlobalConstant eta *
        Real.exp (-(chi * D * Real.log 2 * M)) * (2 : ℝ) ^ M := by
  have hW := extendedWindow_powerDense p
  have hcardNat := shellBad_card_le_badCount (extendedWindow p) M
  have hcard :
      ((shellBad (extendedWindow p) M).card : ℝ) ≤
        (badCount (extendedWindow p) (2 ^ (M + 1)) : ℝ) := by
    exact_mod_cast hcardNat
  have hprefix := hW.bad_bound (2 ^ (M + 1))
    (Nat.one_le_pow (M + 1) 2 (by omega))
  norm_num at hprefix
  have hrate : chi * D ≤ quadraticWindowDensityRate eta := by
    exact (mul_le_mul_of_nonneg_left hDDc hchi0).trans hDcRate
  have hExp :
      ((M : ℝ) + 1) * (1 - quadraticWindowDensityRate eta) ≤
        (M : ℝ) + 1 - chi * D * M := by
    have hratePos := hW.D_pos
    have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
    nlinarith
  have hpow :
      ((2 : ℝ) ^ (M + 1)) ^
          (1 - quadraticWindowDensityRate eta) ≤
        (2 : ℝ) ^ ((M : ℝ) + 1 - chi * D * M) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    norm_num at hExp ⊢
    exact hExp
  have hKpos := hW.C_pos.le
  calc
    ((shellBad (extendedWindow p) M).card : ℝ) ≤
        (badCount (extendedWindow p) (2 ^ (M + 1)) : ℝ) := hcard
    _ ≤ quadraticWindowGlobalConstant eta *
        ((2 : ℝ) ^ (M + 1)) ^
          (1 - quadraticWindowDensityRate eta) := hprefix
    _ ≤ quadraticWindowGlobalConstant eta *
        (2 : ℝ) ^ ((M : ℝ) + 1 - chi * D * M) :=
      mul_le_mul_of_nonneg_left hpow hKpos
    _ = 2 * quadraticWindowGlobalConstant eta *
        Real.exp (-(chi * D * Real.log 2 * M)) * (2 : ℝ) ^ M := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
        show Real.log 2 * ((M : ℝ) + 1 - chi * D * M) =
          Real.log 2 + (M : ℝ) * Real.log 2 +
            -(chi * D * Real.log 2 * M) by ring,
        Real.exp_add, Real.exp_add, Real.exp_log (by norm_num),
        Real.exp_nat_mul (Real.log 2) M, Real.exp_log (by norm_num)]
      ring

/-- One-shell prefactor in the dense-set first-passage pullback. -/
def pullbackShellConstant {r eta : ℝ} (p : StageSetup r eta)
    (chi Dc : ℝ) : ℝ :=
  Real.exp (chi * Dc * Real.log 2 * p.M0) +
    2 * quadraticWindowGlobalConstant eta +
    20 / transportGap r chi ^ 2

/-- Global prefactor obtained by summing the pullback shell estimates. -/
def pullbackGlobalConstant {r eta : ℝ} (p : StageSetup r eta)
    (chi Dc : ℝ) : ℝ :=
  2 * pullbackShellConstant p chi Dc /
    (2 * Real.exp (-(chi * Dc * Real.log 2)) - 1)

theorem pullbackShellConstant_pos {r eta chi Dc : ℝ}
    (p : StageSetup r eta) (hchi : chi < r) :
    0 < pullbackShellConstant p chi Dc := by
  unfold pullbackShellConstant
  have hq := transportGap_pos hchi
  have hW := extendedWindow_powerDense p
  have hC := hW.C_pos
  positivity

/-- Uniform all-shell bound underlying the dense-set pullback theorem. -/
theorem firstPassagePullback_shell_bound
    {r eta C D chi Dc : ℝ} (p : StageSetup r eta)
    (S : Set ℕ) (hS : PowerDense S C D)
    (hchi0 : 0 < chi) (hchi : chi < r)
    (hDc0 : 0 < Dc)
    (hDDc : D ≤ Dc)
    (hDcRate : chi * Dc ≤ quadraticWindowDensityRate eta)
    (M : ℕ) :
    ((shellBad (firstPassagePullback p S) M).card : ℝ) ≤
      pullbackShellConstant p chi Dc * (C + 1) * D⁻¹ ^ 2 *
        Real.exp (-(chi * D * Real.log 2 * M)) * (2 : ℝ) ^ M := by
  classical
  have hD0 := hS.D_pos
  have hD1 := hS.D_le_one
  have hC0 := hS.C_pos
  have hC1 : 1 ≤ C + 1 := by linarith
  have hDinv : 1 ≤ D⁻¹ ^ 2 := by
    have hInv : 1 ≤ D⁻¹ := by
      exact (one_le_inv₀ hD0).2 hD1
    exact one_le_pow₀ hInv
  by_cases hlarge : p.M0 ≤ M
  · have hcardNat := card_shellBad_pullback_le p S hlarge
    have hcard :
        ((shellBad (firstPassagePullback p S) M).card : ℝ) ≤
          ((shellBad (extendedWindow p) M).card : ℝ) +
            ((transportedSources M (targetScale r M) M
              (badTarget S (targetScale r M))).card : ℝ) := by
      exact_mod_cast hcardNat
    have hW := extendedWindow_shellBad_le p hDDc hchi0.le hDcRate M
    have hT := transportedBad_le_paid p S hS hchi hlarge
    have hcoeff :
        2 * quadraticWindowGlobalConstant eta +
            (20 / transportGap r chi ^ 2) * C * D⁻¹ ^ 2 ≤
          pullbackShellConstant p chi Dc * (C + 1) * D⁻¹ ^ 2 := by
      have hWconst := (extendedWindow_powerDense p).C_pos.le
      have hgap : 0 ≤ 20 / transportGap r chi ^ 2 := by positivity
      have hstart : 0 ≤ Real.exp (chi * Dc * Real.log 2 * p.M0) := by
        positivity
      have hB : 0 ≤ 2 * quadraticWindowGlobalConstant eta := by positivity
      have hE : 0 ≤ D⁻¹ ^ 2 := sq_nonneg _
      have hCplus : 0 ≤ C + 1 := (by linarith : 0 ≤ C + 1)
      have hF : 1 ≤ (C + 1) * D⁻¹ ^ 2 := by
        simpa only [one_mul] using
          mul_le_mul hC1 hDinv (by norm_num : (0 : ℝ) ≤ 1) hCplus
      have hBpay :
          2 * quadraticWindowGlobalConstant eta ≤
            (2 * quadraticWindowGlobalConstant eta) * ((C + 1) * D⁻¹ ^ 2) := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hF hB
      have hGpay :
          (20 / transportGap r chi ^ 2) * C * D⁻¹ ^ 2 ≤
            (20 / transportGap r chi ^ 2) * (C + 1) * D⁻¹ ^ 2 := by
        have hCle : C ≤ C + 1 := by linarith
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hCle hgap) hE
      calc
        2 * quadraticWindowGlobalConstant eta +
              (20 / transportGap r chi ^ 2) * C * D⁻¹ ^ 2 ≤
            (2 * quadraticWindowGlobalConstant eta) * ((C + 1) * D⁻¹ ^ 2) +
              (20 / transportGap r chi ^ 2) * (C + 1) * D⁻¹ ^ 2 :=
          add_le_add hBpay hGpay
        _ = (2 * quadraticWindowGlobalConstant eta +
              20 / transportGap r chi ^ 2) * ((C + 1) * D⁻¹ ^ 2) := by ring
        _ ≤ (Real.exp (chi * Dc * Real.log 2 * p.M0) +
              2 * quadraticWindowGlobalConstant eta +
              20 / transportGap r chi ^ 2) * ((C + 1) * D⁻¹ ^ 2) := by
          exact mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hCplus hE)
        _ = pullbackShellConstant p chi Dc * (C + 1) * D⁻¹ ^ 2 := by
          unfold pullbackShellConstant
          ring
    have hnonneg :
        0 ≤ Real.exp (-(chi * D * Real.log 2 * M)) * (2 : ℝ) ^ M := by
      positivity
    calc
      _ ≤ ((shellBad (extendedWindow p) M).card : ℝ) +
          ((transportedSources M (targetScale r M) M
            (badTarget S (targetScale r M))).card : ℝ) := hcard
      _ ≤ (2 * quadraticWindowGlobalConstant eta +
            (20 / transportGap r chi ^ 2) * C * D⁻¹ ^ 2) *
          Real.exp (-(chi * D * Real.log 2 * M)) * (2 : ℝ) ^ M := by
        nlinarith [hW, hT]
      _ ≤ pullbackShellConstant p chi Dc * (C + 1) * D⁻¹ ^ 2 *
          Real.exp (-(chi * D * Real.log 2 * M)) * (2 : ℝ) ^ M := by
        calc
          _ = (2 * quadraticWindowGlobalConstant eta +
                (20 / transportGap r chi ^ 2) * C * D⁻¹ ^ 2) *
              (Real.exp (-(chi * D * Real.log 2 * M)) * (2 : ℝ) ^ M) := by
            ring
          _ ≤ (pullbackShellConstant p chi Dc * (C + 1) * D⁻¹ ^ 2) *
              (Real.exp (-(chi * D * Real.log 2 * M)) * (2 : ℝ) ^ M) :=
            mul_le_mul_of_nonneg_right hcoeff hnonneg
          _ = _ := by ring
  · have hMlt : M < p.M0 := by omega
    have hcardNat :
        (shellBad (firstPassagePullback p S) M).card ≤ (dyadicShell M).card := by
      apply Finset.card_le_card
      intro n hn
      exact (Finset.mem_filter.mp hn).1
    have hcard :
        ((shellBad (firstPassagePullback p S) M).card : ℝ) ≤
          (2 : ℝ) ^ M := by
      rw [card_dyadicShell] at hcardNat
      exact_mod_cast hcardNat
    have hrate :
        chi * D * (M : ℝ) ≤ chi * Dc * p.M0 := by
      have hMle : (M : ℝ) ≤ p.M0 := by exact_mod_cast hMlt.le
      calc
        chi * D * (M : ℝ) ≤ chi * Dc * (M : ℝ) := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hDDc hchi0.le) (Nat.cast_nonneg M)
        _ ≤ chi * Dc * (p.M0 : ℝ) := by
          exact mul_le_mul_of_nonneg_left hMle
            (mul_nonneg hchi0.le hDc0.le)
    have hfactor :
        1 ≤ Real.exp (chi * Dc * Real.log 2 * p.M0) *
          Real.exp (-(chi * D * Real.log 2 * M)) := by
      rw [← Real.exp_add]
      apply Real.one_le_exp
      have hlog2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
      nlinarith
    have hK :
        Real.exp (chi * Dc * Real.log 2 * p.M0) ≤
          pullbackShellConstant p chi Dc := by
      unfold pullbackShellConstant
      have hWconst := (extendedWindow_powerDense p).C_pos.le
      have hgap : 0 ≤ 20 / transportGap r chi ^ 2 := by positivity
      nlinarith
    have hbig :
        1 ≤ pullbackShellConstant p chi Dc * (C + 1) * D⁻¹ ^ 2 *
          Real.exp (-(chi * D * Real.log 2 * M)) := by
      have hKC :
          Real.exp (chi * Dc * Real.log 2 * p.M0) ≤
            pullbackShellConstant p chi Dc * (C + 1) * D⁻¹ ^ 2 := by
        calc
          _ ≤ pullbackShellConstant p chi Dc := hK
          _ ≤ pullbackShellConstant p chi Dc * (C + 1) * D⁻¹ ^ 2 := by
            have hpK := (pullbackShellConstant_pos (Dc := Dc) p hchi).le
            have hCplus : 0 ≤ C + 1 := by linarith
            have hF : 1 ≤ (C + 1) * D⁻¹ ^ 2 := by
              simpa only [one_mul] using
                mul_le_mul hC1 hDinv (by norm_num : (0 : ℝ) ≤ 1) hCplus
            calc
              pullbackShellConstant p chi Dc =
                  pullbackShellConstant p chi Dc * 1 := by ring
              _ ≤ pullbackShellConstant p chi Dc * ((C + 1) * D⁻¹ ^ 2) :=
                mul_le_mul_of_nonneg_left hF hpK
              _ = pullbackShellConstant p chi Dc * (C + 1) * D⁻¹ ^ 2 := by
                ring
      have hexp0 : 0 ≤ Real.exp (-(chi * D * Real.log 2 * M)) := by
        positivity
      exact hfactor.trans
        (mul_le_mul_of_nonneg_right hKC hexp0)
    calc
      _ ≤ (2 : ℝ) ^ M := hcard
      _ = 1 * (2 : ℝ) ^ M := by ring
      _ ≤ (pullbackShellConstant p chi Dc * (C + 1) * D⁻¹ ^ 2 *
          Real.exp (-(chi * D * Real.log 2 * M))) * (2 : ℝ) ^ M :=
        mul_le_mul_of_nonneg_right hbig (by positivity)
      _ = _ := by ring

/-- First-passage pullback preserves quantitative density with
linear exponent transport `D ↦ chi D`. -/
theorem firstPassagePullback_powerDense
    {r eta C D chi Dc : ℝ} (p : StageSetup r eta)
    (S : Set ℕ) (hS : PowerDense S C D)
    (hchi0 : 0 < chi) (hchi : chi < r)
    (hDc0 : 0 < Dc)
    (hDDc : D ≤ Dc)
    (hDcRate : chi * Dc ≤ quadraticWindowDensityRate eta)
    (hchiDc : chi * Dc < 1) :
    PowerDense (firstPassagePullback p S)
      (pullbackGlobalConstant p chi Dc * (C + 1) * D⁻¹ ^ 2)
      (chi * D) := by
  have hD0 := hS.D_pos
  have hD1 := hS.D_le_one
  have hc0 : 0 < chi * D * Real.log 2 := by positivity
  have hcLt : chi * D * Real.log 2 < Real.log 2 := by
    have : chi * D < 1 :=
      (mul_le_mul_of_nonneg_left hDDc hchi0.le).trans_lt hchiDc
    nlinarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
  have hK0 :
      0 < pullbackShellConstant p chi Dc * (C + 1) * D⁻¹ ^ 2 := by
    exact mul_pos
      (mul_pos (pullbackShellConstant_pos p hchi) (by linarith [hS.C_pos]))
      (sq_pos_of_pos (inv_pos.mpr hD0))
  have hshell : ∀ M : ℕ,
      ((shellBad (firstPassagePullback p S) M).card : ℝ) ≤
        (pullbackShellConstant p chi Dc * (C + 1) * D⁻¹ ^ 2) *
          Real.exp (-(chi * D * Real.log 2) * M) * (2 : ℝ) ^ M := by
    intro M
    convert firstPassagePullback_shell_bound p S hS hchi0 hchi hDc0
      hDDc hDcRate M using 1
    all_goals ring
  have hraw := powerDense_of_shell_bound hK0 hc0 hcLt hshell
  have hlog2ne : Real.log 2 ≠ 0 :=
    ne_of_gt (Real.log_pos (by norm_num))
  have hrateEq : chi * D * Real.log 2 / Real.log 2 = chi * D := by
    field_simp [hlog2ne]
  rw [hrateEq] at hraw
  have hdenDc : 0 < 2 * Real.exp (-(chi * Dc * Real.log 2)) - 1 := by
    have hExpLog : Real.exp (-Real.log 2) = (1 : ℝ) / 2 := by
      rw [Real.exp_neg, Real.exp_log (by norm_num)]
      norm_num
    have hlt : -Real.log 2 < -(chi * Dc * Real.log 2) := by
      have hlog2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
      nlinarith
    have hexp := Real.exp_lt_exp.2 hlt
    rw [hExpLog] at hexp
    linarith
  have hden :
      2 * Real.exp (-(chi * Dc * Real.log 2)) - 1 ≤
        2 * Real.exp (-(chi * D * Real.log 2)) - 1 := by
    have hrate := mul_le_mul_of_nonneg_left hDDc hchi0.le
    have hexp :
        Real.exp (-(chi * Dc * Real.log 2)) ≤
          Real.exp (-(chi * D * Real.log 2)) := by
      apply Real.exp_le_exp.2
      have hlog2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
      nlinarith
    nlinarith
  apply hraw.mono_constant
  unfold pullbackGlobalConstant
  have hnum :
      0 ≤ 2 * pullbackShellConstant p chi Dc * (C + 1) * D⁻¹ ^ 2 := by
    exact (mul_pos
      (mul_pos (mul_pos (by norm_num) (pullbackShellConstant_pos p hchi))
        (by linarith [hS.C_pos]))
      (sq_pos_of_pos (inv_pos.mpr hD0))).le
  have hdiv := div_le_div_of_nonneg_left hnum hdenDc hden
  simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hdiv

end

end FirstPassageLinearTransport

end

/- From FirstPassageLinearTransport.Parameters.lean. -/
section

/-
Copyright (c) 2026 Idris Ali Shaik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Idris Ali Shaik
-/



/-!
# Stage parameter construction

The strict paper parameters `a₀ < r < 1` and `0 < eta < r-a₀`
eventually satisfy every scalar hypothesis recorded by `StageSetup`.
-/

namespace FirstPassageLinearTransport

open scoped Real Topology

noncomputable section

theorem central_terminal_identity (eta : ℝ) (M : ℕ) :
    centralOrbitScale M * ((2 : ℝ) ^ (M + 1)) ^ (1 + eta) =
      (2 : ℝ) ^ ((a0 + eta) * M + 1 + eta) := by
  rw [centralOrbitScale_eq_two_rpow_neg_gap,
    ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
    ← Real.rpow_add (by norm_num)]
  congr 1
  unfold driftGap
  push_cast
  ring

theorem eventually_horizon_small {r : ℝ} (hr : 0 < r) :
    ∀ᶠ M : ℕ in Filter.atTop,
      (M : ℝ) / (2 * (targetScale r M : ℝ)) ≤ 1 / 3 := by
  let b := r * Real.log 2
  have hb : 0 < b := mul_pos hr (Real.log_pos (by norm_num))
  have htReal :
      Filter.Tendsto
        (fun x : ℝ => x ^ (1 : ℝ) * Real.exp (-b * x))
        Filter.atTop (nhds 0) :=
    tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 b hb
  have htNat :
      Filter.Tendsto
        (fun M : ℕ => (M : ℝ) * Real.exp (-b * M))
        Filter.atTop (nhds 0) := by
    simpa [Real.rpow_one, Function.comp_def] using
      htReal.comp tendsto_natCast_atTop_atTop
  have hevent : ∀ᶠ M : ℕ in Filter.atTop,
      (M : ℝ) * Real.exp (-b * M) < 1 / 3 :=
    htNat.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 3))
  filter_upwards [hevent] with M hM
  have hfloor := targetScale_rpow_neg_le hr.le
    (show (0 : ℝ) ≤ 1 by norm_num) (show (1 : ℝ) ≤ 1 by norm_num)
    (M := M)
  have hY : (0 : ℝ) < targetScale r M := by
    exact_mod_cast targetScale_pos r M
  have hrewrite :
      (targetScale r M : ℝ) ^ (-(1 : ℝ)) =
        1 / (targetScale r M : ℝ) := by
    rw [Real.rpow_neg_one]
    simp [one_div]
  rw [hrewrite] at hfloor
  have hcalc :
      (M : ℝ) / (2 * (targetScale r M : ℝ)) ≤
        (M : ℝ) * Real.exp (-(b * M)) := by
    calc
      (M : ℝ) / (2 * (targetScale r M : ℝ)) =
          (M : ℝ) / 2 * (1 / (targetScale r M : ℝ)) := by ring
      _ ≤ (M : ℝ) / 2 *
          (2 * Real.exp (-(r * 1 * M * Real.log 2))) :=
        mul_le_mul_of_nonneg_left hfloor (by positivity)
      _ = (M : ℝ) * Real.exp (-(b * M)) := by
        dsimp [b]
        have hexp :
            -(r * 1 * (M : ℝ) * Real.log 2) =
              -(r * Real.log 2 * (M : ℝ)) := by
          ring
        rw [hexp]
        ring
  have hM' : (M : ℝ) * Real.exp (-(b * M)) ≤ 1 / 3 := by
    simpa only [neg_mul] using hM.le
  exact hcalc.trans hM'

/-- Existence of the exact one-stage parameter package used by the pullback
and bootstrap. -/
theorem exists_stageSetup {r eta : ℝ}
    (ha0r : a0 < r) (hr1 : r < 1)
    (heta0 : 0 < eta) (hetaGap : eta < r - a0) :
    Nonempty (StageSetup r eta) := by
  have hr0 : 0 < r := a0_pos.trans ha0r
  have heta1 : eta ≤ 1 := by linarith [a0_pos]
  let g := r - a0 - eta
  have hg : 0 < g := by dsimp [g]; linarith
  obtain ⟨Mlin : ℕ, hMlin⟩ := exists_nat_gt ((2 + eta) / g)
  obtain ⟨Mone : ℕ, hMone⟩ := exists_nat_gt (2 / r)
  obtain ⟨Mhor : ℕ, hMhor⟩ :=
    (Filter.eventually_atTop.1 (eventually_horizon_small hr0))
  let M0 := max 1 (max Mlin (max Mone Mhor))
  have hM0one : 1 ≤ M0 := le_max_left _ _
  have hM0lin : Mlin ≤ M0 :=
    (le_max_left Mlin (max Mone Mhor)).trans (le_max_right 1 _)
  have hM0oneScale : Mone ≤ M0 :=
    (le_max_left Mone Mhor).trans
      ((le_max_right Mlin _).trans (le_max_right 1 _))
  have hM0hor : Mhor ≤ M0 :=
    (le_max_right Mone Mhor).trans
      ((le_max_right Mlin _).trans (le_max_right 1 _))
  refine ⟨{
    M0 := M0
    r_pos := hr0
    r_lt_one := hr1
    eta_pos := heta0
    eta_le_one := heta1
    target_one_lt := ?_
    target_lt_shell := ?_
    horizon_small := ?_
    terminal_budget := ?_ }⟩
  · intro M hM
    have hMoneLe : Mone ≤ M := hM0oneScale.trans hM
    have hMR : (Mone : ℝ) ≤ M := by exact_mod_cast hMoneLe
    have hlarge : 2 < r * (M : ℝ) := by
      have hbase : 2 / r < Mone := hMone
      have := hbase.trans_le hMR
      rw [div_lt_iff₀ hr0] at hbase
      nlinarith
    have hfloor : r * (M : ℝ) - 1 < (⌊r * (M : ℝ)⌋₊ : ℝ) :=
      Nat.sub_one_lt_floor _
    have hfloorR : (1 : ℝ) < (⌊r * (M : ℝ)⌋₊ : ℝ) := by
      linarith
    have hfloorNat : 1 < ⌊r * (M : ℝ)⌋₊ := by exact_mod_cast hfloorR
    unfold targetScale
    exact Nat.one_lt_pow (by omega) (by omega)
  · intro M hM
    have hMpos : 0 < M := lt_of_lt_of_le (by omega) (hM0one.trans hM)
    have hx0 : 0 ≤ r * (M : ℝ) := by positivity
    have hfloorLe : (⌊r * (M : ℝ)⌋₊ : ℝ) ≤ r * M := Nat.floor_le hx0
    have hlt : (⌊r * (M : ℝ)⌋₊ : ℝ) < M := by
      have hMR : (0 : ℝ) < M := by exact_mod_cast hMpos
      nlinarith
    have hfloorNat : ⌊r * (M : ℝ)⌋₊ < M := by exact_mod_cast hlt
    unfold targetScale
    exact Nat.pow_lt_pow_right (by norm_num) hfloorNat
  · intro M hM
    have hreal := hMhor M (hM0hor.trans hM)
    have hcast :
        (((M : ℚ) / (2 * (targetScale r M : ℚ)) : ℚ) : ℝ) ≤
          (((1 / 3 : ℚ) : ℚ) : ℝ) := by
      norm_num
      exact hreal
    exact Rat.cast_le.1 hcast
  · intro M hM
    have hMlinLe : Mlin ≤ M := hM0lin.trans hM
    have hMR : (Mlin : ℝ) ≤ M := by exact_mod_cast hMlinLe
    have hbase : (2 + eta) / g < Mlin := hMlin
    have hgapM : 2 + eta < g * (M : ℝ) := by
      have h := hbase.trans_le hMR
      rw [div_lt_iff₀ hg] at hbase
      nlinarith
    have hfloor : r * (M : ℝ) - 1 < (⌊r * (M : ℝ)⌋₊ : ℝ) :=
      Nat.sub_one_lt_floor _
    have hExp :
        (a0 + eta) * M + 1 + eta ≤ (⌊r * (M : ℝ)⌋₊ : ℝ) := by
      dsimp [g] at hgapM
      linarith
    rw [central_terminal_identity eta M]
    unfold targetScale
    rw [Nat.cast_pow, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hExp

end

end FirstPassageLinearTransport

end

/- From FirstPassageLinearTransport.VaryingDensity.lean. -/
section

/-
Copyright (c) 2026 Idris Ali Shaik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Idris Ali Shaik
-/


/-!
# Varying dyadic-shell density

This module is a source adaptation of the generic dyadic assembly argument
from the frozen V1 repository.  It imports no V1/CEP module.  Its sole input
is convergence of the exceptional proportion on the `M`-th shell.
-/

namespace FirstPassageLinearTransport

open scoped Real Topology BigOperators

noncomputable section

/-- Assemble one set per dyadic shell. -/
def assembleDyadic (S : ℕ → Set ℕ) : Set ℕ :=
  {n | n ∈ S (Nat.log 2 n)}

theorem shellBad_assembleDyadic (S : ℕ → Set ℕ) (M : ℕ) :
    shellBad (assembleDyadic S) M = shellBad (S M) M := by
  classical
  ext n
  simp only [shellBad, Finset.mem_filter, assembleDyadic, Set.mem_setOf_eq]
  by_cases hn : n ∈ dyadicShell M
  · have hlog : Nat.log 2 n = M := by
      rw [mem_dyadicShell] at hn
      exact Nat.log_eq_of_pow_le_of_lt_pow hn.1 hn.2
    rw [hlog]
  · simp [hn]

/-- Exceptional proportion on one complete dyadic shell. -/
def shellExceptionalRatio (S : Set ℕ) (M : ℕ) : ℝ :=
  ((shellBad S M).card : ℝ) / (2 : ℝ) ^ M

theorem shellExceptionalRatio_nonneg (S : Set ℕ) (M : ℕ) :
    0 ≤ shellExceptionalRatio S M := by
  unfold shellExceptionalRatio
  positivity

theorem shellBad_card_eq_ratio_mul (S : Set ℕ) (M : ℕ) :
    ((shellBad S M).card : ℝ) =
      shellExceptionalRatio S M * (2 : ℝ) ^ M := by
  unfold shellExceptionalRatio
  field_simp

/-- A prefix power-density certificate controls its shell exceptional ratio. -/
theorem shellExceptionalRatio_le_of_powerDense
    {S : Set ℕ} {C D : ℝ} (hS : PowerDense S C D) (M : ℕ) :
    shellExceptionalRatio S M ≤
      2 * C * Real.exp (-(Real.log 2 * D * M)) := by
  have hcardNat := shellBad_card_le_badCount S M
  have hcard :
      ((shellBad S M).card : ℝ) ≤
        (badCount S (2 ^ (M + 1)) : ℝ) := by
    exact_mod_cast hcardNat
  have hbad := hS.bad_bound (2 ^ (M + 1))
    (Nat.one_le_pow (M + 1) 2 (by omega))
  have hraw :
      shellExceptionalRatio S M ≤
        C * ((2 : ℝ) ^ (M + 1)) ^ (1 - D) / (2 : ℝ) ^ M := by
    unfold shellExceptionalRatio
    apply (div_le_div_iff_of_pos_right (by positivity)).2
    exact hcard.trans (by simpa using hbad)
  calc
    shellExceptionalRatio S M
        ≤ C * ((2 : ℝ) ^ (M + 1)) ^ (1 - D) /
            (2 : ℝ) ^ M := hraw
    _ = C * (2 : ℝ) ^ (((M : ℝ) + 1) * (1 - D) - M) := by
      rw [← Real.rpow_natCast, ← Real.rpow_natCast]
      have hmul :
          ((2 : ℝ) ^ ((M + 1 : ℕ) : ℝ)) ^ (1 - D) =
            (2 : ℝ) ^ (((M + 1 : ℕ) : ℝ) * (1 - D)) :=
        (Real.rpow_mul (by norm_num) _ _).symm
      rw [hmul]
      calc
        C * (2 : ℝ) ^ (((M + 1 : ℕ) : ℝ) * (1 - D)) /
              (2 : ℝ) ^ (M : ℝ)
            = C * ((2 : ℝ) ^ (((M + 1 : ℕ) : ℝ) * (1 - D)) /
              (2 : ℝ) ^ (M : ℝ)) := by ring
        _ = C * (2 : ℝ) ^
              ((((M + 1 : ℕ) : ℝ) * (1 - D)) - (M : ℝ)) := by
              rw [Real.rpow_sub (by norm_num)]
        _ = C * (2 : ℝ) ^ (((M : ℝ) + 1) * (1 - D) - M) := by
              push_cast
              rfl
    _ ≤ C * (2 : ℝ) ^ (1 - D * M) := by
      apply mul_le_mul_of_nonneg_left _ hS.C_pos.le
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      nlinarith [hS.D_pos]
    _ = 2 * C * Real.exp (-(Real.log 2 * D * M)) := by
      rw [show (1 : ℝ) - D * M = 1 + -(D * M) by ring,
        Real.rpow_add (by norm_num), Real.rpow_one,
        Real.rpow_def_of_pos (by norm_num)]
      ring_nf

theorem sum_two_pow_range (L : ℕ) :
    ∑ j ∈ Finset.range L, (2 : ℝ) ^ j = (2 : ℝ) ^ L - 1 := by
  rw [geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1)]
  norm_num

/-- Varying-rate dyadic-shell lemma: shellwise exceptional ratios tending
to zero assemble to a natural-density-one set. -/
theorem naturalDensityOne_assembleDyadic
    (S : ℕ → Set ℕ)
    (hvanish :
      Filter.Tendsto
        (fun M => shellExceptionalRatio (S M) M)
        Filter.atTop (nhds 0)) :
    NaturalDensityOne (assembleDyadic S) := by
  classical
  rw [NaturalDensityOne, Metric.tendsto_atTop]
  intro eps heps
  obtain ⟨M₀, hM₀⟩ :=
    (Metric.tendsto_atTop.1 hvanish) (eps / 8) (by linarith)
  let threshold : ℝ :=
    max ((2 : ℝ) ^ M₀) (8 * (2 : ℝ) ^ M₀ / eps)
  obtain ⟨N₀ : ℕ, hN₀⟩ := exists_nat_gt threshold
  refine ⟨N₀, ?_⟩
  intro N hN
  have hNpos : 0 < N := by
    have hthreshold0 : 0 ≤ threshold := by
      dsimp [threshold]
      positivity
    have hN₀pos : 0 < N₀ := by
      exact_mod_cast lt_of_le_of_lt hthreshold0 hN₀
    omega
  have hNR : threshold < (N : ℝ) := by
    have hN₀R : (N₀ : ℝ) ≤ N := by exact_mod_cast hN
    exact hN₀.trans_le hN₀R
  have hNlarge : (2 : ℝ) ^ M₀ < N := by
    change max ((2 : ℝ) ^ M₀) (8 * (2 : ℝ) ^ M₀ / eps) < N at hNR
    exact (le_max_left _ _).trans_lt hNR
  have hNerror : 8 * (2 : ℝ) ^ M₀ / eps < N := by
    change max ((2 : ℝ) ^ M₀) (8 * (2 : ℝ) ^ M₀ / eps) < N at hNR
    exact (le_max_right _ _).trans_lt hNR
  let L := Nat.log 2 N
  have hM₀L : M₀ ≤ L + 1 := by
    by_contra h
    have hLM : L + 1 ≤ M₀ := by omega
    have hpowLe : (2 : ℕ) ^ (L + 1) ≤ 2 ^ M₀ :=
      Nat.pow_le_pow_right (by norm_num) hLM
    have hNlt : N < 2 ^ (L + 1) :=
      Nat.lt_pow_succ_log_self (by norm_num) N
    have hNRle : (N : ℝ) < (2 : ℝ) ^ M₀ := by
      exact_mod_cast hNlt.trans_le hpowLe
    linarith
  have hprefix := badCount_le_shell_sum (assembleDyadic S) N
  have hprefixR :
      (badCount (assembleDyadic S) N : ℝ) ≤
        ∑ M ∈ Finset.range (L + 1),
          ((shellBad (assembleDyadic S) M).card : ℝ) := by
    dsimp [L]
    exact_mod_cast hprefix
  rw [← Finset.sum_range_add_sum_Ico
    (fun M => ((shellBad (assembleDyadic S) M).card : ℝ)) hM₀L] at hprefixR
  have hearly :
      ∑ M ∈ Finset.range M₀,
          ((shellBad (assembleDyadic S) M).card : ℝ) ≤
        (2 : ℝ) ^ M₀ := by
    calc
      ∑ M ∈ Finset.range M₀,
          ((shellBad (assembleDyadic S) M).card : ℝ)
          ≤ ∑ M ∈ Finset.range M₀, (2 : ℝ) ^ M := by
            apply Finset.sum_le_sum
            intro M hMr
            have hcard :
                (shellBad (assembleDyadic S) M).card ≤ 2 ^ M := by
              calc
                (shellBad (assembleDyadic S) M).card
                    ≤ (dyadicShell M).card := by
                      apply Finset.card_le_card
                      intro x hx
                      exact (Finset.mem_filter.mp hx).1
                _ = 2 ^ M := card_dyadicShell M
            exact_mod_cast hcard
      _ = (2 : ℝ) ^ M₀ - 1 := sum_two_pow_range M₀
      _ ≤ (2 : ℝ) ^ M₀ := by linarith
  have hlate :
      ∑ M ∈ Finset.Ico M₀ (L + 1),
          ((shellBad (assembleDyadic S) M).card : ℝ) ≤
        (eps / 8) * ((2 : ℝ) ^ (L + 1)) := by
    calc
      ∑ M ∈ Finset.Ico M₀ (L + 1),
          ((shellBad (assembleDyadic S) M).card : ℝ)
          ≤ ∑ M ∈ Finset.Ico M₀ (L + 1),
              (eps / 8) * (2 : ℝ) ^ M := by
            apply Finset.sum_le_sum
            intro M hM
            rw [shellBad_assembleDyadic, shellBad_card_eq_ratio_mul]
            have hratioAbs := hM₀ M (Finset.mem_Ico.mp hM).1
            rw [Real.dist_eq] at hratioAbs
            have hratio :
                shellExceptionalRatio (S M) M < eps / 8 := by
              have hnonneg := shellExceptionalRatio_nonneg (S M) M
              simpa [abs_of_nonneg hnonneg] using hratioAbs
            exact mul_le_mul_of_nonneg_right hratio.le (by positivity)
      _ ≤ (eps / 8) *
          (∑ M ∈ Finset.range (L + 1), (2 : ℝ) ^ M) := by
            rw [Finset.mul_sum]
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro x hx
              exact Finset.mem_range.2 (Finset.mem_Ico.mp hx).2
            · intro i _ _
              positivity
      _ = (eps / 8) * ((2 : ℝ) ^ (L + 1) - 1) := by
            rw [sum_two_pow_range]
      _ ≤ (eps / 8) * ((2 : ℝ) ^ (L + 1)) := by
            have hpow0 : 0 ≤ (2 : ℝ) ^ (L + 1) := by positivity
            nlinarith
  have hpowN : (2 : ℝ) ^ (L + 1) ≤ 2 * N := by
    have hpowL : (2 : ℕ) ^ L ≤ N :=
      Nat.pow_log_le_self 2 hNpos.ne'
    rw [pow_succ]
    have hcast : (2 : ℝ) * (2 : ℝ) ^ L ≤ 2 * N := by
      exact_mod_cast Nat.mul_le_mul_left 2 hpowL
    nlinarith
  have hbad :
      (badCount (assembleDyadic S) N : ℝ) ≤
        (2 : ℝ) ^ M₀ + eps * N / 4 := by
    calc
      (badCount (assembleDyadic S) N : ℝ)
          ≤ (∑ M ∈ Finset.range M₀,
              ((shellBad (assembleDyadic S) M).card : ℝ)) +
            ∑ M ∈ Finset.Ico M₀ (L + 1),
              ((shellBad (assembleDyadic S) M).card : ℝ) := hprefixR
      _ ≤ (2 : ℝ) ^ M₀ + (eps / 8) * (2 : ℝ) ^ (L + 1) :=
        add_le_add hearly hlate
      _ ≤ (2 : ℝ) ^ M₀ + eps * N / 4 := by
        nlinarith
  have hearlySmall : (2 : ℝ) ^ M₀ < eps * N / 8 := by
    have heps0 : 0 < eps := heps
    rw [div_lt_iff₀ heps0] at hNerror
    nlinarith
  have hratio :
      (badCount (assembleDyadic S) N : ℝ) / N < eps := by
    have hNR0 : (0 : ℝ) < N := by exact_mod_cast hNpos
    rw [div_lt_iff₀ hNR0]
    nlinarith
  have hratio0 :
      0 ≤ (badCount (assembleDyadic S) N : ℝ) / N := by
    positivity
  simpa [Real.dist_eq, abs_of_nonneg hratio0] using hratio

end

end FirstPassageLinearTransport

end

/- From FirstPassageLinearTransport.Bootstrap.lean. -/
section

/-
Copyright (c) 2026 Idris Ali Shaik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Idris Ali Shaik
-/




/-!
# Varying-scale first-passage bootstrap

The set recurrence in this module is the literal repeated stopped-map
pullback.  Its density exponent is exactly `Dc * chi^R`; no independence or
fresh-randomness premise is introduced between stages.
-/

namespace FirstPassageLinearTransport

open scoped Real Topology BigOperators

noncomputable section

/-- Repeated stopped-map pullback, starting from the extended barrier set. -/
def bootstrapSet {r eta : ℝ} (p : StageSetup r eta) : ℕ → Set ℕ
  | 0 => extendedWindow p
  | R + 1 => firstPassagePullback p (bootstrapSet p R)

@[simp] theorem bootstrapSet_zero {r eta : ℝ} (p : StageSetup r eta) :
    bootstrapSet p 0 = extendedWindow p := rfl

theorem bootstrapSet_succ {r eta : ℝ} (p : StageSetup r eta) (R : ℕ) :
    bootstrapSet p (R + 1) = firstPassagePullback p (bootstrapSet p R) := rfl

/-- Exact density exponent after `R` linear-transport stages. -/
def bootstrapD (chi Dc : ℝ) (R : ℕ) : ℝ := Dc * chi ^ R

@[simp] theorem bootstrapD_zero (chi Dc : ℝ) :
    bootstrapD chi Dc 0 = Dc := by simp [bootstrapD]

theorem bootstrapD_succ (chi Dc : ℝ) (R : ℕ) :
    bootstrapD chi Dc (R + 1) = chi * bootstrapD chi Dc R := by
  simp [bootstrapD, pow_succ]
  ring

/-- Exact prefactor generated by repeated use of the pullback theorem. -/
def bootstrapC {r eta : ℝ} (p : StageSetup r eta)
    (chi Dc : ℝ) : ℕ → ℝ
  | 0 => quadraticWindowGlobalConstant eta
  | R + 1 =>
      pullbackGlobalConstant p chi Dc * (bootstrapC p chi Dc R + 1) *
        (bootstrapD chi Dc R)⁻¹ ^ 2

@[simp] theorem bootstrapC_zero {r eta : ℝ} (p : StageSetup r eta)
    (chi Dc : ℝ) :
    bootstrapC p chi Dc 0 = quadraticWindowGlobalConstant eta := rfl

theorem bootstrapC_succ {r eta : ℝ} (p : StageSetup r eta)
    (chi Dc : ℝ) (R : ℕ) :
    bootstrapC p chi Dc (R + 1) =
      pullbackGlobalConstant p chi Dc * (bootstrapC p chi Dc R + 1) *
        (bootstrapD chi Dc R)⁻¹ ^ 2 := rfl

theorem bootstrapD_pos {chi Dc : ℝ}
    (hchi : 0 < chi) (hDc : 0 < Dc) (R : ℕ) :
    0 < bootstrapD chi Dc R := by
  unfold bootstrapD
  positivity

theorem bootstrapD_le_Dc {chi Dc : ℝ}
    (hchi0 : 0 ≤ chi) (hchi1 : chi ≤ 1) (hDc0 : 0 ≤ Dc) (R : ℕ) :
    bootstrapD chi Dc R ≤ Dc := by
  unfold bootstrapD
  have hp : chi ^ R ≤ 1 := pow_le_one₀ hchi0 hchi1
  nlinarith [mul_le_mul_of_nonneg_left hp hDc0]

theorem bootstrapC_pos {r eta chi Dc : ℝ} (p : StageSetup r eta)
    (hchi0 : 0 < chi) (hchir : chi < r)
    (hDc0 : 0 < Dc) (hchiDc : chi * Dc < 1) :
    ∀ R, 0 < bootstrapC p chi Dc R := by
  intro R
  induction R with
  | zero =>
      simpa using (extendedWindow_powerDense p).C_pos
  | succ R ih =>
      rw [bootstrapC_succ]
      have hK : 0 < pullbackGlobalConstant p chi Dc := by
        have hnum : 0 < 2 * pullbackShellConstant p chi Dc := by
          exact mul_pos (by norm_num) (pullbackShellConstant_pos p hchir)
        have hden : 0 < 2 * Real.exp (-(chi * Dc * Real.log 2)) - 1 := by
          have hlog2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
          have hlt : -Real.log 2 < -(chi * Dc * Real.log 2) := by
            nlinarith
          have hexp := Real.exp_lt_exp.2 hlt
          rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)] at hexp
          nlinarith
        simpa [pullbackGlobalConstant] using div_pos hnum hden
      have hD := bootstrapD_pos hchi0 hDc0 R
      positivity

/-- Iterated density theorem.  The only analytic input is the already
compiled one-stage first-passage pullback theorem. -/
theorem bootstrapSet_powerDense
    {r eta chi Dc : ℝ} (p : StageSetup r eta)
    (hchi0 : 0 < chi) (hchir : chi < r) (hchi1 : chi ≤ 1)
    (hDc0 : 0 < Dc)
    (hDcRate : Dc ≤ quadraticWindowDensityRate eta)
    (hchiDc : chi * Dc < 1) :
    ∀ R, PowerDense (bootstrapSet p R)
      (bootstrapC p chi Dc R) (bootstrapD chi Dc R) := by
  intro R
  induction R with
  | zero =>
      simpa using (extendedWindow_powerDense p).degrade_exponent hDc0 hDcRate
  | succ R ih =>
      rw [bootstrapSet_succ, bootstrapC_succ, bootstrapD_succ]
      apply firstPassagePullback_powerDense p (bootstrapSet p R) ih
        hchi0 hchir hDc0
      · exact bootstrapD_le_Dc hchi0.le hchi1 hDc0.le R
      · have hmul : chi * Dc ≤ 1 * Dc :=
          mul_le_mul_of_nonneg_right hchi1 hDc0.le
        have hmul' : chi * Dc ≤ Dc := by simpa only [one_mul] using hmul
        exact hmul'.trans hDcRate
      · exact hchiDc

/-- Every positive integer lies in the shell indexed by its binary log. -/
theorem mem_dyadicShell_log {n : ℕ} (hn : 0 < n) :
    n ∈ dyadicShell (Nat.log 2 n) := by
  rw [mem_dyadicShell]
  exact ⟨Nat.pow_log_le_self 2 hn.ne',
    Nat.lt_pow_succ_log_self (by norm_num) n⟩

/-- The stopped block length never exceeds the current binary shell index. -/
theorem stageLength_le_log {r eta : ℝ} (p : StageSetup r eta)
    {n : ℕ} (hn : 0 < n) (hnW : n ∈ extendedWindow p) :
    stageLength p n ≤ Nat.log 2 n := by
  by_cases hlarge : p.M0 ≤ Nat.log 2 n
  · have hshell := mem_dyadicShell_log hn
    have hgood := mem_initialWindowGood_of_mem_extended_of_large p hnW hlarge
    exact stageLength_le_shell p hlarge hshell hgood
  · simp [stageLength, hlarge]

/-- A fixed startup constant for the totalized stopped map. -/
def stageK {r eta : ℝ} (p : StageSetup r eta) : ℝ :=
  (2 : ℝ) ^ p.M0

theorem stageK_pos {r eta : ℝ} (p : StageSetup r eta) :
    0 < stageK p := by unfold stageK; positivity

theorem stageK_one_le {r eta : ℝ} (p : StageSetup r eta) :
    1 ≤ stageK p := by
  unfold stageK
  exact one_le_pow₀ (by norm_num)

/-- One stopped stage satisfies the deterministic power contraction, with
the fixed constant only paying for the finite startup branch. -/
theorem stageMap_le_power {r eta : ℝ} (p : StageSetup r eta)
    {n : ℕ} (hn : 0 < n) (hnW : n ∈ extendedWindow p) :
    (stageMap p n : ℝ) ≤ stageK p * (n : ℝ) ^ r := by
  let M := Nat.log 2 n
  have hshell : n ∈ dyadicShell M := mem_dyadicShell_log hn
  by_cases hlarge : p.M0 ≤ M
  · have hgood := mem_initialWindowGood_of_mem_extended_of_large p hnW hlarge
    have hfp := stageLength_isFirstPassage p hlarge hshell hgood
    have hstage : (stageMap p n : ℝ) ≤ targetScale r M := by
      exact_mod_cast hfp.1
    have hrM0 : 0 ≤ r * (M : ℝ) :=
      mul_nonneg p.r_pos.le (Nat.cast_nonneg M)
    have hfloor : (⌊r * (M : ℝ)⌋₊ : ℝ) ≤ r * M :=
      Nat.floor_le hrM0
    have htarget : (targetScale r M : ℝ) ≤ (2 : ℝ) ^ (r * M) := by
      unfold targetScale
      rw [Nat.cast_pow, ← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hfloor
    have hbase : (2 : ℝ) ^ M ≤ n := by
      exact_mod_cast (mem_dyadicShell.mp hshell).1
    have hpow : (2 : ℝ) ^ (r * M) ≤ (n : ℝ) ^ r := by
      calc
        (2 : ℝ) ^ (r * M) = (2 : ℝ) ^ ((M : ℝ) * r) := by ring_nf
        _ = ((2 : ℝ) ^ M) ^ r := by
          rw [Real.rpow_mul (by norm_num), Real.rpow_natCast]
        _ ≤ (n : ℝ) ^ r :=
          Real.rpow_le_rpow (by positivity) hbase p.r_pos.le
    have hKmul : (n : ℝ) ^ r ≤ stageK p * (n : ℝ) ^ r := by
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right (stageK_one_le p)
          (Real.rpow_nonneg (by positivity) r)
    exact hstage.trans (htarget.trans (hpow.trans hKmul))
  · have hstage : stageMap p n = n := by
      simp [stageMap, stageLength, M, hlarge]
    have hnK : (n : ℝ) ≤ stageK p := by
      have hnlt : n < 2 ^ p.M0 := by
        have hnlog : Nat.log 2 n < p.M0 := by omega
        exact (mem_dyadicShell.mp hshell).2.trans_le
          (Nat.pow_le_pow_right (by norm_num) (by omega))
      unfold stageK
      exact_mod_cast hnlt.le
    have hpow1 : 1 ≤ (n : ℝ) ^ r := by
      exact Real.one_le_rpow (by exact_mod_cast hn) p.r_pos.le
    rw [hstage]
    calc
      (n : ℝ) ≤ stageK p := hnK
      _ = stageK p * 1 := by ring
      _ ≤ stageK p * (n : ℝ) ^ r :=
        mul_le_mul_of_nonneg_left hpow1 (stageK_pos p).le

/-- Iteration of the total stopped map. -/
def stageOrbit {r eta : ℝ} (p : StageSetup r eta) : ℕ → ℕ → ℕ
  | 0, n => n
  | R + 1, n => stageOrbit p R (stageMap p n)

/-- Total shortcut time accumulated by `stageOrbit`. -/
def stageClock {r eta : ℝ} (p : StageSetup r eta) : ℕ → ℕ → ℕ
  | 0, _n => 0
  | R + 1, n => stageLength p n + stageClock p R (stageMap p n)

@[simp] theorem stageOrbit_zero {r eta : ℝ} (p : StageSetup r eta) (n : ℕ) :
    stageOrbit p 0 n = n := rfl

theorem stageOrbit_succ {r eta : ℝ} (p : StageSetup r eta) (R n : ℕ) :
    stageOrbit p (R + 1) n = stageOrbit p R (stageMap p n) := rfl

@[simp] theorem stageClock_zero {r eta : ℝ} (p : StageSetup r eta) (n : ℕ) :
    stageClock p 0 n = 0 := rfl

theorem stageClock_succ {r eta : ℝ} (p : StageSetup r eta) (R n : ℕ) :
    stageClock p (R + 1) n =
      stageLength p n + stageClock p R (stageMap p n) := rfl

/-- Concatenating stopped blocks is an exact shortcut iterate. -/
theorem stageOrbit_eq_orbit_stageClock {r eta : ℝ}
    (p : StageSetup r eta) (R n : ℕ) :
    stageOrbit p R n = orbit (stageClock p R n) n := by
  induction R generalizing n with
  | zero => simp
  | succ R ih =>
      rw [stageOrbit_succ, ih, stageClock_succ, add_comm,
        orbit_add, ← stageMap_is_actual]



/-- Earlier density exponents dominate the terminal exponent. -/
theorem bootstrapD_terminal_le {chi Dc : ℝ} {j R : ℕ}
    (hchi0 : 0 ≤ chi) (hchi1 : chi ≤ 1) (hDc0 : 0 ≤ Dc)
    (hjR : j ≤ R) :
    bootstrapD chi Dc R ≤ bootstrapD chi Dc j := by
  unfold bootstrapD
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one hchi0 hchi1 hjR) hDc0

/-- Coarse fixed majorant for one prefactor stage. -/
def bootstrapStageK {r eta : ℝ} (p : StageSetup r eta)
    (chi Dc : ℝ) : ℝ :=
  pullbackGlobalConstant p chi Dc + 2

/-- The exact prefactor recurrence has at most quadratic logarithmic cost in
the number of stages.  This division-free statement is the form consumed by
the varying-shell proof. -/
theorem bootstrapC_terminal_bound
    {r eta chi Dc : ℝ} (p : StageSetup r eta)
    (hchi0 : 0 < chi) (hchir : chi < r) (hchi1 : chi ≤ 1)
    (hDc0 : 0 < Dc) (hDc1 : Dc ≤ 1) (hchiDc : chi * Dc < 1)
    (R : ℕ) :
    bootstrapC p chi Dc R + 2 ≤
      (quadraticWindowGlobalConstant eta + 2) *
        (bootstrapStageK p chi Dc *
          (bootstrapD chi Dc R)⁻¹ ^ 2) ^ R := by
  let F := bootstrapStageK p chi Dc * (bootstrapD chi Dc R)⁻¹ ^ 2
  have hK0 : 0 < pullbackGlobalConstant p chi Dc := by
    have hnum : 0 < 2 * pullbackShellConstant p chi Dc :=
      mul_pos (by norm_num) (pullbackShellConstant_pos p hchir)
    have hden : 0 < 2 * Real.exp (-(chi * Dc * Real.log 2)) - 1 := by
      have hlog2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
      have hlt : -Real.log 2 < -(chi * Dc * Real.log 2) := by
        nlinarith
      have hexp := Real.exp_lt_exp.2 hlt
      rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)] at hexp
      nlinarith
    simpa [pullbackGlobalConstant] using div_pos hnum hden
  have hstage1 : 1 ≤ bootstrapStageK p chi Dc := by
    unfold bootstrapStageK
    linarith
  have hDR0 := bootstrapD_pos hchi0 hDc0 R
  have hDR1 : bootstrapD chi Dc R ≤ 1 :=
    (bootstrapD_le_Dc hchi0.le hchi1 hDc0.le R).trans hDc1
  have hinv1 : 1 ≤ (bootstrapD chi Dc R)⁻¹ :=
    (one_le_inv₀ hDR0).2 hDR1
  have hinvSq : 1 ≤ (bootstrapD chi Dc R)⁻¹ ^ 2 :=
    one_le_pow₀ hinv1
  have hF1 : 1 ≤ F := by
    dsimp [F]
    exact one_le_mul_of_one_le_of_one_le hstage1 hinvSq
  have hF0 : 0 ≤ F := zero_le_one.trans hF1
  have hbaseC : 0 < quadraticWindowGlobalConstant eta :=
    (extendedWindow_powerDense p).C_pos
  have hind : ∀ j : ℕ, j ≤ R →
      bootstrapC p chi Dc j + 2 ≤
        (quadraticWindowGlobalConstant eta + 2) * F ^ j := by
    intro j hj
    induction j with
    | zero => simp
    | succ j ih =>
        have hjR : j ≤ R := by omega
        have hprev := ih hjR
        have hDj0 := bootstrapD_pos hchi0 hDc0 j
        have hterm := bootstrapD_terminal_le hchi0.le hchi1 hDc0.le hjR
        have hinv :
            (bootstrapD chi Dc j)⁻¹ ≤ (bootstrapD chi Dc R)⁻¹ :=
          (inv_le_inv₀ hDj0 hDR0).2 hterm
        have hinvSq' :
            (bootstrapD chi Dc j)⁻¹ ^ 2 ≤
              (bootstrapD chi Dc R)⁻¹ ^ 2 :=
          pow_le_pow_left₀ (inv_nonneg.mpr hDj0.le) hinv 2
        have hCj := bootstrapC_pos p hchi0 hchir hDc0 hchiDc j
        have hrec :
            bootstrapC p chi Dc (j + 1) + 2 ≤
              F * (bootstrapC p chi Dc j + 2) := by
          rw [bootstrapC_succ]
          have hC12 : bootstrapC p chi Dc j + 1 ≤
              bootstrapC p chi Dc j + 2 := by linarith
          have hprod :
              (bootstrapC p chi Dc j + 1) *
                    (bootstrapD chi Dc j)⁻¹ ^ 2 ≤
                (bootstrapC p chi Dc j + 2) *
                    (bootstrapD chi Dc R)⁻¹ ^ 2 :=
            mul_le_mul hC12 hinvSq' (by positivity) (by linarith)
          have htail :
              2 ≤ 2 * ((bootstrapD chi Dc R)⁻¹ ^ 2 *
                (bootstrapC p chi Dc j + 2)) := by
            have hcommon : 1 ≤ (bootstrapD chi Dc R)⁻¹ ^ 2 *
                (bootstrapC p chi Dc j + 2) :=
              one_le_mul_of_one_le_of_one_le hinvSq (by linarith)
            nlinarith
          dsimp [F]
          unfold bootstrapStageK
          have hfirst := mul_le_mul_of_nonneg_left hprod hK0.le
          nlinarith
        calc
          bootstrapC p chi Dc (j + 1) + 2 ≤
              F * (bootstrapC p chi Dc j + 2) := hrec
          _ ≤ F * ((quadraticWindowGlobalConstant eta + 2) * F ^ j) :=
            mul_le_mul_of_nonneg_left hprev hF0
          _ = (quadraticWindowGlobalConstant eta + 2) * F ^ (j + 1) := by
            rw [pow_succ]
            ring
  simpa [F] using hind R le_rfl

/-- Logarithmic form of the terminal prefactor bound. -/
theorem bootstrapC_exp_bound
    {r eta chi Dc : ℝ} (p : StageSetup r eta)
    (hchi0 : 0 < chi) (hchir : chi < r) (hchi1 : chi ≤ 1)
    (hDc0 : 0 < Dc) (hDc1 : Dc ≤ 1) (hchiDc : chi * Dc < 1)
    (R : ℕ) :
    bootstrapC p chi Dc R + 2 ≤ Real.exp
      (Real.log (quadraticWindowGlobalConstant eta + 2) +
        (R : ℝ) * Real.log (bootstrapStageK p chi Dc) +
        2 * (R : ℝ) * Real.log Dc⁻¹ +
        2 * (R : ℝ) ^ 2 * Real.log chi⁻¹) := by
  have hterm := bootstrapC_terminal_bound p hchi0 hchir hchi1
    hDc0 hDc1 hchiDc R
  let B := quadraticWindowGlobalConstant eta + 2
  let S := bootstrapStageK p chi Dc
  let D := bootstrapD chi Dc R
  have hB : 0 < B := by dsimp [B]; linarith [(extendedWindow_powerDense p).C_pos]
  have hS : 0 < S := by
    dsimp [S, bootstrapStageK]
    have hnum : 0 < 2 * pullbackShellConstant p chi Dc :=
      mul_pos (by norm_num) (pullbackShellConstant_pos p hchir)
    have hden : 0 < 2 * Real.exp (-(chi * Dc * Real.log 2)) - 1 := by
      have hlog2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
      have hlt : -Real.log 2 < -(chi * Dc * Real.log 2) := by nlinarith
      have hexp := Real.exp_lt_exp.2 hlt
      rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)] at hexp
      nlinarith
    have hK : 0 < pullbackGlobalConstant p chi Dc := by
      simpa [pullbackGlobalConstant] using div_pos hnum hden
    linarith
  have hD : 0 < D := by dsimp [D]; exact bootstrapD_pos hchi0 hDc0 R
  have hRHS : 0 < B * (S * D⁻¹ ^ 2) ^ R := by positivity
  have hlog : Real.log (B * (S * D⁻¹ ^ 2) ^ R) =
      Real.log B + (R : ℝ) * Real.log S +
        2 * (R : ℝ) * Real.log Dc⁻¹ +
        2 * (R : ℝ) ^ 2 * Real.log chi⁻¹ := by
    have hDcne := hDc0.ne'
    have hchine := hchi0.ne'
    have hDform : D⁻¹ = Dc⁻¹ * (chi⁻¹) ^ R := by
      dsimp [D, bootstrapD]
      rw [mul_inv, inv_pow]
    rw [Real.log_mul hB.ne' (pow_ne_zero R (mul_ne_zero hS.ne'
        (pow_ne_zero 2 (inv_ne_zero hD.ne')))),
      Real.log_pow, Real.log_mul hS.ne' (pow_ne_zero 2 (inv_ne_zero hD.ne')),
      Real.log_pow, hDform,
      Real.log_mul (inv_ne_zero hDcne) (pow_ne_zero R (inv_ne_zero hchine)),
      Real.log_pow]
    push_cast
    ring
  apply hterm.trans
  apply (Real.log_le_iff_le_exp hRHS).1
  rw [hlog]


/-- Coarse all-stage contraction.  The factor `stageK^R` is deliberately
weaker than the paper's bounded geometric factor, but remains only
polynomial on the logarithmic stage schedule and is easier to audit. -/
theorem stageOrbit_le_power
    {r eta : ℝ} (p : StageSetup r eta) {R n : ℕ}
    (hn : 0 < n) (hnSet : n ∈ bootstrapSet p R) :
    (stageOrbit p R n : ℝ) ≤
      stageK p ^ R * (n : ℝ) ^ (r ^ R) := by
  induction R generalizing n with
  | zero => simp
  | succ R ih =>
      rw [bootstrapSet_succ] at hnSet
      have hnW : n ∈ extendedWindow p := hnSet.1
      have hmapSet : stageMap p n ∈ bootstrapSet p R := hnSet.2
      have hmapPos : 0 < stageMap p n := by
        rw [stageMap_is_actual]
        exact orbit_pos hn _
      have hIH := ih hmapPos hmapSet
      have hstage := stageMap_le_power p hn hnW
      have hr0 : 0 ≤ r := p.r_pos.le
      have hr1 : r ≤ 1 := p.r_lt_one.le
      have hrPow0 : 0 ≤ r ^ R := pow_nonneg hr0 _
      have hrPow1 : r ^ R ≤ 1 := pow_le_one₀ hr0 hr1
      have hraise :
          (stageMap p n : ℝ) ^ (r ^ R) ≤
            (stageK p * (n : ℝ) ^ r) ^ (r ^ R) :=
        Real.rpow_le_rpow (by positivity) hstage hrPow0
      have hKpow : stageK p ^ (r ^ R) ≤ stageK p := by
        have hlog := Real.rpow_le_rpow_of_exponent_le
          (stageK_one_le p) hrPow1
        simpa [Real.rpow_one] using hlog
      rw [stageOrbit_succ]
      calc
        (stageOrbit p R (stageMap p n) : ℝ) ≤
            stageK p ^ R * (stageMap p n : ℝ) ^ (r ^ R) := hIH
        _ ≤ stageK p ^ R *
            (stageK p * (n : ℝ) ^ r) ^ (r ^ R) :=
          mul_le_mul_of_nonneg_left hraise
            (pow_nonneg (stageK_pos p).le R)
        _ = stageK p ^ R *
            (stageK p ^ (r ^ R) *
              ((n : ℝ) ^ r) ^ (r ^ R)) := by
          rw [Real.mul_rpow (stageK_pos p).le (by positivity)]
        _ ≤ stageK p ^ R *
            (stageK p * ((n : ℝ) ^ r) ^ (r ^ R)) := by
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hKpow (by positivity))
            (pow_nonneg (stageK_pos p).le R)
        _ = stageK p ^ (R + 1) * (n : ℝ) ^ (r ^ (R + 1)) := by
          rw [pow_succ, pow_succ, ← Real.rpow_mul (by positivity)]
          ring

/-- Geometric clock coefficient in the recursive orientation of
`stageOrbit`. -/
def clockGeom (r : ℝ) : ℕ → ℝ
  | 0 => 0
  | R + 1 => 1 + r * clockGeom r R

theorem clockGeom_nonneg {r : ℝ} (hr : 0 ≤ r) :
    ∀ R, 0 ≤ clockGeom r R := by
  intro R
  induction R with
  | zero => simp [clockGeom]
  | succ R ih => simp only [clockGeom]; positivity

theorem clockGeom_le_nat {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    ∀ R, clockGeom r R ≤ R := by
  intro R
  induction R with
  | zero => simp [clockGeom]
  | succ R ih =>
      rw [clockGeom]
      have hnonneg := clockGeom_nonneg hr0 R
      have hmul : r * clockGeom r R ≤ clockGeom r R :=
        mul_le_of_le_one_left hnonneg hr1
      push_cast
      linarith

/-- The accumulated shortcut clock has the expected geometric leading term;
the deliberately coarse startup error is only quadratic in the stage count. -/
theorem stageClock_le_logb
    {r eta : ℝ} (p : StageSetup r eta) {R n : ℕ}
    (hn : 0 < n) (hnSet : n ∈ bootstrapSet p R) :
    (stageClock p R n : ℝ) ≤
      clockGeom r R * Real.logb 2 n +
        (R : ℝ) ^ 2 * Real.logb 2 (stageK p) := by
  induction R generalizing n with
  | zero => simp [clockGeom]
  | succ R ih =>
      rw [bootstrapSet_succ] at hnSet
      have hnW := hnSet.1
      have hmapSet := hnSet.2
      have hmapPos : 0 < stageMap p n := by
        rw [stageMap_is_actual]
        exact orbit_pos hn _
      have hlenNat := stageLength_le_log p hn hnW
      have hlenCast : (stageLength p n : ℝ) ≤ (Nat.log 2 n : ℝ) := by
        exact_mod_cast hlenNat
      have hlen : (stageLength p n : ℝ) ≤ Real.logb 2 n :=
        hlenCast.trans (Real.natLog_le_logb n 2)
      have hIH := ih hmapPos hmapSet
      have hstage := stageMap_le_power p hn hnW
      have hlogMap : Real.logb 2 (stageMap p n) ≤
          Real.logb 2 (stageK p) + r * Real.logb 2 n := by
        have hmono := (Real.logb_le_logb (b := (2 : ℝ)) (by norm_num)
          (by exact_mod_cast hmapPos) (mul_pos (stageK_pos p)
            (Real.rpow_pos_of_pos (by exact_mod_cast hn) r))).2 hstage
        calc
          Real.logb 2 (stageMap p n) ≤
              Real.logb 2 (stageK p * (n : ℝ) ^ r) := hmono
          _ = Real.logb 2 (stageK p) + Real.logb 2 ((n : ℝ) ^ r) := by
            rw [Real.logb_mul (stageK_pos p).ne'
              (Real.rpow_pos_of_pos (by exact_mod_cast hn) r).ne']
          _ = Real.logb 2 (stageK p) + r * Real.logb 2 n := by
            rw [Real.logb_rpow_eq_mul_logb_of_pos (by exact_mod_cast hn)]
      have hgeom0 := clockGeom_nonneg p.r_pos.le R
      have hlogK0 : 0 ≤ Real.logb 2 (stageK p) :=
        Real.logb_nonneg (by norm_num) (stageK_one_le p)
      have hmain :
          (stageLength p n : ℝ) + (stageClock p R (stageMap p n) : ℝ) ≤
            clockGeom r (R + 1) * Real.logb 2 n +
              ((R : ℝ) + 1) ^ 2 * Real.logb 2 (stageK p) := by
        calc
        (stageLength p n : ℝ) + (stageClock p R (stageMap p n) : ℝ)
            ≤ Real.logb 2 n +
              (clockGeom r R * Real.logb 2 (stageMap p n) +
                (R : ℝ) ^ 2 * Real.logb 2 (stageK p)) :=
          add_le_add hlen hIH
        _ ≤ Real.logb 2 n +
              (clockGeom r R *
                  (Real.logb 2 (stageK p) + r * Real.logb 2 n) +
                (R : ℝ) ^ 2 * Real.logb 2 (stageK p)) := by
          gcongr
        _ ≤ clockGeom r (R + 1) * Real.logb 2 n +
              ((R : ℝ) + 1) ^ 2 * Real.logb 2 (stageK p) := by
          rw [clockGeom]
          have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
          have hpay : clockGeom r R ≤ 2 * R + 1 :=
            (clockGeom_le_nat p.r_pos.le p.r_lt_one.le R).trans (by linarith)
          nlinarith
      rw [stageClock_succ]
      push_cast
      simpa only [Nat.cast_add, Nat.cast_one] using hmain

end

end FirstPassageLinearTransport

end

/- From FirstPassageLinearTransport.Scalar.lean. -/
section

/-
Copyright (c) 2026 Idris Ali Shaik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Idris Ali Shaik
-/


/-!
# Scalar asymptotics for the logarithmic stage schedule
-/

namespace FirstPassageLinearTransport

open scoped Real Topology BigOperators
open Filter Asymptotics

noncomputable section

/-- A quadratic logarithmic prefactor is swallowed by every positive power
in a negative exponential. -/
theorem tendsto_exp_log_sq_sub_rpow
    {A c s : ℝ} (hc : 0 < c) (hs : 0 < s) :
    Tendsto (fun x : ℝ =>
      Real.exp (A * (Real.log x) ^ 2 - c * x ^ s))
      atTop (nhds 0) := by
  let q := c / (2 * (|A| + 1))
  have hq : 0 < q := by
    dsimp [q]
    positivity
  have hlo := (isLittleO_log_rpow_rpow_atTop 2 hs).bound hq
  have hupper : ∀ᶠ x : ℝ in atTop,
      Real.exp (A * (Real.log x) ^ 2 - c * x ^ s) ≤
        Real.exp (-(c / 2 * x ^ s)) := by
    filter_upwards [hlo, eventually_ge_atTop (1 : ℝ)] with x hx hx1
    have hlog0 : 0 ≤ Real.log x := Real.log_nonneg hx1
    have hxs0 : 0 ≤ x ^ s := Real.rpow_nonneg (zero_le_one.trans hx1) s
    rw [Real.rpow_two] at hx
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (Real.log x)),
      Real.norm_eq_abs, abs_of_nonneg hxs0] at hx
    have hA : A ≤ |A| + 1 := by linarith [le_abs_self A]
    have hlogSq : 0 ≤ Real.log x ^ (2 : ℕ) := sq_nonneg _
    have hmain : A * Real.log x ^ (2 : ℕ) ≤ c / 2 * x ^ s := by
      have h1 := mul_le_mul_of_nonneg_right hA hlogSq
      have h2 : (|A| + 1) * (q * x ^ s) = c / 2 * x ^ s := by
        dsimp [q]
        field_simp
      calc
        A * Real.log x ^ (2 : ℕ) ≤
            (|A| + 1) * Real.log x ^ (2 : ℕ) := h1
        _ ≤ (|A| + 1) * (q * x ^ s) :=
          mul_le_mul_of_nonneg_left hx (by positivity)
        _ = c / 2 * x ^ s := h2
    apply Real.exp_le_exp.2
    norm_num at hmain ⊢
    linarith
  have htPower : Tendsto (fun x : ℝ => c / 2 * x ^ s) atTop atTop :=
    (tendsto_rpow_atTop hs).const_mul_atTop (by positivity)
  have htUpper : Tendsto (fun x : ℝ =>
      Real.exp (-(c / 2 * x ^ s))) atTop (nhds 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp htPower
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds htUpper
  · filter_upwards with x
    exact Real.exp_pos _ |>.le
  · exact hupper

/-- Number of stopped stages used on shell `M`. -/
def stageCount (omega : ℝ) (M : ℕ) : ℕ :=
  ⌊omega * Real.log (M + 4)⌋₊

theorem stageCount_le {omega : ℝ} (homega : 0 ≤ omega) (M : ℕ) :
    (stageCount omega M : ℝ) ≤ omega * Real.log (M + 4) := by
  unfold stageCount
  apply Nat.floor_le
  have hM4 : (1 : ℝ) ≤ (M : ℝ) + 4 := by
    have hM0 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
    linarith
  exact mul_nonneg homega (Real.log_nonneg hM4)

theorem stageCount_gt_sub_one {omega : ℝ} (M : ℕ) :
    omega * Real.log (M + 4) - 1 < stageCount omega M := by
  unfold stageCount
  exact Nat.sub_one_lt_floor _


end

end FirstPassageLinearTransport

end

/- From FirstPassageLinearTransport.Constants.lean. -/
section

/-
Copyright (c) 2026 Idris Ali Shaik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Idris Ali Shaik
-/




/-! # Exact clock constants -/

namespace FirstPassageLinearTransport

open scoped Real BigOperators

noncomputable section

/-- Explicit rational lower bound for `log (4/3)`. -/
theorem log_four_thirds_gt_296_div_1029 :
    (296 / 1029 : ℝ) < Real.log (4 / 3) := by
  let f : ℕ → ℝ := fun k =>
    2 * (1 / (2 * k + 1 : ℝ)) * (1 / 7 : ℝ) ^ (2 * k + 1)
  have hsum : HasSum f (Real.log (1 + (3 : ℝ)⁻¹)) := by
    simpa [f, show (2 * (3 : ℝ) + 1) = 7 by norm_num] using
      (Real.hasSum_log_one_add_inv (a := (3 : ℝ)) (by norm_num))
  have hnonneg : ∀ k, 0 ≤ f k := by
    intro k
    dsimp [f]
    positivity
  have hpartial : ∑ k ∈ Finset.range 3, f k ≤ ∑' k, f k :=
    hsum.summable.sum_le_tsum (Finset.range 3) (fun k _ => hnonneg k)
  rw [hsum.tsum_eq] at hpartial
  have hlog : Real.log (1 + (3 : ℝ)⁻¹) = Real.log (4 / 3) := by
    congr 1
    norm_num
  rw [hlog] at hpartial
  norm_num [f] at hpartial ⊢
  exact lt_of_lt_of_le (by norm_num) hpartial

theorem inv_drift_clock_eq :
    1 / ((1 - a0) * Real.log 2) = 2 / Real.log (4 / 3) := by
  have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  have hlog3 : Real.log 3 = logTwoThree * Real.log 2 := by
    unfold logTwoThree
    field_simp
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    ring
  have h43 : Real.log (4 / 3) = 2 * ((1 - a0) * Real.log 2) := by
    rw [Real.log_div (by norm_num) (by norm_num), hlog4, hlog3]
    unfold a0
    ring
  rw [h43]
  have hA : (1 - a0) * Real.log 2 ≠ 0 :=
    ne_of_gt (mul_pos (sub_pos.mpr a0_lt_one) (Real.log_pos (by norm_num)))
  field_simp [hA]

theorem inv_drift_clock_lt_6953 :
    1 / ((1 - a0) * Real.log 2) < (6953 / 1000 : ℝ) := by
  rw [inv_drift_clock_eq]
  have hlog := log_four_thirds_gt_296_div_1029
  have hlogPos : 0 < Real.log (4 / 3) := Real.log_pos (by norm_num)
  apply (div_lt_iff₀ hlogPos).2
  have hrat : (2 : ℝ) < (6953 / 1000 : ℝ) * (296 / 1029) := by
    norm_num
  exact hrat.trans (mul_lt_mul_of_pos_left hlog (by norm_num))

/-- The clock-compatible interval for the contraction parameter is nonempty. -/
theorem a0_lt_clockThreshold :
    a0 < 1 - 1 / ((6953 / 1000 : ℝ) * Real.log 2) := by
  have hden : 0 < (6953 / 1000 : ℝ) * Real.log 2 := by positivity
  have hdrift : 0 < (1 - a0) * Real.log 2 := by
    exact mul_pos (sub_pos.mpr a0_lt_one) (Real.log_pos (by norm_num))
  have h := inv_drift_clock_lt_6953
  rw [div_lt_iff₀ hdrift] at h
  have hinv : 1 / ((6953 / 1000 : ℝ) * Real.log 2) < 1 - a0 := by
    apply (div_lt_iff₀ hden).2
    convert h using 1
    all_goals ring
  linarith

end

end FirstPassageLinearTransport

end

/- From FirstPassageLinearTransport.HeadlineParameters.lean. -/
section

/-
Copyright (c) 2026 Idris Ali Shaik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Idris Ali Shaik
-/


/-! # Strict headline parameter selection -/

namespace FirstPassageLinearTransport

open scoped Real

noncomputable section

/-- Largest stage contraction compatible with the explicit `6.953` clock. -/
def clockThreshold : ℝ :=
  1 - 1 / ((6953 / 1000 : ℝ) * Real.log 2)

/-- Strict scalar parameters simultaneously satisfying density, descent, and
clock compatibility for a fixed stretched-log exponent. -/
structure HeadlineScalars (delta : ℝ) where
  r : ℝ
  chi : ℝ
  omega : ℝ
  eta : ℝ
  a0_lt_r : a0 < r
  r_lt_clock : r < clockThreshold
  r_lt_one : r < 1
  chi_pos : 0 < chi
  chi_lt_r : chi < r
  chi_le_one : chi ≤ 1
  omega_pos : 0 < omega
  density_compat : omega * Real.log (1 / chi) < 1
  descent_compat : delta < omega * Real.log (1 / r)
  eta_pos : 0 < eta
  eta_gap : eta < r - a0

/-- Headline parameters carrying an explicit density margin.  The additional
field is exactly what is needed to retain a prescribed stretched-exponential
exceptional-count power `sigma`. -/
structure QuantitativeHeadlineScalars (delta sigma : ℝ)
    extends HeadlineScalars delta where
  density_margin :
    omega * Real.log (1 / chi) < 1 - sigma

theorem clockThreshold_lt_one : clockThreshold < 1 := by
  unfold clockThreshold
  have : 0 < 1 / ((6953 / 1000 : ℝ) * Real.log 2) := by positivity
  linarith

theorem clockThreshold_pos : 0 < clockThreshold :=
  a0_pos.trans a0_lt_clockThreshold

/-- Explicit strict parameter choice.  Taking `chi = r^(1/q)` makes the
compatibility ratio exactly `q`, avoiding a nonconstructive limit argument. -/
theorem exists_headlineScalars {delta : ℝ}
    (hdelta0 : 0 < delta) (hdelta1 : delta < 1) :
    Nonempty (HeadlineScalars delta) := by
  let r := (a0 + clockThreshold) / 2
  let q := (delta + 1) / 2
  let chi := r ^ (1 / q)
  let omega := (delta + q) / (2 * Real.log (1 / r))
  let eta := (r - a0) / 2
  have hr0 : 0 < r := by
    dsimp [r]
    linarith [a0_pos, clockThreshold_pos]
  have ha0r : a0 < r := by
    have hgap : a0 < clockThreshold := by
      simpa [clockThreshold] using a0_lt_clockThreshold
    dsimp [r]
    linarith
  have hrclock : r < clockThreshold := by
    have hgap : a0 < clockThreshold := by
      simpa [clockThreshold] using a0_lt_clockThreshold
    dsimp [r]
    linarith
  have hr1 : r < 1 := hrclock.trans clockThreshold_lt_one
  have hq0 : 0 < q := by dsimp [q]; linarith
  have hdq : delta < q := by dsimp [q]; linarith
  have hq1 : q < 1 := by dsimp [q]; linarith
  have honeq : 1 < 1 / q := by
    rw [one_lt_div hq0]
    exact hq1
  have hchi0 : 0 < chi := by
    dsimp [chi]
    exact Real.rpow_pos_of_pos hr0 _
  have hchir : chi < r := by
    dsimp [chi]
    have := Real.rpow_lt_rpow_of_exponent_gt hr0 hr1 honeq
    simpa [Real.rpow_one] using this
  have hchi1 : chi ≤ 1 := hchir.le.trans hr1.le
  have hlogr : 0 < Real.log (1 / r) := by
    exact Real.log_pos (by
      rw [one_div, one_lt_inv₀ hr0]
      exact hr1)
  have homega0 : 0 < omega := by
    dsimp [omega]
    positivity
  have hloginvr : Real.log (1 / r) = -Real.log r := by
    rw [one_div, Real.log_inv]
  have hlogchi : Real.log (1 / chi) = (1 / q) * Real.log (1 / r) := by
    dsimp [chi]
    rw [one_div, Real.log_inv, Real.log_rpow hr0, hloginvr]
    ring
  have hdescent : delta < omega * Real.log (1 / r) := by
    have heq : omega * Real.log (1 / r) = (delta + q) / 2 := by
      dsimp [omega]
      field_simp [hlogr.ne']
    rw [heq]
    linarith
  have hdensity : omega * Real.log (1 / chi) < 1 := by
    rw [hlogchi]
    have hqne : q ≠ 0 := hq0.ne'
    have hlogne : Real.log (1 / r) ≠ 0 := hlogr.ne'
    have heq : omega * ((1 / q) * Real.log (1 / r)) =
        (delta + q) / (2 * q) := by
      dsimp [omega]
      field_simp [hqne, hlogne]
    rw [heq]
    rw [div_lt_one (by positivity : (0 : ℝ) < 2 * q)]
    linarith
  have heta0 : 0 < eta := by dsimp [eta]; linarith
  have hetagap : eta < r - a0 := by dsimp [eta]; linarith
  exact ⟨{
    r := r
    chi := chi
    omega := omega
    eta := eta
    a0_lt_r := ha0r
    r_lt_clock := hrclock
    r_lt_one := hr1
    chi_pos := hchi0
    chi_lt_r := hchir
    chi_le_one := hchi1
    omega_pos := homega0
    density_compat := hdensity
    descent_compat := hdescent
    eta_pos := heta0
    eta_gap := hetagap }⟩

/-- Explicit parameter choice retaining every strict quantitative margin
`sigma < 1 - delta`. -/
theorem exists_quantitativeHeadlineScalars {delta sigma : ℝ}
    (hdelta0 : 0 < delta)
    (hsigma0 : 0 < sigma) (hsigma : sigma < 1 - delta) :
    Nonempty (QuantitativeHeadlineScalars delta sigma) := by
  let r := (a0 + clockThreshold) / 2
  let q := (delta / (1 - sigma) + 1) / 2
  let theta := (delta + q * (1 - sigma)) / 2
  let chi := r ^ (1 / q)
  let omega := theta / Real.log (1 / r)
  let eta := (r - a0) / 2
  have hsigma1 : sigma < 1 := by linarith
  have honeSigma : 0 < 1 - sigma := sub_pos.mpr hsigma1
  have hdeltaGap : delta < 1 - sigma := by linarith
  have hratio0 : 0 < delta / (1 - sigma) :=
    div_pos hdelta0 honeSigma
  have hratio1 : delta / (1 - sigma) < 1 := by
    rw [div_lt_one honeSigma]
    exact hdeltaGap
  have hq0 : 0 < q := by dsimp [q]; linarith
  have hq1 : q < 1 := by dsimp [q]; linarith
  have hratioq : delta / (1 - sigma) < q := by
    dsimp [q]
    linarith
  have hdeltaq : delta < q * (1 - sigma) := by
    have := mul_lt_mul_of_pos_right hratioq honeSigma
    field_simp [honeSigma.ne'] at this
    simpa [mul_comm] using this
  have htheta0 : 0 < theta := by dsimp [theta]; linarith
  have hdeltatheta : delta < theta := by dsimp [theta]; linarith
  have hthetaq : theta < q * (1 - sigma) := by
    dsimp [theta]
    linarith
  have hr0 : 0 < r := by
    dsimp [r]
    linarith [a0_pos, clockThreshold_pos]
  have ha0r : a0 < r := by
    have hgap : a0 < clockThreshold := by
      simpa [clockThreshold] using a0_lt_clockThreshold
    dsimp [r]
    linarith
  have hrclock : r < clockThreshold := by
    have hgap : a0 < clockThreshold := by
      simpa [clockThreshold] using a0_lt_clockThreshold
    dsimp [r]
    linarith
  have hr1 : r < 1 := hrclock.trans clockThreshold_lt_one
  have honeq : 1 < 1 / q := by
    rw [one_lt_div hq0]
    exact hq1
  have hchi0 : 0 < chi := by
    dsimp [chi]
    exact Real.rpow_pos_of_pos hr0 _
  have hchir : chi < r := by
    dsimp [chi]
    have := Real.rpow_lt_rpow_of_exponent_gt hr0 hr1 honeq
    simpa [Real.rpow_one] using this
  have hchi1 : chi ≤ 1 := hchir.le.trans hr1.le
  have hlogr : 0 < Real.log (1 / r) := by
    exact Real.log_pos (by
      rw [one_div, one_lt_inv₀ hr0]
      exact hr1)
  have homega0 : 0 < omega := by
    dsimp [omega]
    exact div_pos htheta0 hlogr
  have hloginvr : Real.log (1 / r) = -Real.log r := by
    rw [one_div, Real.log_inv]
  have hlogchi : Real.log (1 / chi) = (1 / q) * Real.log (1 / r) := by
    dsimp [chi]
    rw [one_div, Real.log_inv, Real.log_rpow hr0, hloginvr]
    ring
  have hdescent : delta < omega * Real.log (1 / r) := by
    have heq : omega * Real.log (1 / r) = theta := by
      dsimp [omega]
      field_simp [hlogr.ne']
    rw [heq]
    exact hdeltatheta
  have hdensityMargin : omega * Real.log (1 / chi) < 1 - sigma := by
    rw [hlogchi]
    have hqne : q ≠ 0 := hq0.ne'
    have hlogne : Real.log (1 / r) ≠ 0 := hlogr.ne'
    have heq : omega * ((1 / q) * Real.log (1 / r)) = theta / q := by
      dsimp [omega]
      field_simp [hqne, hlogne]
    rw [heq]
    rw [div_lt_iff₀ hq0]
    simpa [mul_comm] using hthetaq
  have hdensity : omega * Real.log (1 / chi) < 1 :=
    hdensityMargin.trans (by linarith)
  have heta0 : 0 < eta := by dsimp [eta]; linarith
  have hetagap : eta < r - a0 := by dsimp [eta]; linarith
  exact ⟨{
    r := r
    chi := chi
    omega := omega
    eta := eta
    a0_lt_r := ha0r
    r_lt_clock := hrclock
    r_lt_one := hr1
    chi_pos := hchi0
    chi_lt_r := hchir
    chi_le_one := hchi1
    omega_pos := homega0
    density_compat := hdensity
    descent_compat := hdescent
    eta_pos := heta0
    eta_gap := hetagap
    density_margin := hdensityMargin }⟩

end

end FirstPassageLinearTransport

end

/- From FirstPassageLinearTransport.GlobalAssembly.lean. -/
section

/-
Copyright (c) 2026 Idris Ali Shaik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Idris Ali Shaik
-/


/-! # Global varying-shell assembly -/

namespace FirstPassageLinearTransport

open scoped Real Topology

noncomputable section

/-- The bootstrap-good set selected at shell depth `M`. -/
def shellBootstrap {r eta : ℝ} (p : StageSetup r eta)
    (omega : ℝ) (M : ℕ) : Set ℕ :=
  bootstrapSet p (stageCount omega M)

/-- Global set obtained by assembling the shell-dependent bootstrap sets. -/
def assembledBootstrap {r eta : ℝ} (p : StageSetup r eta)
    (omega : ℝ) : Set ℕ :=
  assembleDyadic (shellBootstrap p omega)

theorem assembledBootstrap_naturalDensityOne_of_vanish
    {r eta : ℝ} (p : StageSetup r eta) (omega : ℝ)
    (hvanish : Filter.Tendsto
      (fun M => shellExceptionalRatio (shellBootstrap p omega M) M)
      Filter.atTop (nhds 0)) :
    NaturalDensityOne (assembledBootstrap p omega) := by
  exact naturalDensityOne_assembleDyadic (shellBootstrap p omega) hvanish

theorem mem_shellBootstrap_of_mem_assembled
    {r eta : ℝ} (p : StageSetup r eta) {omega : ℝ} {n : ℕ}
    (hn : n ∈ assembledBootstrap p omega) :
    n ∈ bootstrapSet p (stageCount omega (Nat.log 2 n)) := by
  exact hn

/-- The varying-shell endpoint is one literal shortcut iterate. -/
theorem assembledBootstrap_actual_endpoint
    {r eta : ℝ} (p : StageSetup r eta) {omega : ℝ} {n : ℕ}
    : stageOrbit p (stageCount omega (Nat.log 2 n)) n =
      orbit (stageClock p (stageCount omega (Nat.log 2 n)) n) n :=
  stageOrbit_eq_orbit_stageClock _ _ _

/-- Final logical assembly once the two scalar schedule inequalities have
been discharged.  No Collatz statement is hidden in these scalar premises. -/
theorem assembledBootstrap_timed_descent_of_scalar_bounds
    {r eta delta omega clock : ℝ} (p : StageSetup r eta) {n : ℕ}
    (hlanding :
      (stageOrbit p (stageCount omega (Nat.log 2 n)) n : ℝ) ≤
        Real.exp ((Real.log n) ^ (1 - delta)))
    (htime :
      (stageClock p (stageCount omega (Nat.log 2 n)) n : ℝ) <
        clock * Real.log n) :
    HasTimedStretchedLogDescent delta clock n := by
  refine ⟨stageClock p (stageCount omega (Nat.log 2 n)) n, htime, ?_⟩
  rw [← assembledBootstrap_actual_endpoint p]
  exact hlanding

end

end FirstPassageLinearTransport

end

/- From FirstPassageLinearTransport.BootstrapSchedule.lean. -/
section

/-
Copyright (c) 2026 Idris Ali Shaik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Idris Ali Shaik
-/


/-!
# Logarithmic bootstrap schedule

Scalar control of the recursively generated density prefactor and proof that
the logarithmic stopped-stage schedule has vanishing dyadic-shell exceptional
proportion.
-/

namespace FirstPassageLinearTransport

open scoped Real Topology BigOperators
open Filter

noncomputable section

/-- A finite geometric clock sum is bounded by its infinite-series value. -/
theorem clockGeomLeInvOneSub {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∀ R, clockGeom r R ≤ (1 - r)⁻¹ := by
  intro R
  induction R with
  | zero =>
      simpa [clockGeom] using hr1.le
  | succ R ih =>
      rw [clockGeom]
      have hden : 0 < 1 - r := sub_pos.mpr hr1
      have hmul : r * clockGeom r R ≤ r * (1 - r)⁻¹ :=
        mul_le_mul_of_nonneg_left ih hr0
      calc
        1 + r * clockGeom r R ≤ 1 + r * (1 - r)⁻¹ :=
          by simpa [add_comm] using add_le_add_left hmul 1
        _ = (1 - r)⁻¹ := by
          field_simp
          ring

/-- The logarithm of the explicit bootstrap-prefactor majorant. -/
def bootstrapLogBound {r eta : ℝ} (p : StageSetup r eta)
    (chi Dc : ℝ) (R : ℕ) : ℝ :=
  Real.log (quadraticWindowGlobalConstant eta + 2) +
    (R : ℝ) * Real.log (bootstrapStageK p chi Dc) +
    2 * (R : ℝ) * Real.log Dc⁻¹ +
    2 * (R : ℝ) ^ 2 * Real.log chi⁻¹

/-- Before taking the logarithmic stage schedule, the shell error has this
single exact exponential majorant. -/
theorem shellBootstrapRatioLeExp
    {r eta chi Dc : ℝ} (p : StageSetup r eta)
    (hchi0 : 0 < chi) (hchir : chi < r) (hchi1 : chi ≤ 1)
    (hDc0 : 0 < Dc) (hDc1 : Dc ≤ 1)
    (hDcRate : Dc ≤ quadraticWindowDensityRate eta)
    (hchiDc : chi * Dc < 1) (R M : ℕ) :
    shellExceptionalRatio (bootstrapSet p R) M ≤
      Real.exp (Real.log 2 + bootstrapLogBound p chi Dc R -
        Real.log 2 * bootstrapD chi Dc R * M) := by
  have hPD := bootstrapSet_powerDense p hchi0 hchir hchi1
    hDc0 hDcRate hchiDc R
  have hshell := shellExceptionalRatio_le_of_powerDense hPD M
  have hC := bootstrapC_exp_bound p hchi0 hchir hchi1
    hDc0 hDc1 hchiDc R
  have hCpos := (bootstrapC_pos p hchi0 hchir hDc0 hchiDc R).le
  have hlog2 : Real.exp (Real.log 2) = 2 :=
    Real.exp_log (by norm_num)
  calc
    shellExceptionalRatio (bootstrapSet p R) M
        ≤ 2 * bootstrapC p chi Dc R *
            Real.exp (-(Real.log 2 * bootstrapD chi Dc R * M)) := hshell
    _ ≤ 2 * (bootstrapC p chi Dc R + 2) *
            Real.exp (-(Real.log 2 * bootstrapD chi Dc R * M)) := by
          gcongr
          · linarith
    _ ≤ 2 * Real.exp (bootstrapLogBound p chi Dc R) *
            Real.exp (-(Real.log 2 * bootstrapD chi Dc R * M)) := by
          gcongr
          simpa [bootstrapLogBound] using hC
    _ = Real.exp (Real.log 2 + bootstrapLogBound p chi Dc R -
          Real.log 2 * bootstrapD chi Dc R * M) := by
          rw [show Real.log 2 + bootstrapLogBound p chi Dc R -
              Real.log 2 * bootstrapD chi Dc R * M =
            Real.log 2 + (bootstrapLogBound p chi Dc R -
              Real.log 2 * bootstrapD chi Dc R * M) by ring,
            Real.exp_add, hlog2]
          rw [mul_assoc, ← Real.exp_add]
          congr 1

/-- Density-loss exponent induced by a logarithmic stage schedule. -/
def densityGamma (omega chi : ℝ) : ℝ :=
  omega * Real.log (1 / chi)

/-- Exact conversion between scheduled density loss and a power of the shell
index. -/
theorem rpowLogScheduleIdentity
    {chi omega x : ℝ} (hchi : 0 < chi) (hx : 0 < x) :
    chi ^ (omega * Real.log x) =
      x ^ (-densityGamma omega chi) := by
  rw [Real.rpow_def_of_pos hchi, Real.rpow_def_of_pos hx]
  unfold densityGamma
  rw [one_div, Real.log_inv]
  congr 1
  ring

/-- Flooring the logarithmic stage count can only improve the terminal
density exponent, because `chi ≤ 1`. -/
theorem scheduleDensityLower
    {chi Dc omega : ℝ} (hchi0 : 0 < chi) (hchi1 : chi ≤ 1)
    (hDc0 : 0 ≤ Dc) (homega0 : 0 ≤ omega) (M : ℕ) :
    Dc * ((M : ℝ) + 4) ^ (-densityGamma omega chi) ≤
      bootstrapD chi Dc (stageCount omega M) := by
  have hM4 : (0 : ℝ) < (M : ℝ) + 4 := by positivity
  have hR := stageCount_le homega0 M
  have hp : chi ^ (omega * Real.log ((M : ℝ) + 4)) ≤
      chi ^ (stageCount omega M : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hchi0 hchi1 hR
  rw [rpowLogScheduleIdentity hchi0 hM4,
    Real.rpow_natCast] at hp
  simpa [bootstrapD] using mul_le_mul_of_nonneg_left hp hDc0

/-- Quadratic-log coefficient controlling the scheduled bootstrap prefactor. -/
def bootstrapScheduleA {r eta : ℝ} (p : StageSetup r eta)
    (chi Dc omega : ℝ) : ℝ :=
  Real.log (quadraticWindowGlobalConstant eta + 2) +
    omega * Real.log (bootstrapStageK p chi Dc) +
    2 * omega * Real.log Dc⁻¹ +
    2 * omega ^ 2 * Real.log chi⁻¹

/-- On a logarithmic schedule, the full recursively generated prefactor has
only quadratic-logarithmic cost. -/
theorem bootstrapLogBoundScheduleLe
    {r eta chi Dc omega : ℝ} (p : StageSetup r eta)
    (hchi0 : 0 < chi) (hchir : chi < r) (hchi1 : chi ≤ 1)
    (hDc0 : 0 < Dc) (hDc1 : Dc ≤ 1)
    (homega0 : 0 ≤ omega) (M : ℕ) :
    bootstrapLogBound p chi Dc (stageCount omega M) ≤
      bootstrapScheduleA p chi Dc omega *
        (Real.log ((M : ℝ) + 4) + 1) ^ 2 := by
  let x := Real.log ((M : ℝ) + 4)
  let R : ℝ := stageCount omega M
  let b0 := Real.log (quadraticWindowGlobalConstant eta + 2)
  let b1 := Real.log (bootstrapStageK p chi Dc)
  let b2 := Real.log Dc⁻¹
  let b3 := Real.log chi⁻¹
  have hx0 : 0 ≤ x := by
    dsimp [x]
    apply Real.log_nonneg
    have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
    linarith
  have hR0 : 0 ≤ R := by dsimp [R]; positivity
  have hR : R ≤ omega * x := by
    dsimp [R, x]
    exact stageCount_le homega0 M
  have hb0 : 0 ≤ b0 := by
    dsimp [b0]
    apply Real.log_nonneg
    linarith [(extendedWindow_powerDense p).C_pos]
  have hb1 : 0 ≤ b1 := by
    dsimp [b1]
    apply Real.log_nonneg
    unfold bootstrapStageK
    have hK : 0 < pullbackGlobalConstant p chi Dc := by
      have hnum : 0 < 2 * pullbackShellConstant p chi Dc :=
        mul_pos (by norm_num) (pullbackShellConstant_pos p hchir)
      have hden : 0 < 2 * Real.exp (-(chi * Dc * Real.log 2)) - 1 := by
        have hlog2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
        have hchiDc : chi * Dc < 1 := by
          have hprod : chi * Dc ≤ chi * 1 :=
            mul_le_mul_of_nonneg_left hDc1 hchi0.le
          nlinarith [hchir.trans p.r_lt_one]
        have harg : -Real.log 2 < -(chi * Dc * Real.log 2) := by
          nlinarith
        have hexp := Real.exp_lt_exp.2 harg
        rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)] at hexp
        nlinarith
      simpa [pullbackGlobalConstant] using div_pos hnum hden
    linarith
  have hb2 : 0 ≤ b2 := by
    dsimp [b2]
    exact Real.log_nonneg ((one_le_inv₀ hDc0).2 hDc1)
  have hb3 : 0 ≤ b3 := by
    dsimp [b3]
    exact Real.log_nonneg ((one_le_inv₀ hchi0).2 hchi1)
  have hR2 : R ^ 2 ≤ (omega * x) ^ 2 := by nlinarith
  have hraw : b0 + R * b1 + 2 * R * b2 + 2 * R ^ 2 * b3 ≤
      b0 + (omega * x) * b1 + 2 * (omega * x) * b2 +
        2 * (omega * x) ^ 2 * b3 := by
    gcongr
  have hx1 : 1 ≤ (x + 1) ^ 2 := by nlinarith
  have hxx : x ≤ (x + 1) ^ 2 := by nlinarith
  have hxx2 : x ^ 2 ≤ (x + 1) ^ 2 := by nlinarith
  dsimp [bootstrapLogBound, bootstrapScheduleA, x, R, b0, b1, b2, b3]
    at hraw ⊢
  calc
    _ ≤ Real.log (quadraticWindowGlobalConstant eta + 2) +
        (omega * Real.log ((M : ℝ) + 4)) *
          Real.log (bootstrapStageK p chi Dc) +
        2 * (omega * Real.log ((M : ℝ) + 4)) * Real.log Dc⁻¹ +
        2 * (omega * Real.log ((M : ℝ) + 4)) ^ 2 *
          Real.log chi⁻¹ := hraw
    _ ≤ _ := by
      nlinarith [mul_le_mul_of_nonneg_left hx1 hb0,
        mul_le_mul_of_nonneg_left hxx (mul_nonneg homega0 hb1),
        mul_le_mul_of_nonneg_left hxx (mul_nonneg homega0 hb2),
        mul_le_mul_of_nonneg_left hxx2
          (mul_nonneg (sq_nonneg omega) hb3)]

/-- A shifted shell scale dominates a fixed fraction of its unshifted
counterpart. -/
theorem shiftedDensityScaleLower (gamma : ℝ) {M : ℕ} (hM : 1 ≤ M) :
    (1 / 5 : ℝ) * ((M : ℝ) + 4) ^ (1 - gamma) ≤
      (M : ℝ) * ((M : ℝ) + 4) ^ (-gamma) := by
  have hx : (0 : ℝ) < (M : ℝ) + 4 := by positivity
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have hfrac : ((M : ℝ) + 4) / 5 ≤ M := by
    have hMR : (1 : ℝ) ≤ M := by exact_mod_cast hM
    linarith
  have hmul := mul_le_mul_of_nonneg_right hfrac
    (Real.rpow_nonneg hx.le (-gamma))
  calc
    (1 / 5 : ℝ) * ((M : ℝ) + 4) ^ (1 - gamma) =
        (((M : ℝ) + 4) / 5) * ((M : ℝ) + 4) ^ (-gamma) := by
      rw [show (1 : ℝ) - gamma = 1 + (-gamma) by ring,
        Real.rpow_add hx, Real.rpow_one]
      ring
    _ ≤ (M : ℝ) * ((M : ℝ) + 4) ^ (-gamma) := hmul

/-- The exact logarithmic bootstrap schedule has vanishing exceptional
proportion on complete dyadic shells whenever its density exponent is
subcritical. -/
theorem shellBootstrapRatioTendstoZero
    {r eta chi Dc omega : ℝ} (p : StageSetup r eta)
    (hchi0 : 0 < chi) (hchir : chi < r) (hchi1 : chi ≤ 1)
    (hDc0 : 0 < Dc) (hDc1 : Dc ≤ 1)
    (hDcRate : Dc ≤ quadraticWindowDensityRate eta)
    (hchiDc : chi * Dc < 1)
    (homega0 : 0 < omega)
    (hdensity : densityGamma omega chi < 1) :
    Tendsto (fun M =>
      shellExceptionalRatio (shellBootstrap p omega M) M)
      atTop (nhds 0) := by
  let gamma := densityGamma omega chi
  let s := 1 - gamma
  let A := bootstrapScheduleA p chi Dc omega
  let B := 2 * (|A| + 1)
  let c := Real.log 2 * Dc / 5
  let C0 := Real.log 2 + 2 * (|A| + 1)
  have hs : 0 < s := by dsimp [s, gamma]; linarith
  have hc : 0 < c := by
    dsimp [c]
    positivity
  have htReal := tendsto_exp_log_sq_sub_rpow (A := B) hc hs
  have hxT : Tendsto (fun M : ℕ => (M : ℝ) + 4) atTop atTop :=
    tendsto_atTop_add_const_right atTop (4 : ℝ)
      tendsto_natCast_atTop_atTop
  have htCore : Tendsto (fun M : ℕ =>
      Real.exp (B * (Real.log ((M : ℝ) + 4)) ^ 2 -
        c * ((M : ℝ) + 4) ^ s)) atTop (nhds 0) :=
    htReal.comp hxT
  have htUpper : Tendsto (fun M : ℕ =>
      Real.exp (C0 + B * (Real.log ((M : ℝ) + 4)) ^ 2 -
        c * ((M : ℝ) + 4) ^ s)) atTop (nhds 0) := by
    have hconst : Tendsto (fun _M : ℕ => Real.exp C0)
        atTop (nhds (Real.exp C0)) := tendsto_const_nhds
    have hmul : Tendsto (fun M : ℕ => Real.exp C0 *
        Real.exp (B * (Real.log ((M : ℝ) + 4)) ^ 2 -
          c * ((M : ℝ) + 4) ^ s)) atTop
        (nhds (Real.exp C0 * 0)) := hconst.mul htCore
    convert hmul using 1
    · funext M
      rw [show C0 + B * Real.log ((M : ℝ) + 4) ^ 2 -
          c * ((M : ℝ) + 4) ^ s =
        C0 + (B * Real.log ((M : ℝ) + 4) ^ 2 -
          c * ((M : ℝ) + 4) ^ s) by ring,
        Real.exp_add]
    · simp
  have hupper : ∀ᶠ M : ℕ in atTop,
      shellExceptionalRatio (shellBootstrap p omega M) M ≤
        Real.exp (C0 + B * (Real.log ((M : ℝ) + 4)) ^ 2 -
          c * ((M : ℝ) + 4) ^ s) := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with M hM
    let R := stageCount omega M
    let x := Real.log ((M : ℝ) + 4)
    have hbase := shellBootstrapRatioLeExp p hchi0 hchir hchi1
      hDc0 hDc1 hDcRate hchiDc R M
    have hlog := bootstrapLogBoundScheduleLe p hchi0 hchir hchi1
      hDc0 hDc1 homega0.le M
    have hD := scheduleDensityLower hchi0 hchi1 hDc0.le
      homega0.le M
    have hscale := shiftedDensityScaleLower gamma hM
    have hDM : Dc / 5 * ((M : ℝ) + 4) ^ s ≤
        bootstrapD chi Dc R * M := by
      have h1 := mul_le_mul_of_nonneg_left hscale hDc0.le
      have h2 := mul_le_mul_of_nonneg_right hD (Nat.cast_nonneg M)
      dsimp [s]
      nlinarith
    have hxSq : (x + 1) ^ 2 ≤ 2 * x ^ 2 + 2 := by
      nlinarith [sq_nonneg (x - 1)]
    have hA : A ≤ |A| + 1 := by linarith [le_abs_self A]
    have hAx : A * (x + 1) ^ 2 ≤
        (|A| + 1) * (2 * x ^ 2 + 2) := by
      exact (mul_le_mul_of_nonneg_right hA (sq_nonneg (x + 1))).trans
        (mul_le_mul_of_nonneg_left hxSq (by positivity))
    apply hbase.trans
    apply Real.exp_le_exp.2
    dsimp [shellBootstrap, R] at hbase
    dsimp [gamma, s, A, B, c, C0, x] at hlog hD hDM hAx ⊢
    have hpref := hlog.trans hAx
    have hdecay := mul_le_mul_of_nonneg_left hDM
      (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
    nlinarith
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds htUpper
  · filter_upwards with M
    exact shellExceptionalRatio_nonneg _ _
  · exact hupper

set_option maxHeartbeats 2000000 in
/-- Quantitative strengthening of the varying-shell estimate.  Every strict
power below the density exponent is available with shell prefactor `2`. -/
theorem eventuallyShellBootstrapRatioLeStretched
    {r eta chi Dc omega sigma : ℝ} (p : StageSetup r eta)
    (hchi0 : 0 < chi) (hchir : chi < r) (hchi1 : chi ≤ 1)
    (hDc0 : 0 < Dc) (hDc1 : Dc ≤ 1)
    (hDcRate : Dc ≤ quadraticWindowDensityRate eta)
    (hchiDc : chi * Dc < 1)
    (homega0 : 0 < omega)
    (hsigma0 : 0 < sigma)
    (hsigma : sigma < 1 - densityGamma omega chi) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ M : ℕ in atTop,
      shellExceptionalRatio (shellBootstrap p omega M) M ≤
        2 * Real.exp (-c * ((M : ℝ) + 4) ^ sigma) := by
  let gamma := densityGamma omega chi
  let s := 1 - gamma
  let A := bootstrapScheduleA p chi Dc omega
  let B := 2 * (|A| + 1)
  let c0 := Real.log 2 * Dc / 5
  let C0 := Real.log 2 + 2 * (|A| + 1)
  let c := c0 / 4
  have hs : 0 < s := by dsimp [s, gamma]; linarith
  have hc0 : 0 < c0 := by dsimp [c0]; positivity
  have hc : 0 < c := by dsimp [c]; positivity
  have hB0 : 0 ≤ B := by dsimp [B]; positivity
  let q := c0 / (8 * (|B| + 1))
  have hq : 0 < q := by dsimp [q]; positivity
  have hlogSmallReal :=
    (isLittleO_log_rpow_rpow_atTop (s := s) 2 hs).bound hq
  have hxT : Tendsto (fun M : ℕ => (M : ℝ) + 4) atTop atTop :=
    tendsto_atTop_add_const_right atTop (4 : ℝ)
      tendsto_natCast_atTop_atTop
  have hlogSmall := hxT.eventually hlogSmallReal
  have hpowT : Tendsto (fun M : ℕ => ((M : ℝ) + 4) ^ s)
      atTop atTop := (tendsto_rpow_atTop hs).comp hxT
  have hconstLarge : ∀ᶠ M : ℕ in atTop,
      8 * (|C0| + 1) / c0 ≤ ((M : ℝ) + 4) ^ s :=
    (tendsto_atTop.1 hpowT) _
  refine ⟨c, hc, ?_⟩
  filter_upwards [hlogSmall, hconstLarge,
    eventually_ge_atTop (1 : ℕ)] with M hlogSmall hconstLarge hM
  let R := stageCount omega M
  let x : ℝ := (M : ℝ) + 4
  let lx := Real.log x
  have hx : 1 ≤ x := by
    dsimp [x]
    have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
    linarith
  have hxs0 : 0 ≤ x ^ s := Real.rpow_nonneg (zero_le_one.trans hx) _
  have hlx0 : 0 ≤ lx := by dsimp [lx]; exact Real.log_nonneg hx
  have hbase := shellBootstrapRatioLeExp p hchi0 hchir hchi1
    hDc0 hDc1 hDcRate hchiDc R M
  have hlog := bootstrapLogBoundScheduleLe p hchi0 hchir hchi1
    hDc0 hDc1 homega0.le M
  have hD := scheduleDensityLower hchi0 hchi1 hDc0.le
    homega0.le M
  have hscale := shiftedDensityScaleLower gamma hM
  have hDM : Dc / 5 * x ^ s ≤ bootstrapD chi Dc R * M := by
    have h1 := mul_le_mul_of_nonneg_left hscale hDc0.le
    have h2 := mul_le_mul_of_nonneg_right hD (Nat.cast_nonneg M)
    dsimp [x, s]
    nlinarith
  have hxSq : (lx + 1) ^ 2 ≤ 2 * lx ^ 2 + 2 := by
    nlinarith [sq_nonneg (lx - 1)]
  have hAle : A ≤ |A| + 1 := by linarith [le_abs_self A]
  have hAx : A * (lx + 1) ^ 2 ≤
      (|A| + 1) * (2 * lx ^ 2 + 2) := by
    exact (mul_le_mul_of_nonneg_right hAle (sq_nonneg (lx + 1))).trans
      (mul_le_mul_of_nonneg_left hxSq (by positivity))
  have hexpBound :
      shellExceptionalRatio (shellBootstrap p omega M) M ≤
        Real.exp (C0 + B * lx ^ 2 - c0 * x ^ s) := by
    apply hbase.trans
    apply Real.exp_le_exp.2
    dsimp [shellBootstrap, R] at hbase
    dsimp [gamma, s, A, B, c0, C0, x, lx] at hlog hD hDM hAx ⊢
    have hpref := hlog.trans hAx
    have hdecay := mul_le_mul_of_nonneg_left hDM
      (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
    nlinarith
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hlx0 2),
    Real.norm_eq_abs, abs_of_nonneg hxs0] at hlogSmall
  have hBLog : B * lx ^ (2 : ℕ) ≤ c0 / 8 * x ^ s := by
    have hBabs : B ≤ |B| + 1 := by linarith [le_abs_self B]
    have hmul := mul_le_mul_of_nonneg_left hlogSmall
      (by positivity : 0 ≤ |B| + 1)
    dsimp [q] at hmul
    have hden : |B| + 1 ≠ 0 := ne_of_gt (by positivity)
    have hreform : (|B| + 1) * (c0 / (8 * (|B| + 1)) * x ^ s) =
        c0 / 8 * x ^ s := by
      field_simp [hden]
    rw [hreform] at hmul
    exact (mul_le_mul_of_nonneg_right hBabs (sq_nonneg lx)).trans
      (by simpa [mul_assoc] using hmul)
  have hC0 : C0 ≤ c0 / 8 * x ^ s := by
    have hcross := mul_le_mul_of_nonneg_left hconstLarge hc0.le
    have hCabs : C0 ≤ |C0| + 1 := by linarith [le_abs_self C0]
    have hrewrite : c0 * (8 * (|C0| + 1) / c0) =
        8 * (|C0| + 1) := by field_simp [hc0.ne']
    rw [hrewrite] at hcross
    change 8 * (|C0| + 1) ≤ c0 * x ^ s at hcross
    have hdiv := (div_le_div_iff_of_pos_right
      (by norm_num : (0 : ℝ) < 8)).2 hcross
    calc
      C0 ≤ |C0| + 1 := hCabs
      _ = (8 * (|C0| + 1)) / 8 := by ring
      _ ≤ (c0 * x ^ s) / 8 := hdiv
      _ = c0 / 8 * x ^ s := by ring
  have hsigPow : x ^ sigma ≤ x ^ s :=
    Real.rpow_le_rpow_of_exponent_le hx (by dsimp [s]; exact hsigma.le)
  have hexponents :
      C0 + B * lx ^ 2 - c0 * x ^ s ≤
        Real.log 2 - c * x ^ sigma := by
    have hlog2pos := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    dsimp [c]
    nlinarith
  calc
    shellExceptionalRatio (shellBootstrap p omega M) M ≤
        Real.exp (C0 + B * lx ^ 2 - c0 * x ^ s) := hexpBound
    _ ≤ Real.exp (Real.log 2 - c * x ^ sigma) :=
      Real.exp_le_exp.2 hexponents
    _ = 2 * Real.exp (-c * x ^ sigma) := by
      rw [show Real.log 2 - c * x ^ sigma =
        Real.log 2 + (-c * x ^ sigma) by ring, Real.exp_add,
        Real.exp_log (by norm_num : (0 : ℝ) < 2)]

end

end FirstPassageLinearTransport

end

/- From FirstPassageLinearTransport.StretchedLogLanding.lean. -/
section

/-
Copyright (c) 2026 Idris Ali Shaik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Idris Ali Shaik
-/


/-!
# Stretched-logarithmic landing

Power-versus-logarithm asymptotics for the stopped-stage schedule and the
uniform shellwise landing estimate at every fixed exponent below one.
-/

namespace FirstPassageLinearTransport

open scoped Real Topology BigOperators
open Filter

noncomputable section

/-- A logarithmic startup term plus a strictly smaller power is eventually
dominated by the target power. -/
theorem eventuallyLogAddRpowLe
    {A C c a delta : ℝ}
    (hA : 0 ≤ A) (hC : 0 ≤ C) (hc : 0 < c)
    (hdelta : delta < 1) (ha : delta < a) :
    ∀ᶠ x : ℝ in atTop,
      A * Real.log x + C * x ^ (1 - a) ≤
        c * x ^ (1 - delta) := by
  have hs : 0 < 1 - delta := sub_pos.mpr hdelta
  let q1 := c / (2 * (A + 1))
  let q2 := c / (2 * (C + 1))
  have hq1 : 0 < q1 := by dsimp [q1]; positivity
  have hq2 : 0 < q2 := by dsimp [q2]; positivity
  have hlog := (isLittleO_log_rpow_atTop hs).bound hq1
  have hpow := (tendsto_rpow_neg_atTop (sub_pos.mpr ha)).eventually
    (Iio_mem_nhds hq2)
  filter_upwards [hlog, hpow, eventually_ge_atTop (1 : ℝ)] with x hxlog hxpow hx1
  have hlog0 : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hx0 : 0 < x := zero_lt_one.trans_le hx1
  have htarget0 : 0 ≤ x ^ (1 - delta) := Real.rpow_nonneg hx0.le _
  rw [Real.norm_eq_abs, abs_of_nonneg hlog0,
    Real.norm_eq_abs, abs_of_nonneg htarget0] at hxlog
  have hfirst : A * Real.log x ≤ c / 2 * x ^ (1 - delta) := by
    have hmul := mul_le_mul_of_nonneg_left hxlog hA
    dsimp [q1] at hmul
    have hfrac : A / (A + 1) ≤ 1 := by
      apply (div_le_one (by linarith)).2
      linarith
    have hcoef : A * (c / (2 * (A + 1))) ≤ c / 2 := by
      rw [show A * (c / (2 * (A + 1))) =
        (c / 2) * (A / (A + 1)) by field_simp]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hfrac
        (div_nonneg hc.le (by norm_num : (0 : ℝ) ≤ 2))
    calc
      A * Real.log x ≤ A * (q1 * x ^ (1 - delta)) := hmul
      _ = (A * q1) * x ^ (1 - delta) := by ring
      _ ≤ (c / 2) * x ^ (1 - delta) :=
        mul_le_mul_of_nonneg_right hcoef htarget0
  have hxpow0 : 0 ≤ x ^ (delta - a) := Real.rpow_nonneg hx0.le _
  have hpowRewrite : x ^ (-(a - delta)) = x ^ (delta - a) := by
    congr 1
    ring
  rw [hpowRewrite] at hxpow
  have hsecond : C * x ^ (1 - a) ≤ c / 2 * x ^ (1 - delta) := by
    have hid : x ^ (1 - a) = x ^ (1 - delta) * x ^ (delta - a) := by
      rw [← Real.rpow_add hx0]
      congr 1
      ring
    rw [hid]
    have hmul := mul_le_mul_of_nonneg_left hxpow.le hC
    have hfrac : C / (C + 1) ≤ 1 := by
      apply (div_le_one (by linarith)).2
      linarith
    have hcoef : C * q2 ≤ c / 2 := by
      dsimp [q2]
      rw [show C * (c / (2 * (C + 1))) =
        (c / 2) * (C / (C + 1)) by field_simp]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hfrac
        (div_nonneg hc.le (by norm_num : (0 : ℝ) ≤ 2))
    calc
      C * (x ^ (1 - delta) * x ^ (delta - a)) =
          x ^ (1 - delta) * (C * x ^ (delta - a)) := by ring
      _ ≤ x ^ (1 - delta) * (C * q2) :=
        mul_le_mul_of_nonneg_left hmul htarget0
      _ ≤ x ^ (1 - delta) * (c / 2) :=
        mul_le_mul_of_nonneg_left hcoef htarget0
      _ = c / 2 * x ^ (1 - delta) := by ring
  nlinarith

/-- Descent exponent induced by `omega log M` stages of contraction `r`. -/
def descentAlpha (omega r : ℝ) : ℝ :=
  omega * Real.log (1 / r)

/-- Flooring the logarithmic stage count costs at most one factor of `r⁻¹`. -/
theorem stageCountRpowUpper
    {r omega : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (M : ℕ) :
    r ^ (stageCount omega M) ≤
      r⁻¹ * ((M : ℝ) + 4) ^ (-descentAlpha omega r) := by
  have hx : (0 : ℝ) < (M : ℝ) + 4 := by positivity
  have hfloor := stageCount_gt_sub_one (omega := omega) M
  have hp : r ^ (stageCount omega M : ℝ) ≤
      r ^ (omega * Real.log ((M : ℝ) + 4) - 1) :=
    (Real.rpow_lt_rpow_of_exponent_gt hr0 hr1 hfloor).le
  rw [Real.rpow_natCast] at hp
  calc
    r ^ stageCount omega M ≤
        r ^ (omega * Real.log ((M : ℝ) + 4) - 1) := hp
    _ = r⁻¹ * ((M : ℝ) + 4) ^ (-descentAlpha omega r) := by
      rw [Real.rpow_sub hr0, Real.rpow_one,
        rpowLogScheduleIdentity hr0 hx]
      unfold descentAlpha densityGamma
      ring

/-- Uniform shellwise stretched-log landing for the logarithmic stopped-stage
schedule. -/
theorem eventuallyShellLanding
    {r eta omega delta : ℝ} (p : StageSetup r eta)
    (homega0 : 0 < omega) (hdelta1 : delta < 1)
    (hdescent : delta < descentAlpha omega r) :
    ∀ᶠ M : ℕ in atTop, ∀ n : ℕ,
      0 < n → n ∈ dyadicShell M →
      n ∈ bootstrapSet p (stageCount omega M) →
      (stageOrbit p (stageCount omega M) n : ℝ) ≤
        Real.exp ((Real.log n) ^ (1 - delta)) := by
  let a := descentAlpha omega r
  let A := omega * Real.log (stageK p)
  let C := r⁻¹ * Real.log 2
  let c := (Real.log 2 / 5) ^ (1 - delta)
  have hA : 0 ≤ A := by
    dsimp [A]
    exact mul_nonneg homega0.le
      (Real.log_nonneg (stageK_one_le p))
  have hC : 0 ≤ C := by
    dsimp [C]
    exact mul_nonneg (inv_nonneg.mpr p.r_pos.le)
      (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
  have hc : 0 < c := by
    dsimp [c]
    exact Real.rpow_pos_of_pos (by positivity) _
  have hscalarReal := eventuallyLogAddRpowLe hA hC hc
    hdelta1 hdescent
  have hxT : Tendsto (fun M : ℕ => (M : ℝ) + 4) atTop atTop :=
    tendsto_atTop_add_const_right atTop (4 : ℝ)
      tendsto_natCast_atTop_atTop
  have hscalar : ∀ᶠ M : ℕ in atTop,
      A * Real.log ((M : ℝ) + 4) +
          C * ((M : ℝ) + 4) ^ (1 - a) ≤
        c * ((M : ℝ) + 4) ^ (1 - delta) :=
    hxT.eventually hscalarReal
  filter_upwards [hscalar, eventually_ge_atTop (1 : ℕ)] with M hsc hM
  intro n hn hnshell hnboot
  let R := stageCount omega M
  let x : ℝ := (M : ℝ) + 4
  have hx : 0 < x := by dsimp [x]; positivity
  have hstage := stageOrbit_le_power p hn hnboot
  have hRle := stageCount_le homega0.le M
  have hlogK0 : 0 ≤ Real.log (stageK p) :=
    Real.log_nonneg (stageK_one_le p)
  have hstartup : (R : ℝ) * Real.log (stageK p) ≤
      A * Real.log x := by
    dsimp [R, A, x]
    simpa [mul_assoc, mul_left_comm, mul_comm] using
      mul_le_mul_of_nonneg_right hRle hlogK0
  have hrpow := stageCountRpowUpper (omega := omega)
    p.r_pos p.r_lt_one M
  have hlogn0 : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  have hnupper : (n : ℝ) < (2 : ℝ) ^ (M + 1) := by
    exact_mod_cast (mem_dyadicShell.mp hnshell).2
  have hlognUpper : Real.log n ≤ ((M : ℝ) + 1) * Real.log 2 := by
    have h := Real.log_le_log (by exact_mod_cast hn) hnupper.le
    rw [Real.log_pow] at h
    push_cast at h
    exact h
  have hMx : (M : ℝ) + 1 ≤ x := by dsimp [x]; linarith
  have htail : (r ^ R : ℝ) * Real.log n ≤
      C * x ^ (1 - a) := by
    have hrhs0 : 0 ≤ r⁻¹ * ((M : ℝ) + 4) ^
        (-descentAlpha omega r) :=
      mul_nonneg (inv_nonneg.mpr p.r_pos.le)
        (Real.rpow_nonneg (by positivity) _)
    have h1 := mul_le_mul hrpow hlognUpper hlogn0 hrhs0
    have h2 : r⁻¹ * x ^ (-a) * (((M : ℝ) + 1) * Real.log 2) ≤
        r⁻¹ * Real.log 2 * x ^ (1 - a) := by
      have hxm := mul_le_mul_of_nonneg_right hMx
        (mul_nonneg (inv_nonneg.mpr p.r_pos.le)
          (Real.rpow_nonneg hx.le (-a)))
      have hid : r⁻¹ * x ^ (-a) * (x * Real.log 2) =
          r⁻¹ * Real.log 2 * x ^ (1 - a) := by
        rw [show (1 : ℝ) - a = 1 + (-a) by ring,
          Real.rpow_add hx, Real.rpow_one]
        ring
      calc
        r⁻¹ * x ^ (-a) * (((M : ℝ) + 1) * Real.log 2)
            = (((M : ℝ) + 1) * (r⁻¹ * x ^ (-a))) *
                Real.log 2 := by ring
        _ ≤ (x * (r⁻¹ * x ^ (-a))) * Real.log 2 :=
          mul_le_mul_of_nonneg_right hxm
            (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
        _ = r⁻¹ * x ^ (-a) * (x * Real.log 2) := by ring
        _ = r⁻¹ * Real.log 2 * x ^ (1 - a) := hid
    exact h1.trans h2
  have hexponent : (R : ℝ) * Real.log (stageK p) +
      (r ^ R : ℝ) * Real.log n ≤
        c * x ^ (1 - delta) := by
    dsimp [A, C, a, c, x] at hsc ⊢
    exact (add_le_add hstartup htail).trans hsc
  have htargetBase : Real.log 2 / 5 * x ≤ Real.log n := by
    have hfrac : x / 5 ≤ (M : ℝ) := by
      dsimp [x]
      have hMR : (1 : ℝ) ≤ M := by exact_mod_cast hM
      linarith
    have hlowerNat : (2 : ℕ) ^ M ≤ n :=
      (mem_dyadicShell.mp hnshell).1
    have hlower : (M : ℝ) * Real.log 2 ≤ Real.log n := by
      have hlowerCast : (2 : ℝ) ^ M ≤ (n : ℝ) := by
        exact_mod_cast hlowerNat
      have h := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ M)
        hlowerCast
      rw [Real.log_pow] at h
      exact h
    nlinarith [mul_le_mul_of_nonneg_right hfrac
      (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le]
  have htarget : c * x ^ (1 - delta) ≤
      (Real.log n) ^ (1 - delta) := by
    have hpow := Real.rpow_le_rpow
      (by positivity : (0 : ℝ) ≤ Real.log 2 / 5 * x)
      htargetBase (sub_pos.mpr hdelta1).le
    have hmul : (Real.log 2 / 5 * x) ^ (1 - delta) =
        c * x ^ (1 - delta) := by
      rw [Real.mul_rpow (by positivity : 0 ≤ Real.log 2 / 5) hx.le]
    rw [← hmul]
    exact hpow
  have hprod : stageK p ^ R * (n : ℝ) ^ (r ^ R) =
      Real.exp ((R : ℝ) * Real.log (stageK p) +
        (r ^ R : ℝ) * Real.log n) := by
    rw [Real.exp_add, Real.rpow_def_of_pos (by exact_mod_cast hn)]
    congr 1
    · rw [← Real.exp_log (pow_pos (stageK_pos p) R), Real.log_pow]
    · congr 1
      ring
  calc
    (stageOrbit p R n : ℝ) ≤
        stageK p ^ R * (n : ℝ) ^ (r ^ R) := hstage
    _ = Real.exp ((R : ℝ) * Real.log (stageK p) +
        (r ^ R : ℝ) * Real.log n) := hprod
    _ ≤ Real.exp (c * x ^ (1 - delta)) :=
      Real.exp_le_exp.2 hexponent
    _ ≤ Real.exp ((Real.log n) ^ (1 - delta)) :=
      Real.exp_le_exp.2 htarget

end

end FirstPassageLinearTransport

end

/- From FirstPassageLinearTransport.ClockBudget.lean. -/
section

/-
Copyright (c) 2026 Idris Ali Shaik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Idris Ali Shaik
-/


/-!
# Explicit first-passage clock budget

Geometric first-passage clock control and the exact shellwise
`6.953 * log n` bound.
-/

namespace FirstPassageLinearTransport

open scoped Real Topology BigOperators
open Filter

noncomputable section

/-- The leading geometric first-passage clock coefficient lies strictly
below the explicit `6.953` budget. -/
theorem clockLeadingLt6953 {r : ℝ}
    (hr : r < clockThreshold) :
    1 / ((1 - r) * Real.log 2) < (6953 / 1000 : ℝ) := by
  have hclock : (0 : ℝ) < 6953 / 1000 := by norm_num
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hr1 : r < 1 := hr.trans clockThreshold_lt_one
  have hden : 0 < (1 - r) * Real.log 2 :=
    mul_pos (sub_pos.mpr hr1) hlog2
  rw [div_lt_iff₀ hden]
  unfold clockThreshold at hr
  have hclocklog : 0 < (6953 / 1000 : ℝ) * Real.log 2 :=
    mul_pos hclock hlog2
  have hbase : 1 / ((6953 / 1000 : ℝ) * Real.log 2) < 1 - r := by
    linarith
  rw [div_lt_iff₀ hclocklog] at hbase
  nlinarith

/-- The accumulated first-passage clock is eventually strictly below the
explicit `6.953 log n` budget, uniformly within each large shell. -/
theorem eventuallyShellClockLt6953
    {r eta omega : ℝ} (p : StageSetup r eta)
    (hrclock : r < clockThreshold) (homega0 : 0 < omega) :
    ∀ᶠ M : ℕ in atTop, ∀ n : ℕ,
      0 < n → n ∈ dyadicShell M →
      n ∈ bootstrapSet p (stageCount omega M) →
      (stageClock p (stageCount omega M) n : ℝ) <
        (6953 / 1000 : ℝ) * Real.log n := by
  let lead := 1 / ((1 - r) * Real.log 2)
  let gap := (6953 / 1000 : ℝ) - lead
  let A := omega ^ 2 * Real.logb 2 (stageK p)
  let c := gap * (Real.log 2 / 5)
  have hlead : lead < (6953 / 1000 : ℝ) := by
    dsimp [lead]
    exact clockLeadingLt6953 hrclock
  have hgap : 0 < gap := by dsimp [gap]; linarith
  have hA : 0 ≤ A := by
    dsimp [A]
    exact mul_nonneg (sq_nonneg omega)
      (Real.logb_nonneg (by norm_num) (stageK_one_le p))
  have hc : 0 < c := by dsimp [c]; positivity
  let q := c / (2 * (A + 1))
  have hq : 0 < q := by dsimp [q]; positivity
  have hsmallReal := (isLittleO_log_rpow_rpow_atTop
    (s := (1 : ℝ)) 2 (by norm_num)).bound hq
  have hxT : Tendsto (fun M : ℕ => (M : ℝ) + 4) atTop atTop :=
    tendsto_atTop_add_const_right atTop (4 : ℝ)
      tendsto_natCast_atTop_atTop
  have hsmall := hxT.eventually hsmallReal
  filter_upwards [hsmall, eventually_ge_atTop (1 : ℕ)] with M hsm hM
  intro n hn hnshell hnboot
  let R := stageCount omega M
  let x : ℝ := (M : ℝ) + 4
  have hx : 1 ≤ x := by
    dsimp [x]
    have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
    linarith
  have hlogx0 : 0 ≤ Real.log x := Real.log_nonneg hx
  have hxpow0 : 0 ≤ x ^ (1 : ℝ) := Real.rpow_nonneg (zero_le_one.trans hx) _
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hlogx0 2),
    Real.norm_eq_abs, abs_of_nonneg hxpow0, Real.rpow_one] at hsm
  have herrorScalar : A * (Real.log x) ^ 2 < c * x := by
    have hmul := mul_le_mul_of_nonneg_left hsm
      (by linarith : 0 ≤ A + 1)
    dsimp [q] at hmul
    have hcoef : A ≤ A + 1 := by linarith
    have hnonneg : 0 ≤ Real.log x ^ (2 : ℕ) := sq_nonneg _
    have hleft : A * Real.log x ^ (2 : ℕ) ≤
        (A + 1) * Real.log x ^ (2 : ℕ) :=
      mul_le_mul_of_nonneg_right hcoef hnonneg
    have hA1ne : A + 1 ≠ 0 := ne_of_gt (by linarith)
    have hhalf : (A + 1) * (c / (2 * (A + 1)) * x) =
        c / 2 * x := by
      field_simp [hA1ne]
    rw [hhalf] at hmul
    have hmid : A * Real.log x ^ (2 : ℕ) ≤ c / 2 * x :=
      hleft.trans (by simpa [mul_assoc] using hmul)
    have hcx : 0 < c * x := mul_pos hc (zero_lt_one.trans_le hx)
    exact hmid.trans_lt (by
      calc
        c / 2 * x = (c * x) / 2 := by ring
        _ < c * x := div_lt_self hcx (by norm_num))
  have hRle := stageCount_le homega0.le M
  have hR2 : (R : ℝ) ^ 2 ≤ (omega * Real.log x) ^ 2 := by
    have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
    nlinarith
  have hlogbK0 : 0 ≤ Real.logb 2 (stageK p) :=
    Real.logb_nonneg (by norm_num) (stageK_one_le p)
  have herror : (R : ℝ) ^ 2 * Real.logb 2 (stageK p) <
      gap * (Real.log 2 / 5 * x) := by
    have hmul := mul_le_mul_of_nonneg_right hR2 hlogbK0
    have hform : (omega * Real.log x) ^ 2 *
        Real.logb 2 (stageK p) = A * (Real.log x) ^ 2 := by
      dsimp [A]
      ring
    rw [hform] at hmul
    exact hmul.trans_lt (by
      dsimp [c] at herrorScalar
      nlinarith)
  have hlogLower : Real.log 2 / 5 * x ≤ Real.log n := by
    have hfrac : x / 5 ≤ (M : ℝ) := by
      dsimp [x]
      have hMR : (1 : ℝ) ≤ M := by exact_mod_cast hM
      linarith
    have hlowerNat : (2 : ℕ) ^ M ≤ n :=
      (mem_dyadicShell.mp hnshell).1
    have hlower : (M : ℝ) * Real.log 2 ≤ Real.log n := by
      have hlowerCast : (2 : ℝ) ^ M ≤ (n : ℝ) := by
        exact_mod_cast hlowerNat
      have h := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ M)
        hlowerCast
      rw [Real.log_pow] at h
      exact h
    nlinarith [mul_le_mul_of_nonneg_right hfrac
      (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le]
  have hclock := stageClock_le_logb p hn hnboot
  have hgeom := clockGeomLeInvOneSub p.r_pos.le p.r_lt_one R
  have hlogbN0 : 0 ≤ Real.logb 2 n :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast hn)
  have hleading : clockGeom r R * Real.logb 2 n ≤
      lead * Real.log n := by
    have hmul := mul_le_mul_of_nonneg_right hgeom hlogbN0
    have hlog2ne := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
    have heq : (1 - r)⁻¹ * Real.logb 2 n = lead * Real.log n := by
      dsimp [lead]
      rw [Real.logb]
      field_simp [hlog2ne]
    exact hmul.trans_eq heq
  have hlogn0 : 0 < Real.log n := by
    have hn2 : 2 ≤ n := by
      have hpow2 : 2 ≤ 2 ^ M := by
        have hp : 2 ^ 1 ≤ 2 ^ M :=
          Nat.pow_le_pow_right (by norm_num) hM
        simpa using hp
      exact hpow2.trans (mem_dyadicShell.mp hnshell).1
    exact Real.log_pos (by exact_mod_cast hn2)
  calc
    (stageClock p R n : ℝ) ≤
        clockGeom r R * Real.logb 2 n +
          (R : ℝ) ^ 2 * Real.logb 2 (stageK p) := hclock
    _ < lead * Real.log n + gap * Real.log n := by
      apply add_lt_add_of_le_of_lt hleading
      exact herror.trans_le (mul_le_mul_of_nonneg_left hlogLower hgap.le)
    _ = (6953 / 1000 : ℝ) * Real.log n := by
      dsimp [gap]
      ring

end

end FirstPassageLinearTransport

end

/- From FirstPassageLinearTransport.NaturalDensityDescent.lean. -/
section

/-
Copyright (c) 2026 Idris Ali Shaik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Idris Ali Shaik
-/


/-!
# Natural-density descent assembly

Passage from uniform dyadic-shell landing and clock estimates to the
standalone natural-density-one timed descent theorem.
-/

namespace FirstPassageLinearTransport

open scoped Real Topology BigOperators
open Filter

noncomputable section

/-- Any property that holds uniformly on every sufficiently large dyadic
shell holds for all sufficiently large positive integers at their own shell
index. -/
theorem eventuallyOfEventuallyShellwise
    (P : ℕ → ℕ → Prop)
    (hP : ∀ᶠ M : ℕ in atTop, ∀ n : ℕ,
      0 < n → n ∈ dyadicShell M → P M n) :
    ∀ᶠ n : ℕ in atTop, 0 < n → P (Nat.log 2 n) n := by
  obtain ⟨M0, hM0⟩ := eventually_atTop.1 hP
  filter_upwards [eventually_ge_atTop (2 ^ M0)] with n hn
  intro hnpos
  have hlog : M0 ≤ Nat.log 2 n :=
    Nat.le_log_of_pow_le (by norm_num) hn
  exact hM0 (Nat.log 2 n) hlog n hnpos (mem_dyadicShell_log hnpos)

/-- For any compatible scalar and stage parameters, the assembled set has
the full timed stretched-log conclusion. -/
theorem assembledBootstrapTimedDescentEventually
    {r eta chi Dc omega delta : ℝ} (p : StageSetup r eta)
    (hchi0 : 0 < chi) (hchir : chi < r) (hchi1 : chi ≤ 1)
    (hDc0 : 0 < Dc) (hDc1 : Dc ≤ 1)
    (hDcRate : Dc ≤ quadraticWindowDensityRate eta)
    (hchiDc : chi * Dc < 1)
    (homega0 : 0 < omega)
    (hdensity : densityGamma omega chi < 1)
    (hdelta1 : delta < 1)
    (hdescent : delta < descentAlpha omega r)
    (hrclock : r < clockThreshold) :
    NaturalDensityOne (assembledBootstrap p omega) ∧
      ∀ᶠ n : ℕ in atTop,
        n ∈ assembledBootstrap p omega →
          HasTimedStretchedLogDescent delta (6953 / 1000) n := by
  have hdense : NaturalDensityOne (assembledBootstrap p omega) :=
    assembledBootstrap_naturalDensityOne_of_vanish p omega
      (shellBootstrapRatioTendstoZero p hchi0 hchir hchi1
        hDc0 hDc1 hDcRate hchiDc homega0 hdensity)
  have hlandingM := eventuallyShellLanding p homega0 hdelta1 hdescent
  have hclockM := eventuallyShellClockLt6953 p hrclock homega0
  have hlanding := eventuallyOfEventuallyShellwise
    (fun M n => n ∈ bootstrapSet p (stageCount omega M) →
      (stageOrbit p (stageCount omega M) n : ℝ) ≤
        Real.exp ((Real.log n) ^ (1 - delta))) hlandingM
  have hclock := eventuallyOfEventuallyShellwise
    (fun M n => n ∈ bootstrapSet p (stageCount omega M) →
      (stageClock p (stageCount omega M) n : ℝ) <
        (6953 / 1000 : ℝ) * Real.log n) hclockM
  refine ⟨hdense, ?_⟩
  filter_upwards [hlanding, hclock, eventually_gt_atTop (0 : ℕ)] with n
    hnlanding hnclock hnpos hnassembled
  have hnboot := mem_shellBootstrap_of_mem_assembled p hnassembled
  exact assembledBootstrap_timed_descent_of_scalar_bounds p
    (hnlanding hnpos hnboot) (hnclock hnpos hnboot)

/-- Standalone V2 headline theorem: for every fixed `0 < delta < 1`, a
natural-density-one set reaches the stretched-log threshold along a literal
shortcut Collatz iterate before `6.953 log n` steps. -/
theorem firstPassageLinearTransportMain
    {delta : ℝ} (hdelta0 : 0 < delta) (hdelta1 : delta < 1) :
    ∃ S : Set ℕ,
      NaturalDensityOne S ∧
        ∀ᶠ n : ℕ in atTop,
          n ∈ S →
            HasTimedStretchedLogDescent delta (6953 / 1000) n := by
  let h : HeadlineScalars delta :=
    Classical.choice (exists_headlineScalars hdelta0 hdelta1)
  let p : StageSetup h.r h.eta :=
    Classical.choice (exists_stageSetup h.a0_lt_r h.r_lt_one
      h.eta_pos h.eta_gap)
  let Dc := quadraticWindowDensityRate h.eta
  have hDc0 : 0 < Dc := by
    dsimp [Dc]
    exact (extendedWindow_powerDense p).D_pos
  have hDc1 : Dc ≤ 1 := by
    dsimp [Dc]
    exact (extendedWindow_powerDense p).D_le_one
  have hchiDc : h.chi * Dc < 1 := by
    have hprod : h.chi * Dc ≤ h.chi * 1 :=
      mul_le_mul_of_nonneg_left hDc1 h.chi_pos.le
    nlinarith [h.chi_lt_r.trans h.r_lt_one]
  have hdensity : densityGamma h.omega h.chi < 1 := by
    simpa [densityGamma, one_div] using h.density_compat
  have hdescent : delta < descentAlpha h.omega h.r := by
    simpa [descentAlpha, one_div] using h.descent_compat
  refine ⟨assembledBootstrap p h.omega, ?_⟩
  exact assembledBootstrapTimedDescentEventually p
    h.chi_pos h.chi_lt_r h.chi_le_one hDc0 hDc1 le_rfl hchiDc
    h.omega_pos hdensity hdelta1 hdescent h.r_lt_clock

end

end FirstPassageLinearTransport

end

namespace SharpBounds

open Classical Filter
open scoped BigOperators Real Topology
open FirstPassageLinearTransport

/-- Airtight Mathlib-bound spec: Korec (1994) almost-all Collatz descent exponent `θ`.
    The natural density of integers `n ≥ 2` whose Collatz orbit drops below `n^θ` is `1`
    (Korec proved every `θ > log(3)/log(4) ≈ 0.79248`; Tao 2019 proved every `f(n) → ∞`). -/
def B22CollatzKorecExponent07925Bound (θ : ℝ) : Prop :=
  let T (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else 3 * n + 1
  ∀ ε : ℝ, 0 < ε → ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
    1 - ε ≤ (((Finset.Icc 2 N).filter
      (fun n => ∃ k : ℕ, ((T^[k] n : ℕ) : ℝ) < (n : ℝ) ^ θ)).card : ℝ) / (N : ℝ)

private theorem density_transfer {S : Set ℕ} {P : ℕ → Prop} [DecidablePred P]
    (hS : NaturalDensityOne S) (hP : ∀ᶠ n : ℕ in atTop, n ∈ S → P n) :
    ∀ ε : ℝ, 0 < ε → ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      1 - ε ≤ (((Finset.Icc 2 N).filter P).card : ℝ) / (N : ℝ) := by
  classical
  intro ε he
  obtain ⟨M,hM⟩ := eventually_atTop.1 hP
  let B := max M 2
  have hmiss : ∀ᶠ N : ℕ in atTop, (badCount S N : ℝ) / (N : ℝ) < ε / 2 :=
    hS.eventually (Iio_mem_nhds (show (0 : ℝ) < ε/2 by linarith))
  obtain ⟨L,hL⟩ := eventually_atTop.1 hmiss
  obtain ⟨K,hK⟩ := exists_nat_ge (2 * (B : ℝ) / ε)
  refine ⟨max 2 (max K L), ?_⟩
  intro N hN
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hKN : K ≤ N := by omega
  have hNrat : (2 * (B : ℝ) / ε) ≤ N :=
    hK.trans (by exact_mod_cast hKN)
  have hB : (B : ℝ) ≤ ε / 2 * N := by
    have := (div_le_iff₀ he).mp hNrat
    linarith only [this]
  have hbads := (div_lt_iff₀ hNpos).mp (hL N (by omega))
  let miss := (Finset.Icc 1 N).filter (fun n => n ∉ S)
  let good := (Finset.Icc 2 N).filter P
  have cover : Finset.Icc 1 N ⊆ (Finset.Icc 1 B ∪ miss) ∪ good := by
    intro n hn
    obtain ⟨hn1,hnN⟩ := Finset.mem_Icc.mp hn
    by_cases hsmall : n ≤ B
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨hn1,hsmall⟩))
    by_cases hnS : n ∈ S
    · have hnB : B < n := by omega
      have hn2 : 2 ≤ n := (le_max_right _ _).trans hnB.le
      have hnM : M ≤ n := (le_max_left _ _).trans hnB.le
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨hn2,hnN⟩,hM n hnM hnS⟩)
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hn,hnS⟩))
  have hcard : N ≤ B + badCount S N + good.card := by
    have hu := (Finset.card_le_card cover).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    simpa [Nat.card_Icc,miss,badCount] using hu
  have hcardR : (N : ℝ) ≤ (B : ℝ) + (badCount S N : ℝ) + (good.card : ℝ) := by
    exact_mod_cast hcard
  apply (le_div_iff₀ hNpos).mpr
  dsimp only [good] at hcardR
  linarith only [hcardR,hB,hbads]

theorem collatz_natural_density_every_positive {θ : ℝ} (hθ : 0 < θ) :
    B22CollatzKorecExponent07925Bound θ := by
  classical
  obtain ⟨S, hDense, hSource⟩ := firstPassageLinearTransportMain
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have ht : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hbound := ht.eventually_ge_atTop ((2 / θ) ^ 2)
  have good :
      ∀ᶠ n : ℕ in atTop, n ∈ S →
        ∃ k : ℕ, (rawOrbit k n : ℝ) < (n : ℝ) ^ θ := by
    filter_upwards [hSource, hbound, eventually_ge_atTop (2 : ℕ)] with n horbit hlo hn
    intro hs
    obtain ⟨k, htime, hlanding⟩ := horbit hs
    have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hn0 : (0 : ℝ) < n := by linarith
    have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
    have hr : 2 / θ ≤ Real.sqrt (Real.log (n : ℝ)) :=
      (Real.le_sqrt (by positivity) hlog.le).mpr hlo
    have hr' : 1 < θ * Real.sqrt (Real.log (n : ℝ)) := by
      have htwo := (div_le_iff₀ hθ).mp hr
      linarith only [htwo]
    have hb : Real.sqrt (Real.log (n : ℝ)) < Real.log (n : ℝ) * θ := by
      calc
        Real.sqrt (Real.log (n : ℝ)) = 1 * Real.sqrt (Real.log (n : ℝ)) := by rw [one_mul]
        _ < (θ * Real.sqrt (Real.log (n : ℝ))) * Real.sqrt (Real.log (n : ℝ)) :=
          mul_lt_mul_of_pos_right hr' (Real.sqrt_pos.mpr hlog)
        _ = _ := by rw [mul_assoc, Real.mul_self_sqrt hlog.le, mul_comm]
    refine ⟨rawTime n k, ?_⟩
    rw [rawOrbit_rawTime_eq_orbit]
    apply hlanding.trans_lt
    rw [show (1 - 1/2 : ℝ) = 1/2 by norm_num, ← Real.sqrt_eq_rpow,
      Real.rpow_def_of_pos hn0, Real.exp_lt_exp]
    exact hb
  exact density_transfer hDense good

theorem target_bound : B22CollatzKorecExponent07925Bound (1 / 1000000) :=
  collatz_natural_density_every_positive (by norm_num)

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
