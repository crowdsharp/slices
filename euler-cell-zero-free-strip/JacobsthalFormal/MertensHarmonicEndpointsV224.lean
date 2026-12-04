import JacobsthalFormal.MertensInfiniteCorrectionV224
import Mathlib.Topology.Order.DenselyOrdered

/-!
Strict-cutoff prime harmonic sums as left limits of the existing inclusive
sum. This is an endpoint theorem, independent of any prime-distribution bound.
Analytic inequalities are transferred only when explicitly supplied.
-/
set_option autoImplicit false
namespace JacobsthalFormal
open scoped BigOperators Topology
open Filter Set
noncomputable section

/-- The strict error with an arbitrary constant, so it can use the existing
harmonic interfaces without changing the chosen constant. -/
def supportPrimeErrorBelow (B u : ℝ) : ℝ :=
  mertensPrimeHarmonicBelow u - (Real.log (Real.log u) + B)

theorem supportPrimeErrorBelow_mertens (u : ℝ) :
    supportPrimeErrorBelow mertensPrimeConstant u = mertensPrimeErrorBelow u := rfl

/-- Exact integer endpoint relation on the final cell before u. -/
theorem mertens_floor_succ_eq_ceil_on_left {u t : ℝ} (hu : 0 < u)
    (ht : ((⌈u⌉₊ - 1 : ℕ) : ℝ) ≤ t) (htu : t < u) :
    ⌊t⌋₊ + 1 = ⌈u⌉₊ := by
  have hN : 0 < ⌈u⌉₊ := Nat.lt_ceil.mpr (by simpa using hu)
  have ht0 : 0 ≤ t := (Nat.cast_nonneg _).trans ht
  have hlo : ⌈u⌉₊ - 1 ≤ ⌊t⌋₊ := (Nat.le_floor_iff ht0).mpr ht
  have hhi : ⌊t⌋₊ < ⌈u⌉₊ := (Nat.floor_lt ht0).mpr (htu.trans_le (Nat.le_ceil u))
  omega

/-- On the last integer cell before u, the inclusive harmonic sum is exactly
the sum over primes strictly below u. The cell excludes u itself. -/
theorem supportPrimeHarmonic_eq_below_on_left {u t : ℝ} (hu : 0 < u)
    (ht : ((⌈u⌉₊ - 1 : ℕ) : ℝ) ≤ t) (htu : t < u) :
    supportPrimeHarmonic t = mertensPrimeHarmonicBelow u := by
  rw [← mertensPrimeHarmonicPrefix_floor, mertens_floor_succ_eq_ceil_on_left hu ht htu]
  rfl

/-- The left limit retains the strict cutoff even when u is prime. -/
theorem supportPrimeHarmonic_tendsto_left {u : ℝ} (hu : 0 < u) :
    Tendsto supportPrimeHarmonic (nhdsWithin u (Iio u)) (𝓝 (mertensPrimeHarmonicBelow u)) := by
  have hN : 0 < ⌈u⌉₊ := Nat.lt_ceil.mpr (by simpa using hu)
  have hm : ((⌈u⌉₊ - 1 : ℕ) : ℝ) < u := Nat.lt_ceil.mp (by omega)
  apply tendsto_const_nhds.congr'
  filter_upwards [Ioo_mem_nhdsLT hm] with t ht
  exact (supportPrimeHarmonic_eq_below_on_left hu ht.1.le ht.2).symm

theorem supportPrimeError_tendsto_left {B u : ℝ} (hu : 1 < u) :
    Tendsto (supportPrimeError B) (nhdsWithin u (Iio u)) (𝓝 (supportPrimeErrorBelow B u)) := by
  have hlog : ContinuousAt (fun t : ℝ => Real.log (Real.log t) + B) u :=
    ((Real.continuousAt_log (by linarith)).log (Real.log_pos hu).ne').add_const B
  exact (supportPrimeHarmonic_tendsto_left (by linarith)).sub
    (hlog.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio u)))

/-- Any continuous lower envelope survives passage to the strict endpoint.
The hypothesis concerns a genuine left neighborhood, not just the value at u. -/
theorem supportPrimeErrorBelow_lower_of_left {B a u : ℝ} {f : ℝ → ℝ}
    (hu : 1 < u) (hau : a < u) (hf : ContinuousAt f u)
    (h : ∀ t ∈ Ioo a u, f t ≤ supportPrimeError B t) :
    f u ≤ supportPrimeErrorBelow B u := by
  apply le_of_tendsto_of_tendsto (hf.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio u)))
    (supportPrimeError_tendsto_left hu)
  filter_upwards [Ioo_mem_nhdsLT hau] with t ht using h t ht

theorem supportPrimeErrorBelow_upper_of_left {B a u : ℝ} {f : ℝ → ℝ}
    (hu : 1 < u) (hau : a < u) (hf : ContinuousAt f u)
    (h : ∀ t ∈ Ioo a u, supportPrimeError B t ≤ f t) :
    supportPrimeErrorBelow B u ≤ f u := by
  apply le_of_tendsto_of_tendsto (supportPrimeError_tendsto_left hu)
    (hf.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio u)))
  filter_upwards [Ioo_mem_nhdsLT hau] with t ht using h t ht

/-- A constant lower bound transfers without paying a spurious 1/u term. -/
theorem supportPrimeErrorBelow_lower_constant {B a u δ : ℝ}
    (hu : 1 < u) (hau : a < u)
    (h : ∀ t ∈ Ioo a u, -δ ≤ supportPrimeError B t) :
    -δ ≤ supportPrimeErrorBelow B u :=
  supportPrimeErrorBelow_lower_of_left hu hau continuousAt_const h

/-- The variable error a/log(u) used in the Mertens ladder transfers with
its exact value at u, rather than a fixed larger neighborhood budget. -/
theorem supportPrimeErrorBelow_lower_div_log {B a u A : ℝ}
    (hu : 1 < u) (hau : a < u)
    (h : ∀ t ∈ Ioo a u, -(A / Real.log t) ≤ supportPrimeError B t) :
    -(A / Real.log u) ≤ supportPrimeErrorBelow B u := by
  apply supportPrimeErrorBelow_lower_of_left hu hau _ h
  exact (continuousAt_const.div (Real.continuousAt_log (by linarith))
    (Real.log_pos hu).ne').neg

/-- The strict sum never exceeds the inclusive sum at the same cutoff. -/
theorem mertensPrimeHarmonicBelow_le_inclusive (u : ℝ) :
    mertensPrimeHarmonicBelow u ≤ supportPrimeHarmonic u := by
  rw [← mertensPrimeHarmonicPrefix_floor]
  unfold mertensPrimeHarmonicBelow mertensPrimeHarmonicPrefix
  apply Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (Nat.ceil_le_floor_add_one u))
  intro p _ _
  unfold supportPrimeReciprocal
  split_ifs <;> positivity

/-- An upper bound may be read directly at u; no continuity of its envelope
is needed, including at the eta-plus breakpoint 286. -/
theorem supportPrimeErrorBelow_le_inclusive (B u : ℝ) :
    supportPrimeErrorBelow B u ≤ supportPrimeError B u := by
  exact sub_le_sub_right (mertensPrimeHarmonicBelow_le_inclusive u) _

/-- Euler factors are at least one, so prefix products are monotone. -/
theorem mertensPrimeEulerPrefix_mono : Monotone mertensPrimeEulerPrefix := by
  apply monotone_nat_of_le_succ
  intro p
  have hf : (1 : ℝ) ≤ (if p.Prime then (1 - 1 / (p : ℝ))⁻¹ else 1) := by
    split_ifs with hp
    · have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
      have hx : 1 / (p : ℝ) < 1 := (div_lt_one (by linarith)).mpr hp1
      exact (one_le_inv₀ (show 0 < 1 - 1 / (p : ℝ) by linarith)).mpr
        (by
          have h : 0 ≤ 1 / (p : ℝ) := by positivity
          linarith)
    · exact le_rfl
  have h := mul_le_mul_of_nonneg_left hf (mertensPrimeEulerPrefix_pos p).le
  simpa only [mertensPrimeEulerPrefix, Finset.prod_range_succ, mul_one] using h

/-- An inclusive Euler-product upper estimate is also a strict-cutoff upper
estimate at the same real endpoint. -/
theorem mertensPrimeEulerBelow_le_inclusive (u : ℝ) :
    mertensPrimeEulerBelow u ≤ mertensPrimeEulerPrefix (⌊u⌋₊ + 1) :=
  mertensPrimeEulerPrefix_mono (Nat.ceil_le_floor_add_one u)

/-- The product has the same exact left-cell endpoint relation as the sum. -/
theorem mertensPrimeEulerPrefix_tendsto_left {u : ℝ} (hu : 0 < u) :
    Tendsto (fun t : ℝ => mertensPrimeEulerPrefix (⌊t⌋₊ + 1))
      (nhdsWithin u (Iio u)) (𝓝 (mertensPrimeEulerBelow u)) := by
  have hN : 0 < ⌈u⌉₊ := Nat.lt_ceil.mpr (by simpa using hu)
  have hm : ((⌈u⌉₊ - 1 : ℕ) : ℝ) < u := Nat.lt_ceil.mp (by omega)
  apply tendsto_const_nhds.congr'
  filter_upwards [Ioo_mem_nhdsLT hm] with t ht
  rw [mertens_floor_succ_eq_ceil_on_left hu ht.1.le ht.2]
  rfl

/-- Inclusive product lower bounds with continuous envelopes also pass to
the strict endpoint without including the prime at that endpoint. -/
theorem mertensPrimeEulerBelow_lower_of_left {a u : ℝ} {f : ℝ → ℝ}
    (hu : 0 < u) (hau : a < u) (hf : ContinuousAt f u)
    (h : ∀ t ∈ Ioo a u, f t ≤ mertensPrimeEulerPrefix (⌊t⌋₊ + 1)) :
    f u ≤ mertensPrimeEulerBelow u := by
  apply le_of_tendsto_of_tendsto
    (hf.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio u)))
    (mertensPrimeEulerPrefix_tendsto_left hu)
  filter_upwards [Ioo_mem_nhdsLT hau] with t ht using h t ht

end
end JacobsthalFormal
