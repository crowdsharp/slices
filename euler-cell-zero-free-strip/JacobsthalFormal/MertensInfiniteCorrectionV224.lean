import JacobsthalFormal.SupportPrimeHarmonicV215
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Analysis.Calculus.MeanValue

/-!
The infinite Euler-product correction used in the unbounded Mertens argument.
No prime-harmonic error estimate, prime-distribution theorem, or finite cutoff
certificate is assumed. The constant defined below is specified by its convergent
series; no asymptotic characterization of the prime harmonic sum is asserted.
-/
set_option autoImplicit false
namespace JacobsthalFormal
open scoped BigOperators
open Filter Set
noncomputable section

-- This elementary calculus proof is kept local to avoid importing the older
-- finite-certificate dependency chain through SieveLogRemainderV28.
private theorem log_factor_quadratic {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    -Real.log (1-x)-x ≤ x^2/(2*(1-x)) := by
  let f : ℝ → ℝ := fun t => t+t^2/(2*(1-t))+Real.log (1-t)
  have hc : ContinuousOn f (Icc 0 x) := by
    apply ContinuousOn.add
    · exact continuousOn_id.add ((continuousOn_id.pow 2).div
        (continuousOn_const.mul (continuousOn_const.sub continuousOn_id))
        (fun t ht => by have htx := ht.2; change t ≤ x at htx; change 2 * (1 - t) ≠ 0; nlinarith))
    · exact (continuousOn_const.sub continuousOn_id).log (fun t ht => by change 1 - t ≠ 0; have htx := ht.2; linarith)
  have hm : MonotoneOn f (Icc 0 x) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 x) hc
      (f' := fun t => t^2/(2*(1-t)^2))
    · intro t ht
      have ht' : t ∈ Icc 0 x := interior_subset ht
      have hn : 1-t ≠ 0 := by linarith [ht'.2]
      have hd := ((hasDerivAt_id t).add (((hasDerivAt_id t).pow 2).div
        (((hasDerivAt_id t).const_sub 1).const_mul 2) (mul_ne_zero (by norm_num) hn))).add
        (((hasDerivAt_id t).const_sub 1).log hn)
      convert hd.hasDerivWithinAt using 1
      · funext z
        rfl
      · simp only [id_eq, Pi.pow_apply]
        field_simp [hn] <;> ring
    · intro t _
      exact div_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (sq_nonneg _))
  have h := hm (show (0:ℝ) ∈ Icc 0 x from ⟨le_rfl,hx0⟩)
    (show x ∈ Icc 0 x from ⟨hx0,le_rfl⟩) hx0
  dsimp [f] at h
  norm_num at h
  linarith


/-- The difference between a logarithmic Euler factor and its linear term,
extended by zero at nonprimes. -/
def mertensPrimeCorrection (p : ℕ) : ℝ :=
  if p.Prime then -Real.log (1 - 1 / (p : ℝ)) - 1 / (p : ℝ) else 0

theorem mertensPrimeCorrection_nonneg (p : ℕ) : 0 ≤ mertensPrimeCorrection p := by
  unfold mertensPrimeCorrection
  split_ifs with hp
  · have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    have hx : 1 / (p : ℝ) < 1 := (div_lt_one (by linarith)).mpr hp1
    have h := Real.log_le_sub_one_of_pos (show 0 < 1 - 1 / (p : ℝ) by linarith)
    linarith
  · exact le_rfl

/-- A summable majorant, valid at every integer at least two. -/
theorem mertensPrimeCorrection_le_telescoping {p : ℕ} (hp : 2 ≤ p) :
    mertensPrimeCorrection p ≤ 1 / (2 * ((p : ℝ) - 1)) - 1 / (2 * (p : ℝ)) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : (p : ℝ) ≠ 0 := by linarith
  have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
  have hx : 1 / (p : ℝ) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have he : (1 / (p : ℝ))^2 / (2 * (1 - 1 / (p : ℝ))) =
      1 / (2 * ((p : ℝ) - 1)) - 1 / (2 * (p : ℝ)) := by
    field_simp
    ring
  unfold mertensPrimeCorrection
  split_ifs
  · rw [← he]
    exact log_factor_quadratic (by positivity) hx
  · rw [← he]
    exact div_nonneg (sq_nonneg _) (by linarith)

/-- Every finite tail has an endpoint-sensitive telescoping bound. -/
theorem mertensPrimeCorrection_sum_tail {N : ℕ} (hN : 2 ≤ N) (k : ℕ) :
    (∑ j ∈ Finset.range k, mertensPrimeCorrection (j + N)) ≤
      1 / (2 * ((N : ℝ) - 1)) - 1 / (2 * ((k + N : ℕ) - 1 : ℝ)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hb := mertensPrimeCorrection_le_telescoping (show 2 ≤ k + N by omega)
    have he : (((k + 1 + N : ℕ) : ℝ) - 1) = (k + N : ℕ) := by push_cast; ring
    rw [he]
    linarith

/-- The correction series converges by a uniform bound on its nonnegative
partial sums; no analytic information about prime density is needed. -/
theorem mertensPrimeCorrection_summable : Summable mertensPrimeCorrection := by
  have ht : Summable (fun j : ℕ => mertensPrimeCorrection (j + 2)) := by
    apply summable_of_sum_range_le (fun j => mertensPrimeCorrection_nonneg (j + 2))
      (c := (1 / 2 : ℝ))
    intro k
    have h := mertensPrimeCorrection_sum_tail (by omega : 2 ≤ 2) k
    have hk : (1 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ k + 2 by omega)
    have hn : 0 ≤ 1 / (2 * ((k + 2 : ℕ) - 1 : ℝ)) :=
      div_nonneg (by norm_num) (by linarith)
    have hb := h.trans (sub_le_self _ hn)
    norm_num at hb
    exact hb
  exact (summable_nat_add_iff 2).mp ht

/-- Explicit infinite tail bound, uniform in every integer cutoff. -/
theorem mertensPrimeCorrection_tsum_tail {N : ℕ} (hN : 2 ≤ N) :
    0 ≤ (∑' j : ℕ, mertensPrimeCorrection (j + N)) ∧
    (∑' j : ℕ, mertensPrimeCorrection (j + N)) ≤ 1 / (2 * ((N : ℝ) - 1)) := by
  refine ⟨tsum_nonneg (fun j => mertensPrimeCorrection_nonneg (j + N)), ?_⟩
  apply Real.tsum_le_of_sum_range_le (fun j => mertensPrimeCorrection_nonneg (j + N))
  intro k
  have h := mertensPrimeCorrection_sum_tail hN k
  have hpos : 0 ≤ 1 / (2 * ((k + N : ℕ) - 1 : ℝ)) := by
    have hn : (1 : ℝ) ≤ ((k + N : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ k + N by omega)
    exact div_nonneg (by norm_num) (by linarith)
  linarith

/-- The prime Mertens constant specified by the convergent correction series.
Identifying it with a prime-harmonic limit is a separate analytic theorem. -/
def mertensPrimeConstant : ℝ :=
  Real.eulerMascheroniConstant - ∑' p : ℕ, mertensPrimeCorrection p

/-- Actual Euler product over all primes less than the integer endpoint. -/
def mertensPrimeEulerPrefix (N : ℕ) : ℝ :=
  ∏ p ∈ Finset.range N, if p.Prime then (1 - 1 / (p : ℝ))⁻¹ else 1

def mertensPrimeHarmonicPrefix (N : ℕ) : ℝ :=
  ∑ p ∈ Finset.range N, supportPrimeReciprocal p

def mertensPrimeCorrectionTail (N : ℕ) : ℝ :=
  ∑' j : ℕ, mertensPrimeCorrection (j + N)

private theorem euler_factor_pos (p : ℕ) :
    0 < (if p.Prime then (1 - 1 / (p : ℝ))⁻¹ else 1) := by
  split_ifs with hp
  · have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    apply inv_pos.mpr
    have h := (div_lt_one (show 0 < (p : ℝ) by linarith)).mpr hp1
    linarith
  · norm_num

theorem mertensPrimeEulerPrefix_pos (N : ℕ) : 0 < mertensPrimeEulerPrefix N := by
  exact Finset.prod_pos (fun p _ => euler_factor_pos p)

/-- Exact finite product identity before taking the infinite correction. -/
theorem mertensPrimeEulerPrefix_log (N : ℕ) :
    Real.log (mertensPrimeEulerPrefix N) = mertensPrimeHarmonicPrefix N +
      ∑ p ∈ Finset.range N, mertensPrimeCorrection p := by
  unfold mertensPrimeEulerPrefix mertensPrimeHarmonicPrefix
  rw [Real.log_prod (fun p _ => (euler_factor_pos p).ne'), ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  unfold supportPrimeReciprocal mertensPrimeCorrection
  split_ifs <;> simp [Real.log_inv]

/-- The convergent series gives an exact identity, not an assumed asymptotic
formula or a numerical approximation to the Mertens constant. -/
theorem mertensPrimeEulerPrefix_log_exact (N : ℕ) :
    Real.log (mertensPrimeEulerPrefix N) = mertensPrimeHarmonicPrefix N +
      Real.eulerMascheroniConstant - mertensPrimeConstant - mertensPrimeCorrectionTail N := by
  have h := mertensPrimeCorrection_summable.sum_add_tsum_nat_add N
  rw [mertensPrimeEulerPrefix_log]
  dsimp [mertensPrimeConstant, mertensPrimeCorrectionTail]
  linarith

/-- Strict real cutoff, including at prime endpoints. -/
def mertensPrimeEulerBelow (u : ℝ) : ℝ := mertensPrimeEulerPrefix ⌈u⌉₊
def mertensPrimeHarmonicBelow (u : ℝ) : ℝ := mertensPrimeHarmonicPrefix ⌈u⌉₊
def mertensPrimeErrorBelow (u : ℝ) : ℝ :=
  mertensPrimeHarmonicBelow u - (Real.log (Real.log u) + mertensPrimeConstant)

/-- Endpoint semantics: this product includes precisely the primes p < u. -/
theorem mertensPrimeEulerBelow_eq (u : ℝ) :
    mertensPrimeEulerBelow u =
      ∏ p ∈ (Finset.range (Nat.ceil u + 1)).filter (fun p : ℕ => p.Prime ∧ (p : ℝ) < u),
        (1 - 1 / (p : ℝ))⁻¹ := by
  unfold mertensPrimeEulerBelow mertensPrimeEulerPrefix
  rw [Finset.prod_filter, Finset.prod_range_succ]
  have hceil : ¬ ((⌈u⌉₊ : ℕ) : ℝ) < u := not_lt.mpr (Nat.le_ceil u)
  simp only [hceil, and_false, ite_false, mul_one]
  apply Finset.prod_congr rfl
  intro p hp
  have hp' : (p : ℝ) < u := Nat.lt_ceil.mp (Finset.mem_range.mp hp)
  simp only [hp', and_true]

/-- An explicit real tail estimate. It is stronger than the manuscript's
1 / (2 * (u - 2)) estimate and holds uniformly for u ≥ 2. -/
theorem mertensPrimeCorrectionTail_real {u : ℝ} (hu : 2 ≤ u) :
    0 ≤ mertensPrimeCorrectionTail ⌈u⌉₊ ∧
    mertensPrimeCorrectionTail ⌈u⌉₊ ≤ 1 / (2 * (u - 1)) := by
  have hc : u ≤ (⌈u⌉₊ : ℝ) := Nat.le_ceil u
  have hN : 2 ≤ ⌈u⌉₊ := by exact_mod_cast (hu.trans hc)
  have h := mertensPrimeCorrection_tsum_tail hN
  refine ⟨h.1, h.2.trans ?_⟩
  exact one_div_le_one_div_of_le (by linarith) (by linarith)

/-- The exact connection between the two analytic error terms at a strict
cutoff. The correction is nonnegative and has an unconditional tail bound. -/
theorem mertensPrime_error_identity (u : ℝ) :
    Real.log (mertensPrimeEulerBelow u) - (Real.log (Real.log u) +
      Real.eulerMascheroniConstant) = mertensPrimeErrorBelow u -
        mertensPrimeCorrectionTail ⌈u⌉₊ := by
  unfold mertensPrimeEulerBelow mertensPrimeErrorBelow mertensPrimeHarmonicBelow
  rw [mertensPrimeEulerPrefix_log_exact]
  ring

/-- Transfers a reciprocal-prime lower estimate to the Euler product, with
its precise, now-proved correction cost. The harmonic estimate remains explicit. -/
theorem mertensPrime_log_lower_of_harmonic {u ε : ℝ} (hu : 2 ≤ u)
    (hH : -ε ≤ mertensPrimeErrorBelow u) :
    Real.log (Real.log u) + Real.eulerMascheroniConstant - ε - 1 / (2 * (u - 1)) ≤
      Real.log (mertensPrimeEulerBelow u) := by
  have h := mertensPrime_error_identity u
  have ht := (mertensPrimeCorrectionTail_real hu).2
  linarith

/-- The upper transfer does not pay a correction cost. -/
theorem mertensPrime_log_upper_of_harmonic {u ε : ℝ} (hu : 2 ≤ u)
    (hH : mertensPrimeErrorBelow u ≤ ε) :
    Real.log (mertensPrimeEulerBelow u) ≤
      Real.log (Real.log u) + Real.eulerMascheroniConstant + ε := by
  have h := mertensPrime_error_identity u
  have ht := (mertensPrimeCorrectionTail_real hu).1
  linarith

/-- In particular, the strict inequality used by the manuscript holds at
every real cutoff greater than two, without an asymptotic prime hypothesis. -/
theorem mertensPrimeCorrectionTail_manuscript {u : ℝ} (hu : 2 < u) :
    mertensPrimeCorrectionTail ⌈u⌉₊ < 1 / (2 * (u - 2)) := by
  exact (mertensPrimeCorrectionTail_real hu.le).2.trans_lt
    (one_div_lt_one_div_of_lt (by linarith) (by linarith))

/-- Compatibility with the existing inclusive prime harmonic sum. -/
theorem mertensPrimeHarmonicPrefix_floor (u : ℝ) :
    mertensPrimeHarmonicPrefix (⌊u⌋₊ + 1) = supportPrimeHarmonic u := by
  unfold mertensPrimeHarmonicPrefix supportPrimeHarmonic supportCumulative
  congr 1
  ext p
  simp only [Finset.mem_range, Finset.mem_Icc]
  omega

/-- Compatibility with the existing prime-harmonic error interface. The
product here is inclusive, matching supportPrimeError exactly. -/
theorem mertensPrime_error_identity_inclusive (u : ℝ) :
    Real.log (mertensPrimeEulerPrefix (⌊u⌋₊ + 1)) -
      (Real.log (Real.log u) + Real.eulerMascheroniConstant) =
      supportPrimeError mertensPrimeConstant u - mertensPrimeCorrectionTail (⌊u⌋₊ + 1) := by
  rw [mertensPrimeEulerPrefix_log_exact, mertensPrimeHarmonicPrefix_floor]
  unfold supportPrimeError
  ring

/-- Multiplicative form needed by the unbounded Mertens ladder. -/
theorem mertensPrime_euler_lower_of_harmonic {u ε : ℝ} (hu : 2 ≤ u)
    (hH : -ε ≤ mertensPrimeErrorBelow u) :
    Real.exp Real.eulerMascheroniConstant * Real.log u *
      Real.exp (-(ε + 1 / (2 * (u - 1)))) ≤ mertensPrimeEulerBelow u := by
  have h := Real.exp_le_exp.mpr (mertensPrime_log_lower_of_harmonic hu hH)
  have hu1 : 1 < u := by linarith
  have he : Real.log (Real.log u) + Real.eulerMascheroniConstant - ε -
      1 / (2 * (u - 1)) = Real.eulerMascheroniConstant + Real.log (Real.log u) +
      (-(ε + 1 / (2 * (u - 1)))) := by ring
  rw [he, Real.exp_add, Real.exp_add, Real.exp_log (Real.log_pos hu1),
    Real.exp_log (show 0 < mertensPrimeEulerBelow u from mertensPrimeEulerPrefix_pos _)] at h
  exact h

theorem mertensPrime_euler_upper_of_harmonic {u ε : ℝ} (hu : 2 ≤ u)
    (hH : mertensPrimeErrorBelow u ≤ ε) :
    mertensPrimeEulerBelow u ≤
      Real.exp Real.eulerMascheroniConstant * Real.log u * Real.exp ε := by
  have h := Real.exp_le_exp.mpr (mertensPrime_log_upper_of_harmonic hu hH)
  have hu1 : 1 < u := by linarith
  rw [Real.exp_log (show 0 < mertensPrimeEulerBelow u from mertensPrimeEulerPrefix_pos _), Real.exp_add, Real.exp_add,
    Real.exp_log (Real.log_pos hu1)] at h
  simpa only [mul_comm (Real.log u)] using h

end
end JacobsthalFormal
