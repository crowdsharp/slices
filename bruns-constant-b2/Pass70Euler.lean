import TwinBrunSieve.TwinConstant
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Nat.Nth
import Pass70Prefix

namespace TwinBrunSieve.Certificate70
open Filter Topology
open scoped BigOperators

/-- The paper's C, with the factor at 2 equal to one. -/
noncomputable def eulerConstant : ℝ := 2 * ∏' p : Nat.Primes, prefixFactor p

theorem prime_product_multipliable : Multipliable (fun p : Nat.Primes => prefixFactor p) := by
  exact twinEulerFactor_hasProd.multipliable

theorem twinPrefix_tendsto : Tendsto twinPrefix atTop (𝓝 (eulerConstant/2)) := by
  have h : HasProd (fun p : Nat.Primes => prefixFactor p) (eulerConstant/2) := by
    convert prime_product_multipliable.hasProd using 1
    unfold eulerConstant
    ring
  have hg : HasProd (({p : ℕ | p.Prime} : Set ℕ).mulIndicator prefixFactor) (eulerConstant/2) :=
    hasProd_subtype_iff_mulIndicator.mp h
  have hs := hg.tendsto_prod_nat.comp (tendsto_add_atTop_nat 1)
  simpa only [twinPrefix, Function.comp_def, Set.mulIndicator_apply, Set.mem_setOf_eq] using hs

/-- All integers give a lower bound on a one-step prime Euler factor after n ≥ 2. -/
theorem scaled_prefix_step {n : ℕ} (hn : 2 ≤ n) :
    twinPrefix n * (1-1/(n:ℝ)) ≤ twinPrefix (n+1) * (1-1/((n:ℝ)+1)) := by
  rw [twinPrefix_step, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (twinPrefix_pos n).le
  have h : (2:ℝ) ≤ n := by exact_mod_cast hn
  have h0 : (0:ℝ) < n := by linarith
  have h1 : (0:ℝ) < (n:ℝ)+1 := by linarith
  split
  · rw [prefixFactor, if_neg (by omega : n+1 ≠ 2)]
    push_cast
    apply le_of_eq
    rw [show (n:ℝ)+1-1 = n by ring]
    field_simp [h0.ne', h1.ne']
    <;> ring
  · rw [one_mul]
    linarith only [one_div_le_one_div_of_le h0 (show (n:ℝ) ≤ n+1 by linarith)]

theorem finite_prefix_enclosure {N : ℕ} (hN : 2 ≤ N) :
    twinPrefix N * (1-1/(N:ℝ)) ≤ eulerConstant/2 ∧ eulerConstant/2 ≤ twinPrefix N := by
  constructor
  · have hlim : Tendsto (fun n : ℕ => twinPrefix n*(1-1/(n:ℝ))) atTop (𝓝 (eulerConstant/2)) := by
      have hzero : Tendsto (fun n : ℕ => 1/(n:ℝ)) atTop (𝓝 0) := by
        simpa only [one_div] using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0))
      simpa only [sub_zero,mul_one] using twinPrefix_tendsto.mul (tendsto_const_nhds.sub hzero : Tendsto (fun n : ℕ => 1-1/(n:ℝ)) atTop (𝓝 (1-0)))
    apply le_of_tendsto_of_tendsto' tendsto_const_nhds (hlim.comp (tendsto_add_atTop_nat N))
    intro k
    change twinPrefix N*(1-1/(N:ℝ)) ≤ twinPrefix (k+N)*(1-1/((k+N:ℕ):ℝ))
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_add]
      apply ih.trans
      simpa only [Nat.cast_succ] using scaled_prefix_step (n:=k+N) (by omega)
  · apply le_of_tendsto_of_tendsto twinPrefix_tendsto tendsto_const_nhds
    exact (eventually_ge_atTop N).mono fun n hn => twinPrefix_antitone hn

end TwinBrunSieve.Certificate70
