import Mathlib.NumberTheory.LSeries.WeakPNT
import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

open Classical

namespace SharpBounds

/-- Lower density `c` of primes representable as a sum of two integer squares among all primes (`c = 1/2` sharp). -/
def target_pred (c : ℝ) : Prop :=
  0 < c ∧ c ≤ (1 / 2 : ℝ) ∧
  ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℕ, 10 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
    (c - ε) * (Nat.primeCounting X : ℝ) ≤
      (((Finset.Icc 1 X).filter (fun p => Nat.Prime p ∧ ∃ a b : ℕ, a ^ 2 + b ^ 2 = p)).card : ℝ)

end SharpBounds

namespace SharpBounds
open Filter Topology

theorem target_bound : target_pred ((1 : ℝ) / 2) := by
  classical
  let S : ℕ → Finset ℕ := fun X =>
    (Finset.Ioc 0 X).filter (fun p => p.Prime ∧ p ≡ 1 [MOD 4])
  have hAP : Tendsto
      (fun X : ℕ => ((S X).card : ℝ) * Real.log (X : ℝ) / (X : ℝ))
      atTop (𝓝 ((1 : ℝ) / 2)) := by
    have h := (Nat.tendsto_card_prime_modEq_mul_log_div_atTop
      (q := 4) (a := 1) (Nat.coprime_one_left 4)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    have htot : Nat.totient 4 = 2 := by decide
    simpa [S, Function.comp_def, htot, one_div] using h
  have hdenom : ∀ᶠ x : ℝ in atTop, x / Real.log x ≠ 0 := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    exact div_ne_zero (by positivity) (Real.log_pos hx).ne'
  have hprime := ((Asymptotics.isEquivalent_iff_tendsto_one hdenom).mp
    Nat.isEquivalent_primeCounting).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hP : Tendsto
      (fun X : ℕ => (Nat.primeCounting X : ℝ) * Real.log (X : ℝ) / (X : ℝ))
      atTop (𝓝 1) := by
    simpa [Function.comp_def, Pi.div_apply, div_div_eq_mul_div] using hprime
  refine ⟨by norm_num, le_rfl, ?_⟩
  intro ε hε
  have hlocal := (hP.const_mul ((1 : ℝ) / 2 - ε)).eventually_lt hAP (by linarith)
  obtain ⟨Y,hY⟩ := eventually_atTop.mp hlocal
  refine ⟨max 10 Y, le_max_left _ _, fun X hX => ?_⟩
  have hX₀ : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hX₁ : (1 : ℝ) < X := by exact_mod_cast (show 1 < X by omega)
  have hz : 0 < Real.log (X : ℝ) / (X : ℝ) := div_pos (Real.log_pos hX₁) hX₀
  have hc := hY X (le_trans (le_max_right _ _) hX)
  have hscaled : ((1 : ℝ) / 2 - ε) * (Nat.primeCounting X : ℝ) ≤ ((S X).card : ℝ) := by
    apply le_of_lt
    apply lt_of_mul_lt_mul_right _ hz.le
    simpa only [mul_div_assoc, mul_assoc] using hc
  refine hscaled.trans ((Nat.cast_le (α := ℝ)).2 (Finset.card_le_card ?_))
  intro p hp
  obtain ⟨hpI, hpP, hpM⟩ := Finset.mem_filter.mp hp
  have hI := Finset.mem_Ioc.mp hpI
  have hM : p % 4 = 1 := hpM
  letI : Fact p.Prime := ⟨hpP⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,hI.2⟩,
    hpP, Nat.Prime.sq_add_sq (by omega)⟩

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
