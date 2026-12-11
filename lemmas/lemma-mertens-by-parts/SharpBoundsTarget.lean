/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/lemma-mertens-by-parts/ -/

import Mathlib.NumberTheory.AbelSummation
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace CrowdSharp.Lemmas

noncomputable def mertensTheta (x : ℝ) : ℝ :=
  ∑ p ∈ (Finset.Icc 1 (Nat.floor x)).filter Nat.Prime, Real.log (p : ℝ)

def mertens_by_parts_spec : Prop :=
  ∀ x : ℝ, 2 ≤ x →
    (∑ p ∈ (Finset.Icc 1 (Nat.floor x)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) =
      mertensTheta x / (x * Real.log x) +
      ∫ t in Set.Icc (2 : ℝ) x, mertensTheta t * (Real.log t + 1) / (t ^ 2 * (Real.log t) ^ 2)

open MeasureTheory

theorem target_lemma : mertens_by_parts_spec := by
  intro x hx
  let f (t : ℝ) : ℝ := (t * Real.log t)⁻¹
  let c (n : ℕ) : ℝ := if n.Prime then Real.log n else 0
  have hc₀ : c 0 = 0 := by simp [c]
  have hc₁ : c 1 = 0 := by simp [c]
  have hpos (t : ℝ) (ht : 2 ≤ t) : 0 < Real.log t :=
    Real.log_pos (by linarith)
  have hd (t : ℝ) (ht : 2 ≤ t) :
      HasDerivAt f (-(Real.log t + 1) / (t^2 * (Real.log t)^2)) t := by
    have ht0 : 0 < t := by linarith
    have hlt := hpos t ht
    have h := ((hasDerivAt_id t).mul (Real.hasDerivAt_log ht0.ne')).inv (mul_pos ht0 hlt).ne'
    convert h using 1
    · rfl
    · simp only [Pi.mul_apply, id_eq, one_mul, mul_inv_cancel₀ ht0.ne', mul_pow]
  have hint : IntegrableOn (deriv f) (Set.Icc 2 x) := by
    have ht : ContinuousOn Real.log (Set.Icc (2 : ℝ) x) :=
      Real.continuousOn_log.mono (fun t ht => by have := ht.1; simpa using (show t ≠ 0 by linarith))
    have hd' : ContinuousOn (fun t : ℝ => -(Real.log t + 1) / (t^2 * (Real.log t)^2)) (Set.Icc 2 x) :=
      (ht.add continuousOn_const).neg.div ((continuous_id.continuousOn.pow 2).mul (ht.pow 2)) (fun t ht =>
        mul_ne_zero (pow_ne_zero _ (by have := ht.1; linarith)) (pow_ne_zero _ (hpos t ht.1).ne'))
    exact (hd'.congr (fun t ht => (hd t ht.1).deriv)).integrableOn_compact isCompact_Icc
  have hsum := sum_mul_eq_sub_integral_mul₁ c hc₀ hc₁ x (fun t ht => (hd t ht.1).differentiableAt) hint
  have hsplit (t : ℝ) : (∑ n ∈ Finset.Icc 0 (Nat.floor t), c n) = mertensTheta t := by
    rw [Finset.Icc_eq_cons_Ioc (Nat.zero_le _), Finset.sum_cons, hc₀, zero_add,
      ← Finset.Icc_add_one_left_eq_Ioc, zero_add]
    unfold mertensTheta
    rw [Finset.sum_filter]
  have hleft : (∑ n ∈ Finset.Icc 0 (Nat.floor x), f n * c n) =
      ∑ p ∈ (Finset.Icc 1 (Nat.floor x)).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
    rw [Finset.Icc_eq_cons_Ioc (Nat.zero_le _), Finset.sum_cons, hc₀, mul_zero, zero_add,
      ← Finset.Icc_add_one_left_eq_Ioc, zero_add, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro n hn
    by_cases hp : n.Prime
    · have hpn : (2 : ℝ) ≤ n := by exact_mod_cast hp.two_le
      simp only [c, if_pos hp, f]
      have hpn0 : (n : ℝ) ≠ 0 := by linarith
      have hlog := (hpos n hpn).ne'
      field_simp
    · simp [c, hp]
  have heq : (∫ t in Set.Ioc (2 : ℝ) x, deriv f t * (∑ n ∈ Finset.Icc 0 (Nat.floor t), c n)) =
      -(∫ t in Set.Icc (2 : ℝ) x, mertensTheta t * (Real.log t + 1) / (t ^ 2 * (Real.log t) ^ 2)) := by
    rw [integral_Icc_eq_integral_Ioc, ← integral_neg]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    dsimp only
    rw [(hd t ht.1.le).deriv, hsplit]
    ring
  rw [hleft, hsplit, heq] at hsum
  simpa only [f, sub_neg_eq_add, div_eq_mul_inv, mul_comm] using hsum

#print axioms target_lemma

end CrowdSharp.Lemmas
