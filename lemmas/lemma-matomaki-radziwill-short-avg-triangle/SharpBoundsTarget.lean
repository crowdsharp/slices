import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Non-Mathlib Landmark Lemma — Short-Interval Average Triangle Envelope (|1/h ∑_{x<n≤x+h} f(n)| ≤ 1) (`lemma-matomaki-radziwill-short-avg-triangle`):
    Establishes the uniform L^∞ envelope for bounded multiplicative averages over every short interval (x, x + h]. -/
def lemma_matomaki_radziwill_short_avg_triangle_spec : Prop :=
  ∀ (f : ℕ → ℝ), (∀ n, |f n| ≤ 1) → ∀ x h : ℕ, 1 ≤ h →
    |∑ n ∈ Finset.Ioc x (x + h), f n| ≤ (h : ℝ)

theorem target_lemma : lemma_matomaki_radziwill_short_avg_triangle_spec := by
  intro f hf x h _
  have bound : |∑ n ∈ Finset.Ioc x (x + h), f n| ≤ (h : ℝ) := by
    calc
      _ ≤ ∑ n ∈ Finset.Ioc x (x+h), |f n| := Finset.abs_sum_le_sum_abs f _
      _ ≤ ∑ _n ∈ Finset.Ioc x (x+h), (1:ℝ) := Finset.sum_le_sum (fun n _ => hf n)
      _ = _ := by simp [nsmul_eq_mul]
  exact bound

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
