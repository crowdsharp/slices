/- CrowdSharp V8.88.0 — Locked Parametric Transfer Bridge Specification
   Bridge:   bridge-markov-tv-to-pagerank-damping (markov-tv-nonexpansive-ceiling -> pagerank-damping-contraction-factor)
   Formula:  C_PageRank = (17 * u) / 20  (1 -> 17/20)
   Toolchain: leanprover/lean4:v4.36.0 (--trust=0, zero sorry)
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum.Ineq

open scoped Classical

namespace SharpBounds

/-- Locked transfer bridge predicate connecting `markov-tv-nonexpansive-ceiling` to `pagerank-damping-contraction-factor`. -/
def target_bound : Prop :=
  ∀ (u : ℝ),
    (∀ (n : ℕ) (P : Fin n → Fin n → ℝ) (μ ν : Fin n → ℝ),
      1 ≤ n →
      (∀ i j : Fin n, 0 ≤ P i j) →
      (∀ i : Fin n, ∑ j : Fin n, P i j = 1) →
      ((1 / 2 : ℝ) * ∑ j : Fin n, |(∑ i : Fin n, μ i * P i j) - (∑ i : Fin n, ν i * P i j)|) ≤
        u * ((1 / 2 : ℝ) * ∑ i : Fin n, |μ i - ν i|)) →
    (∀ (n : ℕ) (P : Fin n → Fin n → ℝ) (v p q : Fin n → ℝ),
      2 ≤ n →
      (∀ i j : Fin n, 0 ≤ P i j) →
      (∀ i : Fin n, ∑ j : Fin n, P i j = 1) →
      (∑ i : Fin n, p i = 1) → (∑ i : Fin n, q i = 1) →
      (∑ j : Fin n, |∑ i : Fin n, ((17 / 20 : ℝ) * P i j + (3 / 20 : ℝ) * v j) * (p i - q i)|) ≤
        ((17 * u) / 20) * (∑ i : Fin n, |p i - q i|))

theorem target_bridge : target_bound := by
  intro u hTV n P v p q hn hP hrow hp hq
  have hsum : ∑ i : Fin n, (p i - q i) = 0 := by
    rw [Finset.sum_sub_distrib,hp,hq,sub_self]
  have hdec (j : Fin n) :
      (∑ i : Fin n, ((17/20 : ℝ) * P i j + (3/20 : ℝ) * v j) * (p i - q i)) =
      (17/20 : ℝ) * ((∑ i : Fin n,p i * P i j) - (∑ i : Fin n,q i * P i j)) := by
    calc
      _ = ∑ i : Fin n, ((17/20 : ℝ) * (p i * P i j - q i * P i j) + ((3/20 : ℝ) * v j) * (p i - q i)) :=
        Finset.sum_congr rfl (fun i _ => by ring1)
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        Finset.sum_sub_distrib, hsum, mul_zero, add_zero]
  have hpos : (0 : ℝ) ≤ 17/20 := by norm_num
  simp only [hdec, abs_mul, abs_of_nonneg hpos, ← Finset.mul_sum]
  have h := hTV n P p q (by omega) hP hrow
  rw [mul_left_comm u] at h
  have h' := le_of_mul_le_mul_left h (by norm_num : (0 : ℝ) < 1/2)
  exact (mul_le_mul_of_nonneg_left h' hpos).trans_eq (by ring1)

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bridge
