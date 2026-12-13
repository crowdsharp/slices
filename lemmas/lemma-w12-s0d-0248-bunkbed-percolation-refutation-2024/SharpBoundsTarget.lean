/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w12_s0d_0248_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w12_s0d_0248_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w12-s0d-0248-bunkbed-percolation-refutation-2024`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w12-s0d-0248-bunkbed-percolation-refutation-2024/ (exclude .lake/) -/

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
/- @donor: finite-concordant-chebyshev | Chebyshev sum inequality on any finite set via pairwise concordance. -/
section CrowdSharpDonor

theorem concordant_chebyshev_sums {ι : Type*} (s : Finset ι) (a b : ι → ℝ)
    (h : ∀ i ∈ s, ∀ j ∈ s, 0 ≤ (a i - a j) * (b i - b j)) :
    (∑ i ∈ s, a i) * (∑ i ∈ s, b i) ≤ (s.card : ℝ) * (∑ i ∈ s, a i * b i) := by
  have expand (i j : ι) :
      (a i-a j)*(b i-b j) = (a i*b i + a j*b j) - (a i*b j + b i*a j) := by ring
  have he :
      (∑ i ∈ s, ∑ j ∈ s, (a i-a j)*(b i-b j)) =
        2 * ((s.card : ℝ) * (∑ i ∈ s, a i*b i) - (∑ i ∈ s, a i) * (∑ i ∈ s, b i)) := by
    simp only [expand, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  have hn : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (a i-a j)*(b i-b j) :=
    Finset.sum_nonneg fun i hi => Finset.sum_nonneg fun j hj => h i hi j hj
  rw [he] at hn
  linarith only [hn]

example {n : ℕ} (a : Fin n → ℝ) :
    (∑ i, a i)^2 ≤ (n : ℝ) * (∑ i, (a i)^2) := by
  simpa [pow_two] using concordant_chebyshev_sums Finset.univ a a
    (fun i _ j _ => mul_self_nonneg (a i - a j))

end CrowdSharpDonor
/- @end_donor -/

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w12-s0d-0248-bunkbed-percolation-refutation-2024`) feeding `summit-bunkbed-percolation-refutation-2024` (Gladkov–Pak–Zimin & Hollom Refutation of Kasteleyn's Bunkbed Conjecture (72-Vertex Percolation Counterexample)):
    Discrete Chebyshev Concordant-Ordering Sum Inequality (Precision Scale 3/8) -/
def w12_s0d_0248_spec : Prop :=
  ∀ (n : ℕ) (a b : Fin n → ℝ),
    (∀ i : Fin n, ∀ j : Fin n, 0 ≤ (a i - a j) * (b i - b j)) →
    ((3 : ℝ) / (8 : ℝ)) * ((∑ i : Fin n, a i) * (∑ i : Fin n, b i)) ≤
      ((3 : ℝ) / (8 : ℝ)) * ((n : ℝ) * (∑ i : Fin n, a i * b i))

theorem target_lemma : w12_s0d_0248_spec := by
  intro n a b h
  have hh := concordant_chebyshev_sums Finset.univ a b (fun i _ j _ => h i j)
  have hh' : (∑ i, a i) * (∑ i, b i) ≤ (n : ℝ) * ∑ i, a i * b i := by simpa using hh
  linarith only [hh']

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
