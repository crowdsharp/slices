import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Ring.RingNF

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w11_s0c_0298_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w11_s0c_0298_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w11-s0c-0298-hoffman-lovasz-moore-srg`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w11-s0c-0298-hoffman-lovasz-moore-srg/ (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w11-s0c-0298-hoffman-lovasz-moore-srg`) feeding `summit-hoffman-lovasz-moore-srg` (Hoffman Ratio, Lovász Theta, Paley & Moore Strongly Regular Graphs Summit):
    Bipartite Incidence Row-Square vs. Total-Weight Cauchy Bound (Row Scale 41, Offset 8) -/
def w11_s0c_0298_spec : Prop :=
  ∀ (r c : ℕ) (M : Fin r → Fin c → ℝ),
    (∑ i : Fin r, ∑ j : Fin c, ((41 : ℝ) * M i j + (8 : ℝ))) ^ 2 ≤
      (r : ℝ) * (c : ℝ) * (∑ i : Fin r, ∑ j : Fin c, ((41 : ℝ) * M i j + (8 : ℝ)) ^ 2)

private theorem cauchyAll (n : ℕ) (f : Fin n → ℝ) :
    (∑ i, f i)^2 ≤ (n:ℝ) * ∑ i, (f i)^2 := by
  have hh := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin n => (1:ℝ)) f
  simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] using hh

theorem target_lemma : w11_s0c_0298_spec := by
  intro r c M
  let x (i : Fin r) (j : Fin c) := (41:ℝ) * M i j + 8
  have hinner : (∑ i : Fin r, (∑ j : Fin c, x i j)^2) ≤
      (c:ℝ) * (∑ i : Fin r, ∑ j : Fin c, (x i j)^2) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _ => cauchyAll c (x i))
  calc
    _ ≤ (r:ℝ) * (∑ i : Fin r, (∑ j : Fin c, x i j)^2) :=
      cauchyAll r (fun i => ∑ j : Fin c, x i j)
    _ ≤ (r:ℝ) * ((c:ℝ) * (∑ i : Fin r, ∑ j : Fin c, (x i j)^2)) :=
      mul_le_mul_of_nonneg_left hinner (Nat.cast_nonneg r)
    _ = _ := by rw [← mul_assoc]

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
