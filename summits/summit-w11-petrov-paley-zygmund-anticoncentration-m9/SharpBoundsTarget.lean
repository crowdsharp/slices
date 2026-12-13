import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (JSON `summit_id`: `summit-w11-petrov-paley-zygmund-anticoncentration-m9`, single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under summits/summit-w11-petrov-paley-zygmund-anticoncentration-m9/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Classical ∀n Capstone Summit (`summit-w11-petrov-paley-zygmund-anticoncentration-m9`, `S-2058`):
    Shifted Paley–Zygmund All-n Half-Mean Anti-Concentration Theorem (Second Moment M₂ = 9).
    Proves the exact shifted Paley–Zygmund lower bound Pr[X > ½ 𝔼[X]] ≥ (1−½)²/(M₂−1+¼) = 1/33 for unit-mean random variables with 𝔼[X²] ≤ 9.
    Submit via `POST /api/summits/submit` or PR to `https://github.com/crowdsharp/slices` under `summits/summit-w11-petrov-paley-zygmund-anticoncentration-m9/`. -/
noncomputable def target_conjecture : Prop :=
  ∀ (n : ℕ) (w x : Fin n → ℝ),
    (∀ i : Fin n, 0 ≤ w i) →
    (∑ i : Fin n, w i) = 1 →
    (∑ i : Fin n, w i * x i) = 1 →
    (∑ i : Fin n, w i * (x i) ^ 2) ≤ (9 : ℝ) →
    ((1 : ℝ) / (33 : ℝ)) ≤ (∑ i ∈ Finset.univ.filter (fun i : Fin n => ((1 : ℝ) / 2) < x i), w i)

theorem target_theorem : target_conjecture := by
  intro n w x hw hsum hmean hsecond
  classical
  have hpoint (i : Fin n) :
      w i * (-4 * (x i)^2 + 136 * x i - 67) ≤
        w i * (if (1 : ℝ) / 2 < x i then 1089 else 0) := by
    apply mul_le_mul_of_nonneg_left _ (hw i)
    by_cases hi : (1 : ℝ) / 2 < x i
    · rw [ite_eq_left hi]
      nlinarith only [sq_nonneg (2 * x i - 34)]
    · rw [ite_eq_right hi]
      have hx : x i ≤ (1 : ℝ) / 2 := le_of_not_gt hi
      nlinarith only [hx, sq_nonneg (2*x i-1)]
  have hcoef : ∑ i : Fin n, w i * (-4 * (x i)^2 + 136 * x i - 67) =
      -4 * (∑ i : Fin n, w i * (x i)^2) +
      136 * (∑ i : Fin n, w i * x i) - 67 * (∑ i : Fin n, w i) := by
    calc
      _ = ∑ i : Fin n, (-4 * (w i * (x i)^2) + 136 * (w i * x i) - 67 * w i) :=
        Finset.sum_congr rfl (fun i _ => by ring)
      _ = _ := by
        rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum]
  have hmass : ∑ i : Fin n, w i * (if (1 : ℝ)/2 < x i then 1089 else 0) =
      1089 * (∑ i ∈ Finset.univ.filter (fun i : Fin n => (1 : ℝ)/2 < x i), w i) := by
    rw [Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    by_cases hi : (1 : ℝ)/2 < x i <;> simp [hi,mul_comm]
  have htot : (33 : ℝ) ≤ 1089 * (∑ i ∈ Finset.univ.filter (fun i : Fin n => (1 : ℝ)/2 < x i), w i) := by
    have h := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) => hpoint i)
    rw [hcoef,hmass,hmean,hsum] at h
    linarith only [h,hsecond]
  linarith only [htot]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_theorem
