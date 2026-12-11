module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ca/b50-cantelli-one-sided-k3/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Cantelli's One-Sided Inequality at `t = 3 σ`:
    for any finite zero-mean distribution with variance `σ² > 0`, `P(X ≥ 3 σ) ≤ C` (sharp `1 / (1 + 9)`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ (n : ℕ) (x p : Fin n → ℝ) (σ : ℝ),
    0 < σ → (∀ i, 0 ≤ p i) → (∑ i : Fin n, p i) = 1 →
    (∑ i : Fin n, p i * x i) = 0 →
    (∑ i : Fin n, p i * (x i) ^ 2) = σ ^ 2 →
    (∑ i : Fin n, if (3 : ℝ) * σ ≤ x i then p i else 0) ≤ C

theorem target_bound : target_pred (1 / 10) := by
  unfold target_pred
  intro n x p s hs hp hm he hv
  let P := ∑ i : Fin n, if (3:ℝ)*s ≤ x i then p i else 0
  let c := s/3
  let U := ((3:ℝ)*s+c)^2
  have hc : 0 ≤ c := by positivity
  have hpos : 0 ≤ (3:ℝ)*s+c := by positivity
  have hpoint (i) : (if (3:ℝ)*s ≤ x i then p i else 0)*U ≤ p i*(x i+c)^2 := by
    split
    · apply mul_le_mul_of_nonneg_left _ (hp i)
      apply pow_le_pow_left₀ hpos
      linarith
    · rw [zero_mul]
      exact mul_nonneg (hp i) (sq_nonneg _)
  have hb := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hpoint i)
  rw [← Finset.sum_mul] at hb
  change P*U ≤ ∑ i : Fin n, p i*(x i+c)^2 at hb
  have hh : (∑ i : Fin n, p i*(x i+c)^2) = s^2+c^2 := by
    calc
      _ = ∑ i : Fin n, (p i*(x i)^2 + (2*c)*(p i*x i)+c^2*p i) :=
        Finset.sum_congr rfl (fun i _ => by ring)
      _ = _ := by rw [Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,hv,he,hm]; ring
  rw [hh] at hb
  change P ≤ _
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hs)
  dsimp only [U,c] at hb
  nlinarith only [hb]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
