module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/je/b58-jensen-shannon-upper/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Jensen–Shannon Divergence Ceiling:
    `JSD(P ‖ Q) = (1/2) D_KL(P ‖ M) + (1/2) D_KL(Q ‖ M) ≤ C` (exact `C = log 2`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ (n : ℕ) (p q : Fin n → ℝ),
    (∀ i, 0 < p i) → (∀ i, 0 < q i) →
    (∑ i : Fin n, p i) = 1 → (∑ i : Fin n, q i) = 1 →
    let m := fun i : Fin n => (p i + q i) / 2
    ((∑ i : Fin n, p i * Real.log (p i / m i)) + (∑ i : Fin n, q i * Real.log (q i / m i))) / 2 ≤ C

theorem target_bound : target_pred (173287 / 250000) := by
  unfold target_pred
  intro n p q hp hq hp1 hq1
  dsimp only
  have hmono (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : Real.log (a / ((a+b)/2)) ≤ Real.log 2 := by
    apply Real.log_le_log (div_pos ha (by positivity))
    exact (div_le_iff₀ (by positivity)).mpr (by linarith only [hb])
  have H (a b : Fin n → ℝ) (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
      (hs : (∑ i, a i) = 1) :
      (∑ i, a i * Real.log (a i / ((a i+b i)/2))) ≤ Real.log 2 := by
    calc
      _ ≤ ∑ i, a i * Real.log 2 := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (hmono _ _ (ha i) (hb i)) (ha i).le
      _ = _ := by rw [← Finset.sum_mul, hs, one_mul]
  have hq' := H q p hq hp hq1
  simp only [add_comm (q _) (p _)] at hq'
  linarith only [H p q hp hq hp1, hq', Real.log_two_lt_d9]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
