module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ki/b49-kissing-d2-exact-lower/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for the kissing number `τ_2 ≥ C`:
    existence of `M` unit vectors in `ℝ^2` (`C ≤ M`) with pairwise inner products `≤ 1/2`
    (equivalently pairwise Euclidean distance `≥ 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∃ (M : ℕ) (v : Fin M → Fin 2 → ℝ),
    C ≤ (M : ℝ) ∧
    (∀ i : Fin M, (∑ k : Fin 2, (v i k) ^ 2) = 1) ∧
    (∀ i j : Fin M, i ≠ j → (∑ k : Fin 2, v i k * v j k) ≤ (1 : ℝ) / 2)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem target_bound : target_pred (6) := by
  unfold target_pred
  let W : Fin 2 → ℕ := ![1, 3]
  let raw : Array ℕ := #[14, 10, 18, 8, 16, 6]
  let R (i : Fin 6) (k : Fin 2) : ℤ := (raw[i.val]! / 5 ^ k.val % 5 : ℕ) - (2 : ℤ)
  have hii : ∀ i : Fin 6, (∑ k : Fin 2, R i k * R i k * (W k : ℤ)) = 4 := by decide
  have hij : ∀ i j : Fin 6, i ≠ j →
      (∑ k : Fin 2, R i k * R j k * (W k : ℤ)) ≤ 2 := by
    intro i
    fin_cases i <;> decide
  let t := Real.sqrt 4
  have hs : t^2 = 4 := Real.sq_sqrt (by norm_num)
  let v (i : Fin 6) (k : Fin 2) : ℝ := (R i k : ℝ) * Real.sqrt (W k : ℝ) / t
  have dot (i j : Fin 6) :
      (∑ k : Fin 2, v i k * v j k) = (∑ k : Fin 2, (R i k : ℝ) * (R j k : ℝ) * (W k : ℝ))/4 := by
    simp only [div_eq_mul_inv, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    change v i k * v j k = ((R i k : ℝ) * (R j k : ℝ) * (W k : ℝ)) / 4
    dsimp only [v]
    rw [div_mul_div_comm,←pow_two t,hs]
    congr 1
    calc
      _ = (R i k : ℝ) * (R j k : ℝ) * (Real.sqrt (W k : ℝ))^2 := by ring
      _ = _ := by rw [Real.sq_sqrt (by positivity)]
  refine ⟨6,v,by norm_num,?_,?_⟩
  · intro i
    simp only [pow_two]
    rw [dot]
    have h : (∑ k : Fin 2, (R i k : ℝ) * (R i k : ℝ) * (W k : ℝ)) = 4 := by exact_mod_cast hii i
    rw [h]
    norm_num
  · intro i j h
    rw [dot]
    have h' : (∑ k : Fin 2, (R i k : ℝ) * (R j k : ℝ) * (W k : ℝ)) ≤ 2 := by exact_mod_cast hij i j h
    linarith only [h']

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
