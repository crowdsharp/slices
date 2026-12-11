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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ki/b49-kissing-d5-lower/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for the kissing number `τ_5 ≥ C`:
    existence of `M` unit vectors in `ℝ^5` (`C ≤ M`) with pairwise inner products `≤ 1/2`
    (equivalently pairwise Euclidean distance `≥ 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∃ (M : ℕ) (v : Fin M → Fin 5 → ℝ),
    C ≤ (M : ℝ) ∧
    (∀ i : Fin M, (∑ k : Fin 5, (v i k) ^ 2) = 1) ∧
    (∀ i j : Fin M, i ≠ j → (∑ k : Fin 5, v i k * v j k) ≤ (1 : ℝ) / 2)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem target_bound : target_pred (40) := by
  unfold target_pred
  let W : Fin 5 → ℕ := ![1, 1, 1, 1, 1]
  let raw : Array ℕ := #[1574, 1554, 1570, 1550, 1614, 1514, 1610, 1510, 1814, 1314, 1810, 1310, 2814, 314, 2810, 310, 1622, 1522, 1602, 1502, 1822, 1322, 1802, 1302, 2822, 322, 2802, 302, 1862, 1362, 1762, 1262, 2862, 362, 2762, 262, 3062, 562, 2562, 62]
  let R (i : Fin 40) (k : Fin 5) : ℤ := (raw[i.val]! / 5 ^ k.val % 5 : ℕ) - (2 : ℤ)
  have hii : ∀ i : Fin 40, (∑ k : Fin 5, R i k * R i k * (W k : ℤ)) = 8 := by decide
  have hij : ∀ i j : Fin 40, i ≠ j →
      (∑ k : Fin 5, R i k * R j k * (W k : ℤ)) ≤ 4 := by
    intro i
    fin_cases i <;> decide
  let t := Real.sqrt 8
  have hs : t^2 = 8 := Real.sq_sqrt (by norm_num)
  let v (i : Fin 40) (k : Fin 5) : ℝ := (R i k : ℝ) * Real.sqrt (W k : ℝ) / t
  have dot (i j : Fin 40) :
      (∑ k : Fin 5, v i k * v j k) = (∑ k : Fin 5, (R i k : ℝ) * (R j k : ℝ) * (W k : ℝ))/8 := by
    simp only [div_eq_mul_inv, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    change v i k * v j k = ((R i k : ℝ) * (R j k : ℝ) * (W k : ℝ)) / 8
    dsimp only [v]
    rw [div_mul_div_comm,←pow_two t,hs]
    congr 1
    calc
      _ = (R i k : ℝ) * (R j k : ℝ) * (Real.sqrt (W k : ℝ))^2 := by ring
      _ = _ := by rw [Real.sq_sqrt (by positivity)]
  refine ⟨40,v,by norm_num,?_,?_⟩
  · intro i
    simp only [pow_two]
    rw [dot]
    have h : (∑ k : Fin 5, (R i k : ℝ) * (R i k : ℝ) * (W k : ℝ)) = 8 := by exact_mod_cast hii i
    rw [h]
    norm_num
  · intro i j h
    rw [dot]
    have h' : (∑ k : Fin 5, (R i k : ℝ) * (R j k : ℝ) * (W k : ℝ)) ≤ 4 := by exact_mod_cast hij i j h
    linarith only [h']

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
