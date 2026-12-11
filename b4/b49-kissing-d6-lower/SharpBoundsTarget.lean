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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ki/b49-kissing-d6-lower/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for the kissing number `τ_6 ≥ C`:
    existence of `M` unit vectors in `ℝ^6` (`C ≤ M`) with pairwise inner products `≤ 1/2`
    (equivalently pairwise Euclidean distance `≥ 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∃ (M : ℕ) (v : Fin M → Fin 6 → ℝ),
    C ≤ (M : ℝ) ∧
    (∀ i : Fin M, (∑ k : Fin 6, (v i k) ^ 2) = 1) ∧
    (∀ i j : Fin M, i ≠ j → (∑ k : Fin 6, v i k * v j k) ≤ (1 : ℝ) / 2)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem target_bound : target_pred (72) := by
  unfold target_pred
  let W : Fin 6 → ℕ := ![1, 1, 1, 1, 1, 3]
  let raw : Array ℕ := #[7824, 7804, 7820, 7800, 7864, 7764, 7860, 7760, 8064, 7564, 8060, 7560, 9064, 6564, 9060, 6560, 7872, 7772, 7852, 7752, 8072, 7572, 8052, 7552, 9072, 6572, 9052, 6552, 8112, 7612, 8012, 7512, 9112, 6612, 9012, 6512, 9312, 6812, 8812, 6312, 11718, 4218, 5218, 10218, 5418, 10418, 11418, 3918, 5458, 10458, 11458, 3958, 11658, 4158, 5158, 10158, 5466, 10466, 11466, 3966, 11666, 4166, 5166, 10166, 11706, 4206, 5206, 10206, 5406, 10406, 11406, 3906]
  let R (i : Fin 72) (k : Fin 6) : ℤ := (raw[i.val]! / 5 ^ k.val % 5 : ℕ) - (2 : ℤ)
  have hii : ∀ i : Fin 72, (∑ k : Fin 6, R i k * R i k * (W k : ℤ)) = 8 := by decide
  have hij : ∀ i j : Fin 72, i ≠ j →
      (∑ k : Fin 6, R i k * R j k * (W k : ℤ)) ≤ 4 := by
    intro i
    fin_cases i <;> decide
  let t := Real.sqrt 8
  have hs : t^2 = 8 := Real.sq_sqrt (by norm_num)
  let v (i : Fin 72) (k : Fin 6) : ℝ := (R i k : ℝ) * Real.sqrt (W k : ℝ) / t
  have dot (i j : Fin 72) :
      (∑ k : Fin 6, v i k * v j k) = (∑ k : Fin 6, (R i k : ℝ) * (R j k : ℝ) * (W k : ℝ))/8 := by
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
  refine ⟨72,v,by norm_num,?_,?_⟩
  · intro i
    simp only [pow_two]
    rw [dot]
    have h : (∑ k : Fin 6, (R i k : ℝ) * (R i k : ℝ) * (W k : ℝ)) = 8 := by exact_mod_cast hii i
    rw [h]
    norm_num
  · intro i j h
    rw [dot]
    have h' : (∑ k : Fin 6, (R i k : ℝ) * (R j k : ℝ) * (W k : ℝ)) ≤ 4 := by exact_mod_cast hij i j h
    linarith only [h']

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
