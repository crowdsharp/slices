/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ki/b49-kissing-d7-lower/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Data.Fin.VecNotation
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace SharpBounds

/-- Airtight Mathlib-bound spec for the kissing number `τ_7 ≥ C`:
    existence of `M` unit vectors in `ℝ^7` (`C ≤ M`) with pairwise inner products `≤ 1/2`
    (equivalently pairwise Euclidean distance `≥ 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∃ (M : ℕ) (v : Fin M → Fin 7 → ℝ),
    C ≤ (M : ℝ) ∧
    (∀ i : Fin M, (∑ k : Fin 7, (v i k) ^ 2) = 1) ∧
    (∀ i j : Fin M, i ≠ j → (∑ k : Fin 7, v i k * v j k) ≤ (1 : ℝ) / 2)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
theorem target_bound : target_pred (126 : ℝ) := by
  unfold target_pred
  let W : Fin 7 → ℕ := ![1, 1, 1, 1, 1, 1, 2]
  let raw : Array ℕ := #[39074, 39054, 39070, 39050, 39114, 39014, 39110, 39010, 39314, 38814, 39310, 38810, 40314, 37814, 40310, 37810, 45314, 32814, 45310, 32810, 39122, 39022, 39102, 39002, 39322, 38822, 39302, 38802, 40322, 37822, 40302, 37802, 45322, 32822, 45302, 32802, 39362, 38862, 39262, 38762, 40362, 37862, 40262, 37762, 45362, 32862, 45262, 32762, 40562, 38062, 40062, 37562, 45562, 33062, 45062, 32562, 46562, 34062, 44062, 31562, 70312, 7812, 58593, 27343, 51093, 19843, 52093, 20843, 57093, 25843, 52293, 21043, 57293, 26043, 58293, 27043, 50793, 19543, 52333, 21083, 57333, 26083, 58333, 27083, 50833, 19583, 58533, 27283, 51033, 19783, 52033, 20783, 57033, 25783, 52341, 21091, 57341, 26091, 58341, 27091, 50841, 19591, 58541, 27291, 51041, 19791, 52041, 20791, 57041, 25791, 58581, 27331, 51081, 19831, 52081, 20831, 57081, 25831, 52281, 21031, 57281, 26031, 58281, 27031, 50781, 19531]
  let R (i : Fin 126) (k : Fin 7) : ℤ := (raw[i.val]! / 5 ^ k.val % 5 : ℕ) - (2 : ℤ)
  have hii : ∀ i : Fin 126, (∑ k : Fin 7, R i k * R i k * (W k : ℤ)) = 8 := by decide
  have hij : ∀ i j : Fin 126, i ≠ j →
      (∑ k : Fin 7, R i k * R j k * (W k : ℤ)) ≤ 4 := by
    intro i
    fin_cases i <;> decide
  let t := Real.sqrt 8
  have hs : t^2 = 8 := Real.sq_sqrt (by norm_num)
  let v (i : Fin 126) (k : Fin 7) : ℝ := (R i k : ℝ) * Real.sqrt (W k : ℝ) / t
  have dot (i j : Fin 126) :
      (∑ k : Fin 7, v i k * v j k) = (∑ k : Fin 7, (R i k : ℝ) * (R j k : ℝ) * (W k : ℝ))/8 := by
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
  refine ⟨126,v,by norm_num,?_,?_⟩
  · intro i
    simp only [pow_two]
    rw [dot]
    have h : (∑ k : Fin 7, (R i k : ℝ) * (R i k : ℝ) * (W k : ℝ)) = 8 := by exact_mod_cast hii i
    rw [h]
    norm_num
  · intro i j h
    rw [dot]
    have h' : (∑ k : Fin 7, (R i k : ℝ) * (R j k : ℝ) * (W k : ℝ)) ≤ 4 := by exact_mod_cast hij i j h
    linarith only [h']

#print axioms target_bound

end SharpBounds
