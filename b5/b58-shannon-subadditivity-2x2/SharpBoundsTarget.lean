module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/sh/b58-shannon-subadditivity-2x2/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Joint Entropy Subadditivity on `Fin 2 × Fin 2`:
    `H(X, Y) ≤ C · (H(X) + H(Y))` (exact `C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ p : Fin 2 → Fin 2 → ℝ,
    (∀ i j, 0 < p i j) → (∑ i : Fin 2, ∑ j : Fin 2, p i j) = 1 →
    let px := fun i : Fin 2 => ∑ j : Fin 2, p i j
    let py := fun j : Fin 2 => ∑ i : Fin 2, p i j
    let hxy := -(∑ i : Fin 2, ∑ j : Fin 2, p i j * Real.log (p i j))
    let hx := -(∑ i : Fin 2, px i * Real.log (px i))
    let hy := -(∑ j : Fin 2, py j * Real.log (py j))
    hxy ≤ C * (hx + hy)

theorem target_bound : target_pred (1) := by
  unfold target_pred
  intro p hp hsum
  dsimp only
  rw [one_mul]

  let r := fun i : Fin 2 => ∑ j : Fin 2, p i j
  let c := fun j : Fin 2 => ∑ i : Fin 2, p i j
  have hr (i : Fin 2) : 0 < r i := by
    simp only [r, Fin.sum_univ_two]
    exact add_pos (hp _ _) (hp _ _)
  have hc (j : Fin 2) : 0 < c j := by
    simp only [c, Fin.sum_univ_two]
    exact add_pos (hp _ _) (hp _ _)
  have hpoint (i j : Fin 2) :
      p i j * (Real.log (r i) + Real.log (c j) - Real.log (p i j)) ≤ r i * c j - p i j := by
    rw [← Real.log_mul (hr i).ne' (hc j).ne', ← Real.log_div (mul_pos (hr i) (hc j)).ne' (hp i j).ne']
    calc
      _ ≤ p i j * (r i * c j / p i j - 1) :=
        mul_le_mul_of_nonneg_left
          (Real.log_le_sub_one_of_pos (div_pos (mul_pos (hr i) (hc j)) (hp i j))) (hp i j).le
      _ = _ := by field_simp [(hp i j).ne']
  have hnon := Finset.sum_le_sum (s := Finset.univ)
    (f := fun i : Fin 2 => ∑ j : Fin 2, p i j * (Real.log (r i) + Real.log (c j) - Real.log (p i j)))
    (g := fun i : Fin 2 => ∑ j : Fin 2, (r i * c j - p i j))
    (fun i _ => Finset.sum_le_sum fun j _ => hpoint i j)
  have hzero : (∑ i : Fin 2, ∑ j : Fin 2, (r i * c j - p i j)) = 0 := by
    simp only [r,c,Fin.sum_univ_two] at hsum ⊢
    nlinarith only [hsum, congrArg (fun x : ℝ => x^2) hsum]
  rw [hzero] at hnon
  simp only [r,c,Fin.sum_univ_two] at hnon ⊢
  ring_nf at hnon ⊢
  linarith only [hnon]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
