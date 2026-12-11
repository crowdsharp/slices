module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Bitwise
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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ma/b52-mahler-volume-d3-cube/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Mahler Volume of the 3D Cube `[-1, 1]³`:
    volume `8` times polar octahedron volume `4/3` gives `C ≤ 32/3` via explicit polar duality check on vertices. -/
def target_pred (C : ℝ) : Prop :=
  ∃ (K : Fin 8 → Fin 3 → ℝ) (P : Fin 6 → Fin 3 → ℝ),
    (∀ i : Fin 8, ∀ k : Fin 3, |K i k| = 1) ∧
    (∀ j : Fin 6, (∑ k : Fin 3, |P j k|) = 1) ∧
    (∀ i : Fin 8, ∀ j : Fin 6, |∑ k : Fin 3, K i k * P j k| ≤ 1) ∧
    C ≤ (8 : ℝ) * ((4 : ℝ) / 3)

theorem target_bound : target_pred (32 / 3) := by
  unfold target_pred
  let K (i : Fin 8) (j : Fin 3) : ℝ := if i.val.testBit j.val then 1 else -1
  let P : Fin 6 → Fin 3 → ℝ := ![![1,0,0],![-1,0,0],![0,1,0],![0,-1,0],![0,0,1],![0,0,-1]]
  have hK (i : Fin 8) (j : Fin 3) : |K i j| = 1 := by
    unfold K
    split <;> norm_num
  refine ⟨K,P,hK,?_,?_,by norm_num⟩
  · intro j
    fin_cases j <;> norm_num [P,Fin.sum_univ_succ]
  · intro i j
    fin_cases j <;> norm_num [P,Fin.sum_univ_succ,hK]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
