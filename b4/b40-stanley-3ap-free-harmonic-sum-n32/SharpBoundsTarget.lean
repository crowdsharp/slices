module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Order.Interval.Finset.Nat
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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/st/b40-stanley-3ap-free-harmonic-sum-n32/ (exclude .lake/) -/


namespace SharpBounds

/-- Harmonic Sum max_{A ⊆ [1, 32] 3-AP-Free} ∑_{a ∈ A} 1/a ≥ C (Odlyzko–Stanley Lower Witness) (`max_{A subseteq {1..32} 3-AP-free} sum_{a in A} 1/a >= C  (9/4 = 2.25 -> Stanley S_32 = 2.422966...)`). -/
def target_pred (C : ℝ) : Prop :=
  ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 32 ∧ (∀ a d : ℕ, 1 ≤ d → ¬ (a ∈ A ∧ a + d ∈ A ∧ a + 2 * d ∈ A)) ∧ C ≤ (A.sum (fun a => (1 : ℝ) / (a : ℝ)))

theorem target_bound : target_pred (348867927 / 143983840) := by
  unfold target_pred
  let v : Fin 12 → ℕ := ![1 , 2 , 4 , 5 , 10 , 11 , 13 , 14 , 28 , 29 , 31 , 32]
  let S : Finset ℕ := {1 , 2 , 4 , 5 , 10 , 11 , 13 , 14 , 28 , 29 , 31 , 32}
  have hsv : S = Finset.univ.image v := by decide
  have check (i : Fin 12) : ∀ j k : Fin 12, v i < v j → v i + v k ≠ 2 * v j := by
    fin_cases i <;> decide
  refine ⟨S,by decide,?_,?_⟩
  · intro a e he h
    rw [hsv] at h
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp h.1
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp h.2.1
    obtain ⟨k,_,hk⟩ := Finset.mem_image.mp h.2.2
    exact check i j k (by omega) (by omega)
  · norm_num [S, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
