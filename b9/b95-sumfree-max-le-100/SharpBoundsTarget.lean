module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/su/b95-sumfree-max-le-100/ (exclude .lake/) -/


namespace SharpBounds

/-- Maximum Sum-Free Subset of [1, 100] ≥ C (Exact 50) (Exact maximum sum-free subset of [1, 100] has size ⌈100/2⌉ = 50). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  ∃ A : Finset ℕ, (∀ a ∈ A, 1 ≤ a ∧ a ≤ 100) ∧
    (∀ a ∈ A, ∀ b ∈ A, a + b ∉ A) ∧
    C ≤ (A.card : ℝ)

theorem target_bound : target_pred (50) := by
  unfold target_pred
  let A := Finset.Icc 51 100
  refine ⟨A,?_,?_,?_⟩
  · intro x hx
    obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hx
    exact ⟨by omega,hu⟩
  · intro x hx y hy hs
    obtain ⟨hx',_⟩ := Finset.mem_Icc.mp hx
    obtain ⟨hy',_⟩ := Finset.mem_Icc.mp hy
    obtain ⟨_,ht⟩ := Finset.mem_Icc.mp hs
    omega
  · have hA : A.card = 50 := by norm_num [A,Nat.card_Icc]
    rw [hA]
    norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
