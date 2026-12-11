module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.NormNum

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/af/b43-affine-cap-z3-dim2-harborth-exact-4/ (exclude .lake/) -/


namespace SharpBounds

/-- Maximum Line-Free Cap Size in 𝔽₃² (#{S ⊆ 𝔽₃² : No 3 Distinct Points Sum to 0} ≥ C, Giving s(ℤ₃²) = 9) (`max{|S| : S subseteq F_3^2, no 3 distinct points in S sum to (0,0)} >= C  (3 -> sharp 4)`). -/
def target_pred (C : ℝ) : Prop :=
  ∃ S : Finset (ℕ × ℕ), S ⊆ Finset.Icc 0 2 ×ˢ Finset.Icc 0 2 ∧ (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → b ≠ c → a ≠ c → ¬ ((a.1 + b.1 + c.1) % 3 = 0 ∧ (a.2 + b.2 + c.2) % 3 = 0)) ∧ C ≤ ((S.card : ℕ) : ℝ)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem target_bound : target_pred (4) := by
  unfold target_pred
  let S : Finset (ℕ × ℕ) := {(0,0),(0,1),(1,0),(1,1)}
  refine ⟨S,by decide,?_,?_⟩
  · intro a ha b hb c hc
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at ha hb hc
    rcases ha with rfl | rfl | rfl | rfl <;>
      rcases hb with rfl | rfl | rfl | rfl <;>
      rcases hc with rfl | rfl | rfl | rfl <;> decide
  · have h : S.card = 4 := by decide
    norm_num [h]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
