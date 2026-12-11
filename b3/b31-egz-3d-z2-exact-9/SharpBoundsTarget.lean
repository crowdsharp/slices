module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/eg/b31-egz-3d-z2-exact-9/ (exclude .lake/) -/


namespace SharpBounds

/-- Upper bound `C` on `s(ℤ₂³)`: any sequence of `L ≤ C` vectors in `Fin 3 → ZMod 2` has two equal vectors summing to `0` (`C = 9` exact). -/
def target_pred (C : ℝ) : Prop :=
  ∃ L : ℕ, 2 ≤ L ∧ (L : ℝ) ≤ C ∧
    ∀ v : Fin L → (Fin 3 → ZMod 2),
      ∃ S : Finset (Fin L), S.card = 2 ∧ (∑ i ∈ S, v i) = 0

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem target_bound : target_pred (9) := by
  unfold target_pred
  have pair (v : Fin 9 → (Fin 3 → ZMod 2)) :
      ∃ i j : Fin 9, i ≠ j ∧ v i + v j = 0 := by
    have h := Fintype.not_injective_of_card_lt v (by decide)
    rw [Function.Injective] at h
    push_neg at h
    obtain ⟨i,j,hij,hne⟩ := h
    refine ⟨i,j,hne,?_⟩
    rw [hij]
    ext k
    have h0 : ∀ (a : ZMod 2), a + a = 0 := by decide
    exact h0 (v j k)
  refine ⟨9,by decide,by norm_num,?_⟩
  intro v
  obtain ⟨i,j,hne,h⟩ := pair v
  refine ⟨{i,j},by simp [hne],?_⟩
  simpa only [Finset.sum_insert (show i ∉ ({j}:Finset (Fin 9)) by simpa only [Finset.mem_singleton]),
    Finset.sum_singleton] using h

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
