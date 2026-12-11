module

public import Mathlib.Algebra.BigOperators.Fin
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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/eg/b35-egz-z2-d-exact-2pow-d-plus-1/ (exclude .lake/) -/


namespace SharpBounds

/-- Exact Erdős–Ginzburg–Ziv / Harborth Constant for Elementary 2-Groups: s(ℤ₂³) = 2³ + 1 = C (`min {m : every m-tuple in (ZMod 2)^3 has 2 distinct indices summing to 0} = C = 9`). -/
def target_pred (C : ℝ) : Prop :=
  (∃ m : ℕ, (m : ℝ) ≤ C ∧ ∀ f : Fin m → (Fin 3 → ZMod 2), ∃ i j : Fin m, i ≠ j ∧ f i + f j = 0) ∧ ∀ m : ℕ, (m : ℝ) < C → ∃ f : Fin m → (Fin 3 → ZMod 2), ∀ i j : Fin m, i ≠ j → f i + f j ≠ 0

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
  refine ⟨⟨9,by norm_num,pair⟩, ?_⟩
  intro m hm
  have hlt : m < 9 := by exact_mod_cast hm
  have hM : m ≤ 8 := by omega
  let e : Fin 8 ≃ (Fin 3 → ZMod 2) :=
    Fintype.equivOfCardEq (by decide)
  let j : Fin m → Fin 8 := Fin.castLE hM
  let f := e ∘ j
  refine ⟨f,?_⟩
  intro a b hab hsum
  have hu : ∀ u v : ZMod 2, u + v = 0 → u = v := by decide
  have hh : f a = f b := by
    funext k
    exact hu _ _ (congrFun hsum k)
  exact hab (Fin.castLE_injective hM (e.injective hh))

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
