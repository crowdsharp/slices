import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum.Prime

namespace SharpBounds

/-- Count of Fundamental Imaginary Quadratic Discriminants −100 ≤ −D ≤ −3 With Class Number h(−D) > 1 (≥ C) (`|{3 <= D <= 100 : -D fundamental disc and D not in {3,4,7,8,11,19,43,67}}| >= C  (20 -> sharp 23)`). -/
def target_pred (C : ℝ) : Prop :=
  C ≤ ((((Finset.Icc 3 100).filter (fun D => ((D % 4 = 3 ∧ Squarefree D) ∨ (D % 4 = 0 ∧ ((D / 4) % 4 = 1 ∨ (D / 4) % 4 = 2) ∧ Squarefree (D / 4))) ∧ D ∉ ({3, 4, 7, 8, 11, 19, 43, 67} : Finset ℕ))).card : ℕ) : ℝ)

end SharpBounds

namespace SharpBounds
private theorem sf5 : Squarefree (5 : ℕ) :=
  (show Nat.Prime 5 by norm_num).squarefree
private theorem sf6 : Squarefree (6 : ℕ) :=
  (Nat.squarefree_mul (by decide : Nat.Coprime 2 3)).mpr ⟨(show Nat.Prime 2 by norm_num).squarefree, (show Nat.Prime 3 by norm_num).squarefree⟩
private theorem sf10 : Squarefree (10 : ℕ) :=
  (Nat.squarefree_mul (by decide : Nat.Coprime 2 5)).mpr ⟨(show Nat.Prime 2 by norm_num).squarefree, (show Nat.Prime 5 by norm_num).squarefree⟩
private theorem sf13 : Squarefree (13 : ℕ) :=
  (show Nat.Prime 13 by norm_num).squarefree
private theorem sf14 : Squarefree (14 : ℕ) :=
  (Nat.squarefree_mul (by decide : Nat.Coprime 2 7)).mpr ⟨(show Nat.Prime 2 by norm_num).squarefree, (show Nat.Prime 7 by norm_num).squarefree⟩
private theorem sf15 : Squarefree (15 : ℕ) :=
  (Nat.squarefree_mul (by decide : Nat.Coprime 3 5)).mpr ⟨(show Nat.Prime 3 by norm_num).squarefree, (show Nat.Prime 5 by norm_num).squarefree⟩
private theorem sf17 : Squarefree (17 : ℕ) :=
  (show Nat.Prime 17 by norm_num).squarefree
private theorem sf21 : Squarefree (21 : ℕ) :=
  (Nat.squarefree_mul (by decide : Nat.Coprime 3 7)).mpr ⟨(show Nat.Prime 3 by norm_num).squarefree, (show Nat.Prime 7 by norm_num).squarefree⟩
private theorem sf22 : Squarefree (22 : ℕ) :=
  (Nat.squarefree_mul (by decide : Nat.Coprime 2 11)).mpr ⟨(show Nat.Prime 2 by norm_num).squarefree, (show Nat.Prime 11 by norm_num).squarefree⟩
private theorem sf23 : Squarefree (23 : ℕ) :=
  (show Nat.Prime 23 by norm_num).squarefree
private theorem sf31 : Squarefree (31 : ℕ) :=
  (show Nat.Prime 31 by norm_num).squarefree
private theorem sf35 : Squarefree (35 : ℕ) :=
  (Nat.squarefree_mul (by decide : Nat.Coprime 5 7)).mpr ⟨(show Nat.Prime 5 by norm_num).squarefree, (show Nat.Prime 7 by norm_num).squarefree⟩
private theorem sf39 : Squarefree (39 : ℕ) :=
  (Nat.squarefree_mul (by decide : Nat.Coprime 3 13)).mpr ⟨(show Nat.Prime 3 by norm_num).squarefree, (show Nat.Prime 13 by norm_num).squarefree⟩
private theorem sf47 : Squarefree (47 : ℕ) :=
  (show Nat.Prime 47 by norm_num).squarefree
private theorem sf51 : Squarefree (51 : ℕ) :=
  (Nat.squarefree_mul (by decide : Nat.Coprime 3 17)).mpr ⟨(show Nat.Prime 3 by norm_num).squarefree, (show Nat.Prime 17 by norm_num).squarefree⟩
private theorem sf55 : Squarefree (55 : ℕ) :=
  (Nat.squarefree_mul (by decide : Nat.Coprime 5 11)).mpr ⟨(show Nat.Prime 5 by norm_num).squarefree, (show Nat.Prime 11 by norm_num).squarefree⟩
private theorem sf59 : Squarefree (59 : ℕ) :=
  (show Nat.Prime 59 by norm_num).squarefree
private theorem sf71 : Squarefree (71 : ℕ) :=
  (show Nat.Prime 71 by norm_num).squarefree
private theorem sf79 : Squarefree (79 : ℕ) :=
  (show Nat.Prime 79 by norm_num).squarefree
private theorem sf83 : Squarefree (83 : ℕ) :=
  (show Nat.Prime 83 by norm_num).squarefree
private theorem sf87 : Squarefree (87 : ℕ) :=
  (Nat.squarefree_mul (by decide : Nat.Coprime 3 29)).mpr ⟨(show Nat.Prime 3 by norm_num).squarefree, (show Nat.Prime 29 by norm_num).squarefree⟩
private theorem sf91 : Squarefree (91 : ℕ) :=
  (Nat.squarefree_mul (by decide : Nat.Coprime 7 13)).mpr ⟨(show Nat.Prime 7 by norm_num).squarefree, (show Nat.Prime 13 by norm_num).squarefree⟩
private theorem sf95 : Squarefree (95 : ℕ) :=
  (Nat.squarefree_mul (by decide : Nat.Coprime 5 19)).mpr ⟨(show Nat.Prime 5 by norm_num).squarefree, (show Nat.Prime 19 by norm_num).squarefree⟩

theorem target_bound : target_pred (23) := by
  let W : Finset ℕ := {15, 20, 23, 24, 31, 35, 39, 40, 47, 51, 52, 55,
    56, 59, 68, 71, 79, 83, 84, 87, 88, 91, 95}
  let S := (Finset.Icc 3 100).filter (fun D => ((D % 4 = 3 ∧ Squarefree D) ∨
    (D % 4 = 0 ∧ ((D / 4) % 4 = 1 ∨ (D / 4) % 4 = 2) ∧ Squarefree (D / 4))) ∧
    D ∉ ({3, 4, 7, 8, 11, 19, 43, 67} : Finset ℕ))
  have hc : W.card = 23 := by decide
  have hs : W ⊆ S := by
    intro D h
    simp only [W, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_Icc.mpr ⟨by decide, by decide⟩, ?_⟩
      norm_num [Finset.mem_insert, Finset.mem_singleton, sf5, sf6, sf10, sf13, sf14, sf15, sf17, sf21, sf22, sf23, sf31, sf35, sf39, sf47, sf51, sf55, sf59, sf71, sf79, sf83, sf87, sf91, sf95]
  have h := Finset.card_le_card hs
  rw [hc] at h
  unfold target_pred
  exact_mod_cast h

end SharpBounds

#print axioms SharpBounds.target_bound
