/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.ShapleyUnanimityCoalitionEqualSplitBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : ShapleyUnanimityCoalitionEqualSplitBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/sh/shapley-unanimity-coalition-equal-split/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Unanimity Game u_T Exact Member Shapley Product (|T| · φ_i(u_T) = C = 1 for All i ∈ T) (`shapley-unanimity-coalition-equal-split`):
    Exact product C = 1 of coalition size |T| and member Shapley value on every unanimity game u_T. -/
def ShapleyUnanimityCoalitionEqualSplitBound (C : ℝ) : Prop :=
  C ≤ 1 ∧
  ∀ (n : ℕ) (T : Finset (Fin n)) (i : Fin n),
    1 ≤ n → i ∈ T →
    let uT : Finset (Fin n) → ℝ := fun S => if T ⊆ S then 1 else 0
    C ≤ (T.card : ℝ) * ((1 / (Nat.factorial n : ℝ)) *
      ∑ π : Equiv.Perm (Fin n),
        let pre := Finset.univ.filter (fun j : Fin n => π j < π i)
        uT (insert i pre) - uT pre)

private def last_in {n : ℕ} (T : Finset (Fin n)) (π : Equiv.Perm (Fin n)) (i : Fin n) : Prop :=
  ∀ j∈T, π j ≤ π i
private noncomputable def payoff {n : ℕ} (T : Finset (Fin n)) (π : Equiv.Perm (Fin n)) (i : Fin n) : ℝ :=
  if last_in T π i then 1 else 0
private theorem relabel {n : ℕ} (T : Finset (Fin n)) (i j : Fin n) (hi : i∈T) (hj : j∈T) :
    (∑ π : Equiv.Perm (Fin n), payoff T π i) = ∑ π : Equiv.Perm (Fin n), payoff T π j := by
  let t := Equiv.swap i j
  let e : Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin n) :=
    ⟨fun π => t.trans π,fun π => t.symm.trans π,
      fun π => by ext z; simp [t],fun π => by ext z; simp [t]⟩
  have hs (z : Fin n) (hz : z∈T) : t z∈T := by
    rcases eq_or_ne z i with rfl|hzi
    · simpa [t] using hj
    rcases eq_or_ne z j with rfl|hzj
    · simpa [t] using hi
    simpa [t,Equiv.swap_apply_of_ne_of_ne hzi hzj] using hz
  apply Fintype.sum_equiv e
  intro π
  unfold payoff
  have he : last_in T π i ↔ last_in T (e π) j := by
    unfold last_in
    constructor
    · intro h z hz
      change π (t z) ≤ π (t j)
      simpa [t] using h (t z) (hs z hz)
    · intro h z hz
      have h' := h (t z) (hs z hz)
      change π (t (t z)) ≤ π (t j) at h'
      simpa [t] using h'
  rw [he]

private theorem sum_payoffs {n : ℕ} (T : Finset (Fin n)) (i : Fin n) (hi : i∈T) :
    (T.card:ℝ)*(∑ π : Equiv.Perm (Fin n), payoff T π i) = (n.factorial:ℝ) := by
  have oneπ (π : Equiv.Perm (Fin n)) : (∑ j ∈ T, payoff T π j)=1 := by
    obtain ⟨j,hj,hmax⟩ := Finset.exists_max_image T π ⟨i,hi⟩
    rw [Finset.sum_eq_single_of_mem j hj]
    · exact ite_eq_left (show last_in T π j from hmax)
    · intro k hk hne
      have hn : ¬ last_in T π k := by
        intro h
        exact hne (π.injective (le_antisymm (hmax k hk) (h j hj)))
      simp [payoff,hn]
  calc
    _ = ∑ _j ∈ T, ∑ π : Equiv.Perm (Fin n), payoff T π i := by simp [nsmul_eq_mul]
    _ = ∑ j ∈ T, ∑ π : Equiv.Perm (Fin n), payoff T π j :=
      Finset.sum_congr rfl (fun j hj => relabel T i j hi hj)
    _ = ∑ π : Equiv.Perm (Fin n), ∑ j ∈ T, payoff T π j := Finset.sum_comm
    _ = _ := by simp [oneπ,Fintype.card_perm]
theorem target_bound : ShapleyUnanimityCoalitionEqualSplitBound 1 := by
  refine ⟨le_rfl,?_⟩
  intro n T i _ hi
  have de (π : Equiv.Perm (Fin n)) :
      let pre := Finset.univ.filter (fun j : Fin n => π j < π i)
      (if T⊆insert i pre then (1:ℝ) else 0)-(if T⊆pre then 1 else 0) =
        payoff T π i := by
    let pre := Finset.univ.filter (fun j : Fin n => π j < π i)
    change (if T⊆insert i pre then (1:ℝ) else 0)-(if T⊆pre then 1 else 0)=_
    have hno : ¬ T⊆pre := by
      intro h
      exact (lt_irrefl _) (Finset.mem_filter.mp (h hi)).2
    have he : T⊆insert i pre ↔ last_in T π i := by
      constructor
      · intro h j hj
        rcases Finset.mem_insert.mp (h hj) with rfl|hj'
        · exact le_rfl
        · exact (Finset.mem_filter.mp hj').2.le
      · intro h j hj
        rcases lt_or_eq_of_le (h j hj) with h|h
        · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
        · exact Finset.mem_insert.mpr (Or.inl (π.injective h))
    simp [payoff,he,hno]
  dsimp only
  simp_rw [de]
  have hh := sum_payoffs T i hi
  apply le_of_eq
  calc
    (1:ℝ) = (1/(n.factorial:ℝ))*(n.factorial:ℝ) := by
      symm
      exact one_div_mul_cancel (by exact_mod_cast (Nat.factorial_ne_zero n))
    _ = _ := by rw [← hh]; ring
theorem coefficient_ceiling (C : ℝ) (h : ShapleyUnanimityCoalitionEqualSplitBound C) : C ≤ 1 := h.1
#print axioms coefficient_ceiling

#print axioms target_bound

end SharpBounds
