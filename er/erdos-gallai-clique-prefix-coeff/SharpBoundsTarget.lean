/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.ErdosGallaiCliquePrefixCoeffBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : ErdosGallaiCliquePrefixCoeffBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/er/erdos-gallai-clique-prefix-coeff/ (exclude .lake/) -/

import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Fin

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Erdős–Gallai Internal-Clique Prefix Coefficient (∑_{u∈S} deg(u) − ∑_{v∉S} min(deg(v), |S|) ≤ C · |S|(|S|−1)) (`erdos-gallai-clique-prefix-coeff`):
    Exact sharp constant C = 1 in the Erdos-Gallai degree-prefix inequality. -/
def ErdosGallaiCliquePrefixCoeffBound (C : ℝ) : Prop :=
  ∀ (n : ℕ) (adj : Fin n → Fin n → Bool) (S : Finset (Fin n)),
    (∀ u : Fin n, adj u u = false) →
    (∀ u v : Fin n, adj u v = adj v u) →
    let deg := fun u : Fin n => (Finset.univ.filter (fun v => adj u v = true)).card
    (((∑ u ∈ S, deg u : ℕ) : ℝ) - ((∑ v ∈ Finset.univ \ S, min (deg v) S.card : ℕ) : ℝ)) ≤
      C * ((S.card : ℝ) * ((S.card - 1 : ℕ) : ℝ))

private theorem prefix_bound (n : ℕ) (adj : Fin n → Fin n → Bool) (S : Finset (Fin n))
    (hl : ∀ u, adj u u=false) (hs : ∀ u v, adj u v=adj v u) :
    let deg (u : Fin n) := (Finset.univ.filter (fun v => adj u v=true)).card
    (∑ u ∈ S, deg u) ≤ S.card*(S.card-1) + ∑ v ∈ Finset.univ \ S, min (deg v) S.card := by
  let T := Finset.univ \ S
  let deg (u : Fin n) := (Finset.univ.filter (fun v => adj u v=true)).card
  let into (A : Finset (Fin n)) (u : Fin n) := (A.filter (fun v => adj u v=true)).card
  change (∑ u ∈ S, deg u) ≤ S.card*(S.card-1) + ∑ v ∈ T, min (deg v) S.card
  have hsplit (u : Fin n) : deg u = into S u + into T u := by
    have he : (∑ v ∈ T, if adj u v=true then (1:ℕ) else 0) +
        (∑ v ∈ S, if adj u v=true then (1:ℕ) else 0) =
          ∑ v : Fin n, if adj u v=true then (1:ℕ) else 0 :=
      Finset.sum_sdiff (Finset.subset_univ S)
    simp only [Finset.sum_boole,Nat.cast_id] at he
    exact he.symm.trans (Nat.add_comm _ _)
  have hSwap : (∑ u ∈ S, into T u) = ∑ v ∈ T, into S v := by
    calc
      _ = ∑ u ∈ S, ∑ v ∈ T, if adj u v=true then (1:ℕ) else 0 := by
        exact Finset.sum_congr rfl (fun u _ => (Finset.sum_boole (R:=ℕ) _ T).symm)
      _ = ∑ v ∈ T, ∑ u ∈ S, if adj u v=true then (1:ℕ) else 0 := Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro v _
        calc
          _ = ∑ u ∈ S, if adj v u=true then (1:ℕ) else 0 :=
            Finset.sum_congr rfl (fun u _ => by rw [hs u v])
          _ = _ := Finset.sum_boole (R:=ℕ) (fun u => adj v u=true) S
  have hInside : (∑ u ∈ S, into S u) ≤ S.card*(S.card-1) := by
    calc
      _ ≤ ∑ _u ∈ S, (S.card-1) := by
        apply Finset.sum_le_sum
        intro u hu
        have hsub : (S.filter fun v => adj u v=true) ⊆ S.erase u := by
          intro v hv
          obtain ⟨hS,hadj⟩ := Finset.mem_filter.mp hv
          have hne : v≠u := by
            rintro rfl
            rw [hl] at hadj
            contradiction
          exact Finset.mem_erase.mpr ⟨hne,hS⟩
        exact (Finset.card_le_card hsub).trans_eq (Finset.card_erase_of_mem hu)
      _ = _ := by simp [nsmul_eq_mul]
  have hOutside : (∑ v ∈ T, into S v) ≤ ∑ v ∈ T, min (deg v) S.card := by
    apply Finset.sum_le_sum
    intro v _
    apply le_min
    · apply Finset.card_le_card
      exact Finset.filter_subset_filter _ (Finset.subset_univ S)
    · exact Finset.card_filter_le _ _
  calc
    _ = (∑ u ∈ S, into S u) + (∑ v ∈ T, into S v) := by
      simp_rw [hsplit,Finset.sum_add_distrib,hSwap]
    _ ≤ _ := Nat.add_le_add hInside hOutside

theorem target_bound : ErdosGallaiCliquePrefixCoeffBound 1 := by
  intro n adj S hl hs
  dsimp only
  have he := prefix_bound n adj S hl hs
  dsimp only at he
  rw [one_mul,sub_le_iff_le_add]
  exact_mod_cast he

theorem coefficient_floor (C : ℝ) (h : ErdosGallaiCliquePrefixCoeffBound C) : 1 ≤ C := by
  let a (i j : Fin 2) : Bool := decide (i≠j)
  have hh := h 2 a Finset.univ (fun _ => by simp [a]) (fun i j => by simp [a,eq_comm])
  have hdeg (i : Fin 2) : (Finset.univ.filter (fun j => a i j=true)).card=1 := by
    change (Finset.univ.filter (fun j : Fin 2 => decide (i≠j)=true)).card=1
    have hEq : (Finset.univ.filter (fun j : Fin 2 => decide (i≠j)=true)) = Finset.univ.erase i := by
      ext j
      simp [ne_comm]
    rw [hEq,Finset.card_erase_of_mem (Finset.mem_univ i)]
    decide
  dsimp only at hh
  simp only [Finset.sdiff_self,Finset.sum_empty,Nat.cast_zero,sub_zero,Finset.card_univ,Fintype.card_fin,hdeg,
    Finset.sum_const,nsmul_eq_mul,mul_one] at hh
  norm_num at hh ⊢
  linarith only [hh]

#print axioms coefficient_floor

#print axioms target_bound

end SharpBounds
