/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/mo/b51-moore-girth5-d3-exact/ (exclude .lake/) -/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.NormNum

open Classical

namespace SharpBounds

/-- Airtight Mathlib-bound spec for the Moore Girth-5 Lower Bound (`d = 3`):
    every `3`-regular graph with no triangles and no 4-cycles has at least `C` vertices (exact `1 + d^2`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ (n : ℕ) (adj : Fin n → Fin n → Bool),
    1 ≤ n → (∀ u, adj u u = false) → (∀ u v, adj u v = adj v u) →
    (∀ u, (Finset.univ.filter (fun v : Fin n => adj u v = true)).card = 3) →
    (∀ a b c : Fin n, ¬ (adj a b = true ∧ adj b c = true ∧ adj c a = true)) →
    (¬ ∃ a b c d_v : Fin n, a ≠ b ∧ a ≠ c ∧ a ≠ d_v ∧ b ≠ c ∧ b ≠ d_v ∧ c ≠ d_v ∧
      adj a b = true ∧ adj b c = true ∧ adj c d_v = true ∧ adj d_v a = true) →
    C ≤ (n : ℝ)

private theorem two_step_ball (n d : ℕ) (adj : Fin n → Fin n → Bool)
    (hloop : ∀ u, adj u u = false) (hsym : ∀ u v, adj u v = adj v u)
    (hreg : ∀ u, (Finset.univ.filter (fun v : Fin n => adj u v = true)).card = d)
    (hcycle : ¬ ∃ a b c e : Fin n, a ≠ b ∧ a ≠ c ∧ a ≠ e ∧ b ≠ c ∧ b ≠ e ∧ c ≠ e ∧
      adj a b = true ∧ adj b c = true ∧ adj c e = true ∧ adj e a = true)
    (r : Fin n) :
    let N : Fin n → Finset (Fin n) := fun u => Finset.univ.filter (fun v => adj u v = true)
    let T := (N r).biUnion (fun u => (N u).erase r)
    r ∉ T ∧ T.card = d * (d - 1) := by
  classical
  dsimp only
  let N : Fin n → Finset (Fin n) := fun u => Finset.univ.filter (fun v => adj u v = true)
  change r ∉ (N r).biUnion (fun u => (N u).erase r) ∧
    ((N r).biUnion (fun u => (N u).erase r)).card = d * (d - 1)
  have hmem (u v : Fin n) : v ∈ N u ↔ adj u v = true := by simp [N]
  have hdistinct (u v : Fin n) (h : adj u v = true) : u ≠ v := by
    rintro rfl
    simp [hloop] at h
  refine ⟨?_, ?_⟩
  · intro h
    obtain ⟨u, _, hu⟩ := Finset.mem_biUnion.mp h
    exact (Finset.mem_erase.mp hu).1 rfl
  · have hd : (↑(N r) : Set (Fin n)).PairwiseDisjoint (fun u => (N u).erase r) := by
      intro u hu v hv huv
      refine Finset.disjoint_left.mpr ?_
      intro w hwu hwv
      obtain ⟨hwr, hwu⟩ := Finset.mem_erase.mp hwu
      obtain ⟨_, hwv⟩ := Finset.mem_erase.mp hwv
      have hru := (hmem _ _).mp hu
      have hrv := (hmem _ _).mp hv
      have huw := (hmem _ _).mp hwu
      have hvw := (hmem _ _).mp hwv
      exact hcycle ⟨r, u, w, v, hdistinct _ _ hru, hwr.symm, hdistinct _ _ hrv,
        hdistinct _ _ huw, huv, (hdistinct _ _ hvw).symm, hru, huw,
        (hsym w v).trans hvw, (hsym v r).trans hrv⟩
    rw [Finset.card_biUnion hd]
    calc
      (∑ u ∈ N r, ((N u).erase r).card) = ∑ _u ∈ N r, (d - 1) := by
        apply Finset.sum_congr rfl
        intro u hu
        have hr : r ∈ N u := (hmem _ _).mpr ((hsym u r).trans ((hmem _ _).mp hu))
        rw [Finset.card_erase_of_mem hr, hreg]
      _ = d * (d - 1) := by
        rw [Finset.sum_const, nsmul_eq_mul, hreg]
        rfl

private theorem moore_order (n d : ℕ) (adj : Fin n → Fin n → Bool) (hn : 1 ≤ n)
    (hloop : ∀ u, adj u u = false) (hsym : ∀ u v, adj u v = adj v u)
    (hreg : ∀ u, (Finset.univ.filter (fun v : Fin n => adj u v = true)).card = d)
    (htri : ∀ a b c : Fin n, ¬ (adj a b = true ∧ adj b c = true ∧ adj c a = true))
    (hcycle : ¬ ∃ a b c e : Fin n, a ≠ b ∧ a ≠ c ∧ a ≠ e ∧ b ≠ c ∧ b ≠ e ∧ c ≠ e ∧
      adj a b = true ∧ adj b c = true ∧ adj c e = true ∧ adj e a = true) : 1 + d * d ≤ n := by
  classical
  by_cases hd : d = 0
  · simpa [hd] using hn
  let r : Fin n := ⟨0, by omega⟩
  let N : Fin n → Finset (Fin n) := fun u => Finset.univ.filter (fun v => adj u v = true)
  let T := (N r).biUnion (fun u => (N u).erase r)
  have hmem (u v : Fin n) : v ∈ N u ↔ adj u v = true := by simp [N]
  have ⟨hrT, hT⟩ : r ∉ T ∧ T.card = d * (d - 1) := two_step_ball n d adj hloop hsym hreg hcycle r
  have hD : Disjoint (N r) T := by
    refine Finset.disjoint_left.mpr ?_
    intro w hwr hwt
    obtain ⟨u, hu, hwu⟩ := Finset.mem_biUnion.mp hwt
    exact htri r u w ⟨(hmem _ _).mp hu, (hmem _ _).mp (Finset.mem_erase.mp hwu).2,
      (hsym w r).trans ((hmem _ _).mp hwr)⟩
  have hr : r ∉ N r ∪ T := by
    simp only [Finset.mem_union, hmem, hloop, Bool.false_eq_true, false_or]
    exact hrT
  have hcard : (insert r (N r ∪ T)).card ≤ n := by
    simpa using Finset.card_le_univ (s := insert r (N r ∪ T))
  rw [Finset.card_insert_of_notMem hr, Finset.card_union_of_disjoint hD, hT, hreg] at hcard
  rw [Nat.mul_sub, Nat.mul_one] at hcard
  have hdd : d ≤ d * d := by
    calc
      d = d * 1 := (Nat.mul_one _).symm
      _ ≤ d * d := Nat.mul_le_mul_left _ (by omega)
  omega

theorem target_bound : target_pred 10 := by
  intro n adj hn hloop hsym hreg htri hcycle
  exact_mod_cast moore_order n 3 adj hn hloop hsym hreg htri hcycle

#print axioms target_bound

end SharpBounds
