/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/mo/b51-moore-girth6-d3-exact/ (exclude .lake/) -/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.NormNum

open Classical

namespace SharpBounds

/-- Airtight Mathlib-bound spec for the Moore Girth-6 Lower Bound (`d = 3`):
    every `3`-regular bipartite graph with no 4-cycles has at least `C` vertices (exact `2(d^2 - d + 1)`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ (n : ℕ) (adj : Fin n → Fin n → Bool) (part : Fin n → Bool),
    1 ≤ n → (∀ u, adj u u = false) → (∀ u v, adj u v = adj v u) →
    (∀ u v, adj u v = true → part u ≠ part v) →
    (∀ u, (Finset.univ.filter (fun v : Fin n => adj u v = true)).card = 3) →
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

theorem target_bound : target_pred 14 := by
  classical
  intro n adj part hn hloop hsym hpart hreg hcycle
  let r : Fin n := ⟨0, by omega⟩
  let N : Fin n → Finset (Fin n) := fun u => Finset.univ.filter (fun v => adj u v = true)
  let B : Fin n → Finset (Fin n) := fun u => insert u ((N u).biUnion (fun v => (N v).erase u))
  have hmem (u v : Fin n) : v ∈ N u ↔ adj u v = true := by simp [N]
  have hsize (u : Fin n) : (B u).card = 7 := by
    obtain ⟨h₁, h₂⟩ := two_step_ball n 3 adj hloop hsym hreg hcycle u
    change u ∉ (N u).biUnion (fun v => (N v).erase u) at h₁
    change ((N u).biUnion (fun v => (N v).erase u)).card = 3 * (3 - 1) at h₂
    change (insert u ((N u).biUnion (fun v => (N v).erase u))).card = 7
    rw [Finset.card_insert_of_notMem h₁, h₂]
  have hside (u w : Fin n) (hw : w ∈ B u) : part w = part u := by
    rcases Finset.mem_insert.mp hw with rfl | hw
    · rfl
    obtain ⟨v, hv, hwv⟩ := Finset.mem_biUnion.mp hw
    have huv := hpart _ _ ((hmem _ _).mp hv)
    have hvw := hpart _ _ ((hmem _ _).mp (Finset.mem_erase.mp hwv).2)
    generalize part u = a at huv ⊢
    generalize part v = b at huv hvw
    generalize part w = c at hvw ⊢
    cases a <;> cases b <;> cases c <;> simp_all
  have hcard : (N r).card = 3 := hreg r
  have hr : (N r).Nonempty := Finset.card_pos.mp (by rw [hcard]; decide)
  obtain ⟨u, hu⟩ := hr
  have hru := hpart _ _ ((hmem _ _).mp hu)
  have hdisj : Disjoint (B r) (B u) := by
    refine Finset.disjoint_left.mpr ?_
    intro w hwr hwu
    exact hru ((hside _ _ hwr).symm.trans (hside _ _ hwu))
  have hb : (B r ∪ B u).card ≤ n := by
    simpa using Finset.card_le_univ (s := B r ∪ B u)
  rw [Finset.card_union_of_disjoint hdisj, hsize, hsize] at hb
  exact_mod_cast hb

#print axioms target_bound

end SharpBounds
