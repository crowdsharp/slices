/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.TuranK4FreeDensityBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : TuranK4FreeDensityBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/tu/turan-k4-free-density/ (exclude .lake/) -/

import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Turán's K₄-Free Graph Edge Density Constant |E| ≤ C · n² (`turan-k4-free-density`):
    Exact Turán K₄-free edge density constant C = 1/3. -/
def TuranK4FreeDensityBound (C : ℝ) : Prop :=
  ∀ (n : ℕ) (adj : Fin n → Fin n → Bool),
    (∀ u : Fin n, adj u u = false) →
    (∀ u v : Fin n, adj u v = adj v u) →
    (¬ ∃ K : Finset (Fin n), K.card = 4 ∧ ∀ u ∈ K, ∀ v ∈ K, u ≠ v → adj u v = true) →
    (((Finset.univ.filter (fun e : Fin n × Fin n => e.1 < e.2 ∧ adj e.1 e.2 = true)).card : ℝ)) ≤ C * ((n : ℝ) ^ 2)

private abbrev graphOfBool {n : ℕ} (adj : Fin n → Fin n → Bool)
    (loop : ∀ u, adj u u = false) (symm : ∀ u v, adj u v = adj v u) : SimpleGraph (Fin n) where
  Adj u v := adj u v = true
  symm := ⟨fun u v h => (symm u v).symm.trans h⟩
  loopless := ⟨fun u h => Bool.false_ne_true ((loop u).symm.trans h)⟩

private theorem sortedEdgeCount {n : ℕ} (adj : Fin n → Fin n → Bool)
    (loop : ∀ u, adj u u = false) (symm : ∀ u v, adj u v = adj v u) :
    (Finset.univ.filter (fun e : Fin n × Fin n => e.1 < e.2 ∧ adj e.1 e.2 = true)).card ≤
      (graphOfBool adj loop symm).edgeFinset.card := by
  classical
  refine Finset.card_le_card_of_injOn (fun e => s(e.1, e.2)) ?_ ?_
  · intro e he
    exact SimpleGraph.mem_edgeFinset.mpr (Finset.mem_filter.mp he).2.2
  · intro e he f hf h
    rcases Sym2.mk_eq_mk_iff.mp h with rfl | hswap
    · rfl
    · have hl := (Finset.mem_filter.mp he).2.1
      have hr := (Finset.mem_filter.mp hf).2.1
      rw [hswap] at hl
      exact (not_lt_of_gt hr hl).elim

theorem target_bound : TuranK4FreeDensityBound (1/3) := by
  intro n adj loop symm hfree
  let G := graphOfBool adj loop symm
  have hf : G.CliqueFree (3 + 1) := by
    intro K hK
    exact hfree ⟨K,hK.card_eq,fun x hx y hy hn => hK.isClique hx hy hn⟩
  have he := hf.card_edgeFinset_le
  rw [Fintype.card_fin] at he
  have hn := SimpleGraph.mul_turanNumber_le (n:=n) (r:=3)
  have hd := (sortedEdgeCount adj loop symm).trans he
  have hs : (6:ℕ) * (Finset.univ.filter (fun e : Fin n × Fin n => e.1 < e.2 ∧ adj e.1 e.2 = true)).card ≤
      2 * n^2 := (Nat.mul_le_mul_left _ hd).trans hn
  have hf' : (6:ℝ) * ((Finset.univ.filter (fun e : Fin n × Fin n =>
      e.1 < e.2 ∧ adj e.1 e.2 = true)).card : ℝ) ≤ 2 * (n : ℝ)^2 := by exact_mod_cast hs
  linarith

theorem coefficient_floor (C : ℝ) (h : TuranK4FreeDensityBound C) : (1/3:ℝ) ≤ C := by
  let adj (a b : Fin 3) : Bool := decide (a ≠ b)
  have hf : ¬ ∃ K : Finset (Fin 3), K.card = 4 ∧
      ∀ u ∈ K, ∀ v ∈ K, u ≠ v → adj u v = true := by
    rintro ⟨K,hK,_⟩
    have hb := Finset.card_le_univ K
    simp at hb
    omega
  have hh := h 3 adj (fun a => by simp [adj]) (fun a b => by simp [adj, eq_comm]) hf
  have hc : (Finset.univ.filter (fun e : Fin 3 × Fin 3 => e.1 < e.2 ∧ adj e.1 e.2 = true)).card = 3 := by decide
  rw [hc] at hh
  norm_num at hh
  linarith

#print axioms coefficient_floor

#print axioms target_bound

end SharpBounds
