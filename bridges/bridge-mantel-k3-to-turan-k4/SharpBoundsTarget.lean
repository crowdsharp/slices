/- CrowdSharp V8.88.0 — Locked Parametric Transfer Bridge Specification
   Bridge:   bridge-mantel-k3-to-turan-k4 (mantel-triangle-free-density -> turan-k4-free-density)
   Formula:  C_K4 = 1 / (4 - 4 * u)  (1/4 -> 1/3)
   Toolchain: leanprover/lean4:v4.36.0 (--trust=0, zero sorry)
-/
import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
import Mathlib.Basic.Real.Basic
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

private theorem exact_turan_k4 : TuranK4FreeDensityBound (1/3) := by
  intro n adj loop symm hfree
  let G := graphOfBool adj loop symm
  have hf : G.CliqueFree (3 + 1) := fun K hK =>
    hfree ⟨K,hK.card_eq,fun x hx y hy hn => hK.isClique hx hy hn⟩
  have he := hf.card_edgeFinset_le
  rw [Fintype.card_fin] at he
  have hn := SimpleGraph.mul_turanNumber_le (n:=n) (r:=3)
  have hd := (sortedEdgeCount adj loop symm).trans he
  have hs : (6:ℕ) * (Finset.univ.filter (fun e : Fin n × Fin n => e.1 < e.2 ∧ adj e.1 e.2 = true)).card ≤
      2 * n^2 := (Nat.mul_le_mul_left _ hd).trans hn
  have hf' : (6:ℝ) * ((Finset.univ.filter (fun e : Fin n × Fin n =>
      e.1 < e.2 ∧ adj e.1 e.2 = true)).card : ℝ) ≤ 2 * (n : ℝ)^2 := by exact_mod_cast hs
  linarith only [hf']

/- Boolean-graph adapter from CrowdSharp record 50689 by albenweeks. -/

/-- Locked transfer bridge predicate connecting `mantel-triangle-free-density` to `turan-k4-free-density`. -/
def target_bound : Prop :=
  ∀ (u : ℝ), u < 1 →
    (∀ (n : ℕ) (adj : Fin n → Fin n → Bool),
      (∀ a : Fin n, adj a a = false) →
      (∀ a b : Fin n, adj a b = adj b a) →
      (¬ ∃ a b c : Fin n, adj a b = true ∧ adj b c = true ∧ adj a c = true) →
      (((Finset.univ.filter (fun e : Fin n × Fin n => e.1 < e.2 ∧ adj e.1 e.2 = true)).card : ℝ)) ≤
        u * ((n : ℝ) ^ 2)) →
    (∀ (n : ℕ) (adj : Fin n → Fin n → Bool),
      (∀ a : Fin n, adj a a = false) →
      (∀ a b : Fin n, adj a b = adj b a) →
      (¬ ∃ K : Finset (Fin n), K.card = 4 ∧ ∀ a ∈ K, ∀ b ∈ K, a ≠ b → adj a b = true) →
      (((Finset.univ.filter (fun e : Fin n × Fin n => e.1 < e.2 ∧ adj e.1 e.2 = true)).card : ℝ)) ≤
        (1 / (4 - 4 * u)) * ((n : ℝ) ^ 2))

theorem target_bridge : target_bound := by
  intro u hu hMantel n adj loop symm hfree
  let edge (x y : Fin 2) : Bool := decide (x ≠ y)
  have htriangle : ¬ ∃ a b c : Fin 2, edge a b = true ∧ edge b c = true ∧ edge a c = true := by
    decide
  have hm := hMantel 2 edge (fun a => by simp [edge]) (fun a b => by simp [edge,eq_comm]) htriangle
  have he : (Finset.univ.filter (fun e : Fin 2 × Fin 2 => e.1 < e.2 ∧ edge e.1 e.2 = true)).card = 1 :=
    by decide
  rw [he] at hm
  norm_num at hm
  have hcoef : (1/3 : ℝ) ≤ 1 / (4 - 4*u) := by
    apply (le_div_iff₀ (by linarith only [hu])).2
    linarith only [hm]
  exact (exact_turan_k4 n adj loop symm hfree).trans
    (mul_le_mul_of_nonneg_right hcoef (sq_nonneg _))

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bridge
