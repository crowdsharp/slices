/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/tu/b48-turan-k3-mantel-n10/ (exclude .lake/) -/

import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

open Classical

namespace SharpBounds

/-- Airtight Mathlib-bound spec for `ex(10, K_3) ≤ C`:
    every simple `K_3`-free graph on `Fin 10` has at most `C` undirected edges. -/
def target_pred (C : ℝ) : Prop :=
  ∀ adj : Fin 10 → Fin 10 → Bool,
    (∀ u : Fin 10, adj u u = false) →
    (∀ u v : Fin 10, adj u v = adj v u) →
    (¬ ∃ S : Finset (Fin 10), S.card = 3 ∧
      ∀ x ∈ S, ∀ y ∈ S, x ≠ y → adj x y = true) →
    ((Finset.univ.filter (fun p : Fin 10 × Fin 10 => adj p.1 p.2 = true)).card : ℝ) ≤ 2 * C

private abbrev graphOfBool {n : ℕ} (adj : Fin n → Fin n → Bool)
    (loop : ∀ u, adj u u = false) (symm : ∀ u v, adj u v = adj v u) : SimpleGraph (Fin n) where
  Adj u v := adj u v = true
  symm := ⟨fun u v h => (symm u v).symm.trans h⟩
  loopless := ⟨fun u h => Bool.false_ne_true ((loop u).symm.trans h)⟩

private theorem ordered_card {n : ℕ} (adj : Fin n → Fin n → Bool)
    (loop : ∀ u, adj u u = false) (symm : ∀ u v, adj u v = adj v u) :
    (Finset.univ.filter (fun p : Fin n × Fin n => adj p.1 p.2 = true)).card =
      2 * (graphOfBool adj loop symm).edgeFinset.card := by
  classical
  let G := graphOfBool adj loop symm
  change _ = 2 * G.edgeFinset.card
  rw [← G.sum_degrees_eq_twice_card_edges, ← Finset.univ_product_univ, Finset.card_filter,
    Finset.sum_product]
  apply Finset.sum_congr rfl
  intro v _
  rw [SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter, Finset.card_filter]


theorem target_bound : target_pred 25 := by
  intro adj loop symm noclique
  let G := graphOfBool adj loop symm
  have hfree : G.CliqueFree (2 + 1) := by
    intro s hs
    exact noclique ⟨s, hs.card_eq, fun x hx y hy hxy => hs.isClique hx hy hxy⟩
  have hb := hfree.card_edgeFinset_le
  rw [Fintype.card_fin, SimpleGraph.turanNumber_two] at hb
  have he : G.edgeFinset.card ≤ 25 := hb
  rw [ordered_card adj loop symm]
  push_cast
  have hreal : (G.edgeFinset.card : ℝ) ≤ 25 := by exact_mod_cast he
  exact mul_le_mul_of_nonneg_left hreal (by norm_num)

#print axioms target_bound

end SharpBounds
