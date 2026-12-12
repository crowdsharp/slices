import Mathlib.Basic.Real.Basic
import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

private theorem oriented_edges_le_turan {n r : ℕ} (adj : Fin n → Fin n → Bool)
    (hloop : ∀ v, adj v v = false) (hsym : ∀ v w, adj v w = adj w v)
    (hfree : ¬ ∃ S : Finset (Fin n), S.card = r+1 ∧
        ∀ x ∈ S, ∀ y ∈ S, x ≠ y → adj x y = true) :
    (Finset.univ.filter (fun p : Fin n × Fin n => adj p.1 p.2 = true)).card ≤
      2*SimpleGraph.turanNumber n r := by
  classical
  let G : SimpleGraph (Fin n) := SimpleGraph.mk'
    ⟨adj, hsym, fun v => by simp only [hloop, Bool.false_eq_true, not_false_eq_true]⟩
  have hG : ∀ u v, G.Adj u v ↔ adj u v = true := fun u v => Iff.rfl
  have cf : G.CliqueFree (r+1) := by
    intro S hS
    exact hfree ⟨S,hS.card_eq,fun u hu v hv huv => (hG _ _).mp (hS.isClique hu hv huv)⟩
  let F := Finset.univ.filter (fun p : Fin n × Fin n => adj p.1 p.2 = true)
  let e : G.Dart ≃ F :=
    { toFun := fun d => ⟨d.toProd, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hG _ _).mp d.adj⟩⟩
      invFun := fun d => ⟨d.val,(hG _ _).mpr (Finset.mem_filter.mp d.property).2⟩
      left_inv := fun d => SimpleGraph.Dart.ext _ _ rfl
      right_inv := fun d => Subtype.ext rfl }
  have hcard : Fintype.card G.Dart = F.card := (Fintype.card_congr e).trans (Fintype.card_coe F)
  rw [G.dart_card_eq_twice_card_edges] at hcard
  rw [← hcard]
  apply Nat.mul_le_mul_left
  simpa only [Fintype.card_fin] using cf.card_edgeFinset_le

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under ma/b54-mantel-turan-n8/ (exclude .lake/) -/


open Classical

namespace SharpBounds

/-- Airtight Mathlib-bound spec for `ex(8, K_3) ≤ C`:
    every simple `K_3`-free graph on `Fin 8` has at most `C` undirected edges. -/
def target_pred (C : ℝ) : Prop :=
  ∀ adj : Fin 8 → Fin 8 → Bool,
    (∀ u, adj u u = false) → (∀ u v, adj u v = adj v u) →
    (¬ ∃ S : Finset (Fin 8), S.card = 3 ∧ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → adj x y = true) →
    ((Finset.univ.filter (fun p : Fin 8 × Fin 8 => adj p.1 p.2 = true)).card : ℝ) ≤ 2 * C

theorem target_bound : target_pred (16) := by
  intro adj hloop hsym hfree
  have hh := oriented_edges_le_turan (r := 2) adj hloop hsym hfree
  norm_num [SimpleGraph.turanNumber_eq] at hh ⊢
  exact_mod_cast hh

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
