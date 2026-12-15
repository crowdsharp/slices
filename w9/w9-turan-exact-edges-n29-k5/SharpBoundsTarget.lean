import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under w9/w9-turan-exact-edges-n29-k5/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Locked CrowdSharp Wave 9 Constant Specification (`w9-turan-exact-edges-n29-k5` — Extremal Graph Theory · Exact Turán Numbers):
    Exact Turán K_5-Free Maximum Edge Number ex(29, K_5) = 315.
    Pál Turán's (1941) exact maximum edge count T(29, 4) = 315 for K_5-free graphs on 29 vertices, strictly below the continuous Motzkin–Straus density envelope (1 − 1/4)·29²/2 = 2523/8. -/
def target_pred (C : ℝ) : Prop :=
  ∀ (E : Finset (Fin 29 × Fin 29)),
    (∀ e ∈ E, e.1 < e.2) →
    (∀ K : Finset (Fin 29), K.card = 5 → ∃ u ∈ K, ∃ v ∈ K, u < v ∧ (u, v) ∉ E) →
    (E.card : ℝ) ≤ C

theorem target_bound : target_pred (315) := by

  classical
  intro E hE hK
  let G : SimpleGraph (Fin 29) :=
    { Adj := fun u v => (u, v) ∈ E ∨ (v, u) ∈ E,
       symm := ⟨fun _ _ => Or.symm⟩,
       loopless := ⟨fun u h => h.elim (fun h => (lt_irrefl u) (hE _ h))
                                     (fun h => (lt_irrefl u) (hE _ h))⟩ }
  have cf : G.CliqueFree (4 + 1) := by
    intro K h
    obtain ⟨u, hu, v, hv, huv, he⟩ := hK K h.card_eq
    have ha : G.Adj u v := h.isClique hu hv (ne_of_lt huv)
    exact ha.elim he (fun hr => (not_lt_of_ge huv.le) (hE _ hr))
  have hcard : E.card ≤ G.edgeFinset.card := by
    refine Finset.card_le_card_of_injOn
      (fun e : Fin 29 × Fin 29 => s(e.1, e.2)) ?_ ?_
    · intro e he
      exact SimpleGraph.mem_edgeFinset.mpr ((SimpleGraph.mem_edgeSet (G := G)).mpr (Or.inl he))
    · intro e he f hf h
      rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Prod.ext h1 h2
      · have hlt := hE _ he
        have hgt := hE _ hf
        rw [h1, h2] at hlt
        exact ((not_lt_of_ge hlt.le) hgt).elim
  have hb := SimpleGraph.CliqueFree.card_edgeFinset_le cf
  norm_num [Fintype.card_fin, SimpleGraph.turanNumber_eq, Nat.choose_two_right] at hb
  exact_mod_cast hcard.trans hb

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
