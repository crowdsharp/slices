import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Dynamics.PeriodicPts.Defs

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_bermond_thomassen_k1_outdegree1_dicycle/ -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Bermond–Thomassen k = 1 Base Case (Minimum Out-Degree δ⁺(D) ≥ 1 Forces a Directed Cycle) (`lemma-bermond-thomassen-k1-outdegree1-dicycle`): Following any out-neighbor walk v₀ → v₁ → … → v_n in an n-vertex loopless digraph forces a first repeated vertex v_a = v_b (a < b, b − a ≥ 2), yielding a simple directed cycle. -/
def lemma_bermond_thomassen_k1_outdegree1_dicycle_spec : Prop :=
  ∀ (n : ℕ) (D : Fin n → Fin n → Prop),
    1 ≤ n →
    (∀ u : Fin n, ¬ D u u) →
    (∀ u : Fin n, 1 ≤ (Finset.univ.filter (fun v : Fin n => D u v)).card) →
    ∃ (m : ℕ) (c : Fin m → Fin n),
      2 ≤ m ∧ Function.Injective c ∧
      ∀ j : Fin m, ∃ j' : Fin m, j'.val = (j.val + 1) % m ∧ D (c j) (c j')

theorem target_lemma : lemma_bermond_thomassen_k1_outdegree1_dicycle_spec := by
  intro n D hn hloop hdeg
  classical
  have hex (u : Fin n) : ∃ v, D u v := by
    obtain ⟨v,hv⟩ := Finset.card_pos.mp (hdeg u)
    exact ⟨v,(Finset.mem_filter.mp hv).2⟩
  let f (u : Fin n) := Classical.choose (hex u)
  have hf (u : Fin n) : D u (f u) := Classical.choose_spec (hex u)
  let x : Fin n := ⟨0, by omega⟩
  let g (i : Fin (n+1)) := (f^[i.val]) x
  have hnot : ¬ Function.Injective g := by
    intro h
    have hc := Fintype.card_le_of_injective g h
    simp only [Fintype.card_fin] at hc
    omega
  obtain ⟨i,j,he,hne⟩ : ∃ i j, g i = g j ∧ i ≠ j := by
    by_contra! hh
    exact hnot (fun _ _ h => hh _ _ h)
  have hper (i j : Fin (n+1)) (hij : i < j) (he : g i = g j) :
      ∃ z, z ∈ Function.periodicPts f := by
    refine ⟨g i, Function.mk_mem_periodicPts (n := j.val-i.val) (by omega) ?_⟩
    change (f^[j.val-i.val]) ((f^[i.val]) x) = g i
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel (Fin.le_iff_val_le_val.mp hij.le)]
    exact he.symm
  obtain ⟨z,hz⟩ : ∃ z, z ∈ Function.periodicPts f := by
    rcases lt_or_gt_of_ne hne with hh | hh
    · exact hper i j hh he
    · exact hper j i hh he.symm
  let m := Function.minimalPeriod f z
  have hm : 0 < m := Function.minimalPeriod_pos_of_mem_periodicPts hz
  have hm2 : 2 ≤ m := by
    by_contra! hm'
    have h1 : m = 1 := by omega
    have hfix : f z = z := Function.minimalPeriod_eq_one_iff_isFixedPt.mp h1
    have hr := hf z
    rw [hfix] at hr
    exact hloop z hr
  let c (i : Fin m) := (f^[i.val]) z
  refine ⟨m,c,hm2,?_ ,?_⟩
  · intro i j h
    exact Fin.ext (Function.iterate_injOn_Iio_minimalPeriod i.isLt j.isLt h)
  · intro j
    refine ⟨⟨(j.val+1)%m, Nat.mod_lt _ hm⟩, rfl, ?_⟩
    change D ((f^[j.val]) z) ((f^[(j.val+1)%m]) z)
    rw [Function.iterate_mod_minimalPeriod_eq, Function.iterate_succ_apply']
    exact hf _

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
