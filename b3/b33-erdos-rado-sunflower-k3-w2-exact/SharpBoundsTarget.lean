import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.NormNum.Basic

namespace SharpBounds

/-- Exact Erdős–Rado 3-Petal 2-Uniform Sunflower Threshold f(2, 3) = C (`min {m : every family of m distinct 2-sets contains 3 pairwise-disjoint or 3 core-1 sets} = C = 5`). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ (V : Type) [DecidableEq V] (F : Finset (Finset V)), (∀ s ∈ F, s.card = 2) → C ≤ (F.card : ℝ) → ∃ S ⊆ F, S.card = 3 ∧ ∃ core : Finset V, ∀ A ∈ S, ∀ B ∈ S, A ≠ B → A ∩ B = core

private def twoTriangles : Finset (Finset (Fin 6)) :=
  {{0, 1}, {0, 2}, {1, 2}, {3, 4}, {3, 5}, {4, 5}}

private theorem twoTriangles_uniform : ∀ e ∈ twoTriangles, e.card = 2 := by decide +kernel

private theorem twoTriangles_card : twoTriangles.card = 6 := by decide +kernel

private theorem twoTriangles_intersections :
    ∀ S ∈ twoTriangles.powersetCard 3,
      ∃ A ∈ S, ∃ B ∈ S, ∃ D ∈ S, A ≠ B ∧ A ≠ D ∧ A ∩ B ≠ A ∩ D := by
  decide +kernel

/-- Two disjoint triangles rule out every threshold at most six. -/
theorem no_threshold_at_most_six {C : ℝ} (hC : C ≤ 6) : ¬ target_pred C := by
  intro h
  have hcard : C ≤ (twoTriangles.card : ℝ) := by simpa only [twoTriangles_card, Nat.cast_ofNat] using hC
  obtain ⟨S, hSub, hSize, core, hcore⟩ := h.2 (Fin 6) twoTriangles twoTriangles_uniform hcard
  obtain ⟨A, hA, B, hB, D, hD, hAB, hAD, hne⟩ :=
    twoTriangles_intersections S (Finset.mem_powersetCard.mpr ⟨hSub, hSize⟩)
  exact hne ((hcore A hA B hB hAB).trans (hcore A hA D hD hAD).symm)

private def incident {V : Type} [DecidableEq V] (F : Finset (Finset V)) (v : V) :=
  F.filter (fun e => v ∈ e)

private theorem common_vertex_intersection {V : Type} [DecidableEq V]
    {A B : Finset V} {v : V} (hA : A.card = 2) (hB : B.card = 2)
    (hvA : v ∈ A) (hvB : v ∈ B) (hne : A ≠ B) : A ∩ B = {v} := by
  have hsmall : (A ∩ B).card < 2 := by
    by_contra! h
    have heqA : A ∩ B = A := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (hA ▸ h)
    have heqB : A ∩ B = B := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (hB ▸ h)
    exact hne (heqA.symm.trans heqB)
  apply Eq.symm
  apply Finset.eq_of_subset_of_card_le
  · simp [hvA, hvB]
  · simpa only [Finset.card_singleton] using (show (A ∩ B).card ≤ 1 by omega)

private theorem remove_intersecting {V : Type} [DecidableEq V]
    {F : Finset (Finset V)} {e : Finset V} (he : e ∈ F) (he₂ : e.card = 2)
    (hdeg : ∀ v, (incident F v).card ≤ 2) :
    F.card ≤ (F.filter (Disjoint e)).card + 3 := by
  obtain ⟨u, v, _, huv⟩ := Finset.card_eq_two.mp he₂
  let I := incident F u
  let J := incident F v
  have hs : I ∪ J ⊆ F := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hu : I.card ≤ 2 := hdeg u
  have hv : J.card ≤ 2 := hdeg v
  have heEnds : u ∈ e ∧ v ∈ e := by simp [huv]
  have heIJ : e ∈ I ∩ J := by simp [I, J, incident, he, heEnds.1, heEnds.2]
  have hI : 1 ≤ (I ∩ J).card := Finset.one_le_card.mpr ⟨e, heIJ⟩
  have hU := Finset.card_union_add_card_inter I J
  have hEq : F \ (I ∪ J) = F.filter (Disjoint e) := by
    ext f
    by_cases hf : f ∈ F <;>
      simp [hf, I, J, incident, huv, Finset.disjoint_insert_left, Finset.disjoint_singleton_left]
  have h := Finset.card_sdiff_add_card_eq_card hs
  rw [hEq] at h
  omega

private theorem distinct_of_disjoint {V : Type} [DecidableEq V] {A B : Finset V}
    (hA : A.card = 2) (h : Disjoint A B) : A ≠ B := by
  rintro rfl
  have hb : A = ∅ := by simpa using Finset.disjoint_iff_inter_eq_empty.mp h
  simp [hb] at hA

/-- The threshold is attained at seven. Without a three-edge star, an edge meets at most
three edges including itself, so two greedy deletions leave an edge for a three-edge matching. -/
theorem threshold_seven : target_pred 7 := by
  refine ⟨by norm_num, ?_⟩
  intro V inst F huniform hF
  have hseven : 7 ≤ F.card := by exact_mod_cast hF
  by_cases hstar : ∃ v, 3 ≤ (incident F v).card
  · obtain ⟨v, hv⟩ := hstar
    obtain ⟨S, hSi, hS⟩ := Finset.exists_subset_card_eq hv
    have hSF : S ⊆ F := hSi.trans (Finset.filter_subset _ _)
    refine ⟨S, hSF, hS, {v}, ?_⟩
    intro A hA B hB hAB
    exact common_vertex_intersection (huniform A (hSF hA)) (huniform B (hSF hB))
      (Finset.mem_filter.mp (hSi hA)).2 (Finset.mem_filter.mp (hSi hB)).2 hAB
  · have hdegree (v : V) : (incident F v).card ≤ 2 := by
      have hn : ¬ 3 ≤ (incident F v).card := fun h => hstar ⟨v, h⟩
      omega
    obtain ⟨e, he⟩ := Finset.one_le_card.mp (show 1 ≤ F.card by omega)
    let F' := F.filter (Disjoint e)
    have hrem := remove_intersecting he (huniform e he) hdegree
    change F.card ≤ F'.card + 3 at hrem
    obtain ⟨f, hf⟩ := Finset.one_le_card.mp (show 1 ≤ F'.card by omega)
    have hfF : f ∈ F := (Finset.mem_filter.mp hf).1
    have hef : Disjoint e f := (Finset.mem_filter.mp hf).2
    have hdegree' (v : V) : (incident F' v).card ≤ 2 :=
      (Finset.card_le_card (fun _ hi => Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).1, (Finset.mem_filter.mp hi).2⟩)).trans (hdegree v)
    let F'' := F'.filter (Disjoint f)
    have hrem' := remove_intersecting hf (huniform f hfF) hdegree'
    change F'.card ≤ F''.card + 3 at hrem'
    obtain ⟨g, hg⟩ := Finset.one_le_card.mp (show 1 ≤ F''.card by omega)
    have hg' : g ∈ F' := (Finset.mem_filter.mp hg).1
    have hgF : g ∈ F := (Finset.mem_filter.mp hg').1
    have heg : Disjoint e g := (Finset.mem_filter.mp hg').2
    have hfg : Disjoint f g := (Finset.mem_filter.mp hg).2
    have hef' := distinct_of_disjoint (huniform e he) hef
    have heg' := distinct_of_disjoint (huniform e he) heg
    have hfg' := distinct_of_disjoint (huniform f hfF) hfg
    refine ⟨{e, f, g}, ?_, ?_, ∅, ?_⟩
    · simp [Finset.insert_subset_iff, he, hfF, hgF]
    · simp [Finset.card_insert_of_notMem, hef', heg', hfg']
    · intro A hA B hB hAB
      simp only [Finset.mem_insert, Finset.mem_singleton] at hA hB
      rcases hA with hA | hA | hA <;> rcases hB with hB | hB | hB <;> subst A <;> subst B <;>
        first
        | contradiction
        | exact Finset.disjoint_iff_inter_eq_empty.mp hef
        | exact Finset.disjoint_iff_inter_eq_empty.mp hef.symm
        | exact Finset.disjoint_iff_inter_eq_empty.mp heg
        | exact Finset.disjoint_iff_inter_eq_empty.mp heg.symm
        | exact Finset.disjoint_iff_inter_eq_empty.mp hfg
        | exact Finset.disjoint_iff_inter_eq_empty.mp hfg.symm

/-- The locked predicate admits exactly the real thresholds strictly above six. -/
theorem threshold_iff (C : ℝ) : target_pred C ↔ 6 < C := by
  constructor
  · intro h
    exact lt_of_not_ge (fun hle => no_threshold_at_most_six hle h)
  · intro h
    refine ⟨lt_trans (by norm_num) h, ?_⟩
    intro V inst F huniform hF
    have hcard : (6 : ℝ) < (F.card : ℝ) := h.trans_le hF
    have hnat : 6 < F.card := by exact_mod_cast hcard
    exact threshold_seven.2 V F huniform (by exact_mod_cast (show 7 ≤ F.card by omega))

theorem target_bound : target_pred (7 / 1) := by
  simpa only [div_one] using threshold_seven

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.no_threshold_at_most_six

set_option pp.fullNames true in
#print axioms SharpBounds.threshold_seven

set_option pp.fullNames true in
#print axioms SharpBounds.threshold_iff

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
