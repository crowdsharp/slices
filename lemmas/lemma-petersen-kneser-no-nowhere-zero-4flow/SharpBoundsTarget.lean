/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_petersen_kneser_no_nowhere_zero_4flow/ -/

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Petersen Graph KG(5, 2) Obstruction Lemma (Bridgeless Cubic Graph Admitting No Nowhere-Zero 4-Flow) (`lemma-petersen-kneser-no-nowhere-zero-4flow`): For a cubic graph, a nowhere-zero 4-flow (equivalently Z₂ × Z₂-flow) is equivalent to a proper 3-edge-coloring (Tait coloring), which the 10-vertex Petersen graph KG(5, 2) lacks. -/
def petersenAdj (u v : {S : Finset (Fin 5) // S.card = 2}) : Prop :=
  Disjoint u.val v.val

def lemma_petersen_kneser_no_nowhere_zero_4flow_spec : Prop :=
  ¬ ∃ f : {S : Finset (Fin 5) // S.card = 2} → {S : Finset (Fin 5) // S.card = 2} → ℤ,
      (∀ u v, f u v = - f v u) ∧
      (∀ u v, ¬ petersenAdj u v → f u v = 0) ∧
      (∀ u v, petersenAdj u v → 1 ≤ |f u v| ∧ |f u v| < 4) ∧
      (∀ u, (∑ v, f u v) = 0)

private abbrev Vertex := {S : Finset (Fin 5) // S.card = 2}

private def vertex (i : Fin 10) : Vertex :=
  match i.val with
  | 0 => ⟨{0,1}, by decide⟩
  | 1 => ⟨{0,2}, by decide⟩
  | 2 => ⟨{0,3}, by decide⟩
  | 3 => ⟨{0,4}, by decide⟩
  | 4 => ⟨{1,2}, by decide⟩
  | 5 => ⟨{1,3}, by decide⟩
  | 6 => ⟨{1,4}, by decide⟩
  | 7 => ⟨{2,3}, by decide⟩
  | 8 => ⟨{2,4}, by decide⟩
  | 9 => ⟨{3,4}, by decide⟩
  | _ => ⟨{3,4}, by decide⟩

private def neighbor (i : Fin 10) (j : Fin 3) : Fin 10 :=
  match i.val, j.val with
  | 0, 0 => 7
  | 0, 1 => 8
  | 0, 2 => 9
  | 1, 0 => 5
  | 1, 1 => 6
  | 1, 2 => 9
  | 2, 0 => 4
  | 2, 1 => 6
  | 2, 2 => 8
  | 3, 0 => 4
  | 3, 1 => 5
  | 3, 2 => 7
  | 4, 0 => 2
  | 4, 1 => 3
  | 4, 2 => 9
  | 5, 0 => 1
  | 5, 1 => 3
  | 5, 2 => 8
  | 6, 0 => 1
  | 6, 1 => 2
  | 6, 2 => 7
  | 7, 0 => 0
  | 7, 1 => 3
  | 7, 2 => 6
  | 8, 0 => 0
  | 8, 1 => 2
  | 8, 2 => 5
  | 9, 0 => 0
  | 9, 1 => 1
  | 9, 2 => 4
  | _, _ => 0

private theorem adj_table : ∀ i j, Disjoint (vertex i).val (vertex j).val ↔
    ∃ k, neighbor i k = j := by decide +kernel

private theorem row_inj : ∀ (i : Fin 10) (j k : Fin 3), neighbor i j = neighbor i k → j = k := by
  decide +kernel

private theorem vertex_inj : Function.Injective vertex := by
  change ∀ i j, vertex i = vertex j → i = j
  decide +kernel

private theorem vertex_bij : Function.Bijective vertex := by
  apply (Fintype.bijective_iff_injective_and_card _).2
  refine ⟨vertex_inj, ?_⟩
  rw [Fintype.card_fin, Fintype.card_subtype]
  have h : (Finset.univ.filter (fun S : Finset (Fin 5) => S.card = 2)) =
      (Finset.univ : Finset (Fin 5)).powersetCard 2 := by
    ext S
    simp [Finset.mem_powersetCard]
  rw [h, Finset.card_powersetCard]
  decide

private def evenFlag (x : ℤ) : Bool := decide (x % 2 = 0)

private def oneEven (x y z : Bool) : Prop :=
  (x = true ∧ y = false ∧ z = false) ∨
  (x = false ∧ y = true ∧ z = false) ∨
  (x = false ∧ y = false ∧ z = true)

private instance (x y z : Bool) : Decidable (oneEven x y z) := by
  unfold oneEven
  infer_instance

private theorem cubic_even {x y z : ℤ} (h : x+y+z=0)
    (hx : -4 < x ∧ x < 4 ∧ x ≠ 0) (hy : -4 < y ∧ y < 4 ∧ y ≠ 0)
    (hz : -4 < z ∧ z < 4 ∧ z ≠ 0) :
    oneEven (evenFlag x) (evenFlag y) (evenFlag z) := by
  simp only [oneEven, evenFlag, decide_eq_true_eq, decide_eq_false_iff_not]
  omega

private theorem odd_turn {x y z : ℤ} (h : x+y+z=0)
    (_hx : -4 < x ∧ x < 4 ∧ x ≠ 0) (_hy : -4 < y ∧ y < 4 ∧ y ≠ 0)
    (hz : -4 < z ∧ z < 4 ∧ z ≠ 0) (ox : x%2=1) (oy : y%2=1) :
    x%4 = y%4 := by omega

private theorem odd_cycle_table :
    ∀ e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 : Bool,
    oneEven e0 e1 e2 →
    oneEven e3 e4 e5 →
    oneEven e6 e7 e8 →
    oneEven e9 e10 e11 →
    oneEven e6 e9 e12 →
    oneEven e3 e10 e13 →
    oneEven e4 e7 e14 →
    oneEven e0 e11 e14 →
    oneEven e1 e8 e13 →
    oneEven e2 e5 e12 →
    (e1 = false ∧ e13 = false ∧ e3 = false ∧ e5 = false ∧ e2 = false) ∨
    (e0 = false ∧ e14 = false ∧ e4 = false ∧ e5 = false ∧ e2 = false) ∨
    (e1 = false ∧ e8 = false ∧ e6 = false ∧ e12 = false ∧ e2 = false) ∨
    (e0 = false ∧ e14 = false ∧ e7 = false ∧ e8 = false ∧ e1 = false) ∨
    (e0 = false ∧ e11 = false ∧ e10 = false ∧ e13 = false ∧ e1 = false) ∨
    (e0 = false ∧ e11 = false ∧ e9 = false ∧ e12 = false ∧ e2 = false) := by
  intro e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  cases e0
  · cases e1
    · cases e2
      · simp [oneEven] at h0
      · cases e5
        · cases e12
          · cases e3
            · cases e4
              · simp [oneEven] at h1
              · cases e14
                · cases e7
                  · cases e6
                    · cases e8
                      · simp [oneEven] at h2
                      · cases e13
                        · cases e9
                          · simp [oneEven] at h4
                          · cases e10
                            · simp [oneEven] at h5
                            · simp [oneEven] at h3
                        · simp [oneEven] at h8
                    · cases e8
                      · simp
                      · simp [oneEven] at h2
                  · simp [oneEven] at h6
                · simp [oneEven] at h6
            · cases e4
              · cases e13
                · cases e10
                  · cases e8
                    · simp [oneEven] at h8
                    · cases e6
                      · cases e7
                        · cases e9
                          · simp [oneEven] at h4
                          · cases e11
                            · simp
                            · simp [oneEven] at h3
                        · simp [oneEven] at h2
                      · simp [oneEven] at h2
                  · simp [oneEven] at h5
                · simp [oneEven] at h5
              · simp [oneEven] at h1
          · simp [oneEven] at h9
        · simp [oneEven] at h9
    · cases e2
      · cases e8
        · cases e13
          · cases e3
            · cases e5
              · cases e4
                · simp [oneEven] at h1
                · cases e7
                  · cases e14
                    · cases e6
                      · simp [oneEven] at h2
                      · cases e12
                        · simp [oneEven] at h9
                        · simp [oneEven] at h4
                    · simp [oneEven] at h6
                  · simp [oneEven] at h6
              · cases e4
                · cases e12
                  · cases e6
                    · cases e7
                      · simp [oneEven] at h2
                      · cases e14
                        · cases e9
                          · simp [oneEven] at h4
                          · cases e10
                            · simp [oneEven] at h5
                            · simp [oneEven] at h3
                        · simp [oneEven] at h6
                    · cases e7
                      · cases e9
                        · cases e10
                          · simp [oneEven] at h5
                          · cases e11
                            · simp
                            · simp [oneEven] at h3
                        · simp [oneEven] at h4
                      · simp [oneEven] at h2
                  · simp [oneEven] at h9
                · simp [oneEven] at h1
            · cases e5
              · cases e4
                · cases e10
                  · cases e7
                    · cases e14
                      · simp [oneEven] at h6
                      · cases e11
                        · cases e6
                          · simp [oneEven] at h2
                          · cases e9
                            · simp [oneEven] at h3
                            · simp [oneEven] at h4
                        · simp [oneEven] at h7
                    · cases e14
                      · simp
                      · simp [oneEven] at h6
                  · simp [oneEven] at h5
                · simp [oneEven] at h1
              · simp [oneEven] at h1
          · simp [oneEven] at h8
        · simp [oneEven] at h8
      · simp [oneEven] at h0
  · cases e1
    · cases e2
      · cases e11
        · cases e14
          · cases e4
            · cases e5
              · cases e3
                · simp [oneEven] at h1
                · cases e10
                  · cases e13
                    · cases e7
                      · simp [oneEven] at h6
                      · cases e8
                        · simp [oneEven] at h8
                        · simp [oneEven] at h2
                    · simp [oneEven] at h5
                  · simp [oneEven] at h5
              · cases e3
                · cases e12
                  · cases e7
                    · simp [oneEven] at h6
                    · cases e6
                      · cases e8
                        · simp
                        · simp [oneEven] at h2
                      · simp [oneEven] at h2
                  · simp [oneEven] at h9
                · simp [oneEven] at h1
            · cases e5
              · cases e3
                · cases e7
                  · cases e8
                    · cases e13
                      · simp [oneEven] at h8
                      · cases e10
                        · cases e6
                          · simp [oneEven] at h2
                          · cases e9
                            · simp [oneEven] at h3
                            · simp [oneEven] at h4
                        · simp [oneEven] at h5
                    · cases e13
                      · simp
                      · simp [oneEven] at h8
                  · simp [oneEven] at h6
                · simp [oneEven] at h1
              · simp [oneEven] at h1
          · simp [oneEven] at h7
        · simp [oneEven] at h7
      · simp [oneEven] at h0
    · simp [oneEven] at h0

theorem target_lemma : lemma_petersen_kneser_no_nowhere_zero_4flow_spec := by
  rintro ⟨f,hanti,hzero,hmagnitude,hsum⟩
  let F (i j : Fin 10) := f (vertex i) (vertex j)
  have antisym (i j : Fin 10) : F i j = -F j i := hanti _ _
  have odd_reverse (i j : Fin 10) : F i j % 2 = 1 ↔ F j i % 2 = 1 := by
    have h := antisym i j
    omega
  have flag_reverse (i j : Fin 10) : evenFlag (F i j) = evenFlag (F j i) := by
    have h := antisym i j
    have he : F i j % 2 = 0 ↔ F j i % 2 = 0 := by omega
    simp [evenFlag,he]
  have hOdd (i j : Fin 10) (he : evenFlag (F i j) = false) : F i j % 2 = 1 := by
    simp only [evenFlag, decide_eq_false_iff_not] at he
    omega
  have hmag (i : Fin 10) (k : Fin 3) :
      -4 < F i (neighbor i k) ∧ F i (neighbor i k) < 4 ∧ F i (neighbor i k) ≠ 0 := by
    have hadj : petersenAdj (vertex i) (vertex (neighbor i k)) := (adj_table i _).2 ⟨k,rfl⟩
    have h := hmagnitude _ _ hadj
    have hb := abs_lt.mp h.2
    refine ⟨hb.1, hb.2, ?_⟩
    intro hz
    change 1 ≤ |F i (neighbor i k)| ∧ _ at h
    simp [hz] at h
  have hlocal (i : Fin 10) :
      F i (neighbor i 0) + F i (neighbor i 1) + F i (neighbor i 2) = 0 := by
    let vertices := Equiv.ofBijective vertex vertex_bij
    have hu : ∑ j : Fin 10, F i j = 0 :=
      (Fintype.sum_equiv vertices (F i) (f (vertex i)) (fun _ => rfl)).trans (hsum (vertex i))
    let E := Finset.univ.image (neighbor i)
    have heq : ∑ j ∈ E, F i j = ∑ j : Fin 10, F i j := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro j _ hj
      apply hzero
      intro ha
      obtain ⟨k,rfl⟩ := (adj_table i j).1 ha
      exact hj (Finset.mem_image_of_mem _ (Finset.mem_univ k))
    rw [← heq] at hu
    simpa only [E, Finset.sum_image (fun a _ b _ h => row_inj i a b h), Fin.sum_univ_three] using hu
  have ev (i : Fin 10) :
      oneEven (evenFlag (F i (neighbor i 0))) (evenFlag (F i (neighbor i 1)))
        (evenFlag (F i (neighbor i 2))) :=
    cubic_even (hlocal i) (hmag i 0) (hmag i 1) (hmag i 2)
  have turn (i j k : Fin 10) (hj : petersenAdj (vertex i) (vertex j))
      (hk : petersenAdj (vertex i) (vertex k)) (hjk : j ≠ k)
      (oj : F i j % 2 = 1) (ok : F i k % 2 = 1) : F i j % 4 = F i k % 4 := by
    obtain ⟨a, rfl⟩ := (adj_table i j).1 hj
    obtain ⟨b, rfl⟩ := (adj_table i k).1 hk
    have ha := hmag i 0
    have hb := hmag i 1
    have hc := hmag i 2
    have hs := hlocal i
    fin_cases a <;> fin_cases b
    · exact (hjk rfl).elim
    · change F i (neighbor i 0) % 2 = 1 at oj
      change F i (neighbor i 1) % 2 = 1 at ok
      change F i (neighbor i 0) % 4 = F i (neighbor i 1) % 4
      exact odd_turn (show F i (neighbor i 0) + F i (neighbor i 1) + F i (neighbor i 2) = 0 from
        calc
          _ = F i (neighbor i 0) + F i (neighbor i 1) + F i (neighbor i 2) := by ac_rfl
          _ = 0 := hs) ha hb hc oj ok
    · change F i (neighbor i 0) % 2 = 1 at oj
      change F i (neighbor i 2) % 2 = 1 at ok
      change F i (neighbor i 0) % 4 = F i (neighbor i 2) % 4
      exact odd_turn (show F i (neighbor i 0) + F i (neighbor i 2) + F i (neighbor i 1) = 0 from
        calc
          _ = F i (neighbor i 0) + F i (neighbor i 1) + F i (neighbor i 2) := by ac_rfl
          _ = 0 := hs) ha hc hb oj ok
    · change F i (neighbor i 1) % 2 = 1 at oj
      change F i (neighbor i 0) % 2 = 1 at ok
      change F i (neighbor i 1) % 4 = F i (neighbor i 0) % 4
      exact odd_turn (show F i (neighbor i 1) + F i (neighbor i 0) + F i (neighbor i 2) = 0 from
        calc
          _ = F i (neighbor i 0) + F i (neighbor i 1) + F i (neighbor i 2) := by ac_rfl
          _ = 0 := hs) hb ha hc oj ok
    · exact (hjk rfl).elim
    · change F i (neighbor i 1) % 2 = 1 at oj
      change F i (neighbor i 2) % 2 = 1 at ok
      change F i (neighbor i 1) % 4 = F i (neighbor i 2) % 4
      exact odd_turn (show F i (neighbor i 1) + F i (neighbor i 2) + F i (neighbor i 0) = 0 from
        calc
          _ = F i (neighbor i 0) + F i (neighbor i 1) + F i (neighbor i 2) := by ac_rfl
          _ = 0 := hs) hb hc ha oj ok
    · change F i (neighbor i 2) % 2 = 1 at oj
      change F i (neighbor i 0) % 2 = 1 at ok
      change F i (neighbor i 2) % 4 = F i (neighbor i 0) % 4
      exact odd_turn (show F i (neighbor i 2) + F i (neighbor i 0) + F i (neighbor i 1) = 0 from
        calc
          _ = F i (neighbor i 0) + F i (neighbor i 1) + F i (neighbor i 2) := by ac_rfl
          _ = 0 := hs) hc ha hb oj ok
    · change F i (neighbor i 2) % 2 = 1 at oj
      change F i (neighbor i 1) % 2 = 1 at ok
      change F i (neighbor i 2) % 4 = F i (neighbor i 1) % 4
      exact odd_turn (show F i (neighbor i 2) + F i (neighbor i 1) + F i (neighbor i 0) = 0 from
        calc
          _ = F i (neighbor i 0) + F i (neighbor i 1) + F i (neighbor i 2) := by ac_rfl
          _ = 0 := hs) hc hb ha oj ok
    · exact (hjk rfl).elim
  have h := odd_cycle_table (evenFlag (F 0 7)) (evenFlag (F 0 8)) (evenFlag (F 0 9)) (evenFlag (F 1 5)) (evenFlag (F 1 6)) (evenFlag (F 1 9)) (evenFlag (F 2 4)) (evenFlag (F 2 6)) (evenFlag (F 2 8)) (evenFlag (F 3 4)) (evenFlag (F 3 5)) (evenFlag (F 3 7)) (evenFlag (F 4 9)) (evenFlag (F 5 8)) (evenFlag (F 6 7))
    (show oneEven (evenFlag (F 0 7)) (evenFlag (F 0 8)) (evenFlag (F 0 9)) from by
      have h := ev 0
      change oneEven (evenFlag (F 0 7)) (evenFlag (F 0 8)) (evenFlag (F 0 9)) at h
      exact h)
    (show oneEven (evenFlag (F 1 5)) (evenFlag (F 1 6)) (evenFlag (F 1 9)) from by
      have h := ev 1
      change oneEven (evenFlag (F 1 5)) (evenFlag (F 1 6)) (evenFlag (F 1 9)) at h
      exact h)
    (show oneEven (evenFlag (F 2 4)) (evenFlag (F 2 6)) (evenFlag (F 2 8)) from by
      have h := ev 2
      change oneEven (evenFlag (F 2 4)) (evenFlag (F 2 6)) (evenFlag (F 2 8)) at h
      exact h)
    (show oneEven (evenFlag (F 3 4)) (evenFlag (F 3 5)) (evenFlag (F 3 7)) from by
      have h := ev 3
      change oneEven (evenFlag (F 3 4)) (evenFlag (F 3 5)) (evenFlag (F 3 7)) at h
      exact h)
    (show oneEven (evenFlag (F 2 4)) (evenFlag (F 3 4)) (evenFlag (F 4 9)) from by
      have h := ev 4
      change oneEven (evenFlag (F 4 2)) (evenFlag (F 4 3)) (evenFlag (F 4 9)) at h
      rw [flag_reverse 4 2] at h
      rw [flag_reverse 4 3] at h
      exact h)
    (show oneEven (evenFlag (F 1 5)) (evenFlag (F 3 5)) (evenFlag (F 5 8)) from by
      have h := ev 5
      change oneEven (evenFlag (F 5 1)) (evenFlag (F 5 3)) (evenFlag (F 5 8)) at h
      rw [flag_reverse 5 1] at h
      rw [flag_reverse 5 3] at h
      exact h)
    (show oneEven (evenFlag (F 1 6)) (evenFlag (F 2 6)) (evenFlag (F 6 7)) from by
      have h := ev 6
      change oneEven (evenFlag (F 6 1)) (evenFlag (F 6 2)) (evenFlag (F 6 7)) at h
      rw [flag_reverse 6 1] at h
      rw [flag_reverse 6 2] at h
      exact h)
    (show oneEven (evenFlag (F 0 7)) (evenFlag (F 3 7)) (evenFlag (F 6 7)) from by
      have h := ev 7
      change oneEven (evenFlag (F 7 0)) (evenFlag (F 7 3)) (evenFlag (F 7 6)) at h
      rw [flag_reverse 7 0] at h
      rw [flag_reverse 7 3] at h
      rw [flag_reverse 7 6] at h
      exact h)
    (show oneEven (evenFlag (F 0 8)) (evenFlag (F 2 8)) (evenFlag (F 5 8)) from by
      have h := ev 8
      change oneEven (evenFlag (F 8 0)) (evenFlag (F 8 2)) (evenFlag (F 8 5)) at h
      rw [flag_reverse 8 0] at h
      rw [flag_reverse 8 2] at h
      rw [flag_reverse 8 5] at h
      exact h)
    (show oneEven (evenFlag (F 0 9)) (evenFlag (F 1 9)) (evenFlag (F 4 9)) from by
      have h := ev 9
      change oneEven (evenFlag (F 9 0)) (evenFlag (F 9 1)) (evenFlag (F 9 4)) at h
      rw [flag_reverse 9 0] at h
      rw [flag_reverse 9 1] at h
      rw [flag_reverse 9 4] at h
      exact h)
  rcases h with h | h | h | h | h | h
  · rcases h with ⟨b0,b1,b2,b3,b4⟩
    have o0 : F 0 8 % 2 = 1 := hOdd 0 8 b0
    have r0 := (odd_reverse 8 0).2 o0
    have o1 : F 8 5 % 2 = 1 := (odd_reverse 8 5).2 (hOdd 5 8 b1)
    have r1 := (odd_reverse 5 8).2 o1
    have o2 : F 5 1 % 2 = 1 := (odd_reverse 5 1).2 (hOdd 1 5 b2)
    have r2 := (odd_reverse 1 5).2 o2
    have o3 : F 1 9 % 2 = 1 := hOdd 1 9 b3
    have r3 := (odd_reverse 9 1).2 o3
    have o4 : F 9 0 % 2 = 1 := (odd_reverse 9 0).2 (hOdd 0 9 b4)
    have r4 := (odd_reverse 0 9).2 o4
    have t0 := turn 8 0 5 (by unfold petersenAdj; decide) (by unfold petersenAdj; decide) (by decide) r0 o1
    have s0 := antisym 0 8
    have t1 := turn 5 8 1 (by unfold petersenAdj; decide) (by unfold petersenAdj; decide) (by decide) r1 o2
    have s1 := antisym 8 5
    have t2 := turn 1 5 9 (by unfold petersenAdj; decide) (by unfold petersenAdj; decide) (by decide) r2 o3
    have s2 := antisym 5 1
    have t3 := turn 9 1 0 (by unfold petersenAdj; decide) (by unfold petersenAdj; decide) (by decide) r3 o4
    have s3 := antisym 1 9
    have t4 := turn 0 9 8 (by unfold petersenAdj; decide) (by unfold petersenAdj; decide) (by decide) r4 o0
    have s4 := antisym 9 0
    omega
  · rcases h with ⟨b0,b1,b2,b3,b4⟩
    have o0 : F 0 7 % 2 = 1 := hOdd 0 7 b0
    have r0 := (odd_reverse 7 0).2 o0
    have o1 : F 7 6 % 2 = 1 := (odd_reverse 7 6).2 (hOdd 6 7 b1)
    have r1 := (odd_reverse 6 7).2 o1
    have o2 : F 6 1 % 2 = 1 := (odd_reverse 6 1).2 (hOdd 1 6 b2)
    have r2 := (odd_reverse 1 6).2 o2
    have o3 : F 1 9 % 2 = 1 := hOdd 1 9 b3
    have r3 := (odd_reverse 9 1).2 o3
    have o4 : F 9 0 % 2 = 1 := (odd_reverse 9 0).2 (hOdd 0 9 b4)
    have r4 := (odd_reverse 0 9).2 o4
    have t0 := turn 7 0 6 (by unfold petersenAdj; decide) (by unfold petersenAdj; decide) (by decide) r0 o1
    have s0 := antisym 0 7
    have t1 := turn 6 7 1 (by unfold petersenAdj; decide) (by unfold petersenAdj; decide) (by decide) r1 o2
    have s1 := antisym 7 6
    have t2 := turn 1 6 9 (by unfold petersenAdj; decide) (by unfold petersenAdj; decide) (by decide) r2 o3
    have s2 := antisym 6 1
    have t3 := turn 9 1 0 (by unfold petersenAdj; decide) (by unfold petersenAdj; decide) (by decide) r3 o4
    have s3 := antisym 1 9
    have t4 := turn 0 9 7 (by unfold petersenAdj; decide) (by unfold petersenAdj; decide) (by decide) r4 o0
    have s4 := antisym 9 0
    omega
  · rcases h with ⟨b0,b1,b2,b3,b4⟩
    have o0 : F 0 8 % 2 = 1 := hOdd 0 8 b0
    have r0 := (odd_reverse 8 0).2 o0
    have o1 : F 8 2 % 2 = 1 := (odd_reverse 8 2).2 (hOdd 2 8 b1)
    have r1 := (odd_reverse 2 8).2 o1
    have o2 : F 2 4 % 2 = 1 := hOdd 2 4 b2
    have r2 := (odd_reverse 4 2).2 o2
    have o3 : F 4 9 % 2 = 1 := hOdd 4 9 b3
    have r3 := (odd_reverse 9 4).2 o3
    have o4 : F 9 0 % 2 = 1 := (odd_reverse 9 0).2 (hOdd 0 9 b4)
    have r4 := (odd_reverse 0 9).2 o4
    have t0 := turn 8 0 2 (by unfold petersenAdj; decide) (by unfold petersenAdj; decide) (by decide) r0 o1
    have s0 := antisym 0 8
    have t1 := turn 2 8 4 (by unfold petersenAdj; decide) (by unfold petersenAdj; decide) (by decide) r1 o2
    have s1 := antisym 8 2
    have t2 := turn 4 2 9 (by unfold petersenAdj; decide) (by unfold petersenAdj; decide) (by decide) r2 o3
    have s2 := antisym 2 4
    have t3 := turn 9 4 0 (by unfold petersenAdj; decide) (by unfold petersenAdj; decide) (by decide) r3 o4
    have s3 := antisym 4 9
    have t4 := turn 0 9 8 (by unfold petersenAdj; decide) (by unfold petersenAdj; decide) (by decide) r4 o0
    have s4 := antisym 9 0
    omega
  · rcases h with ⟨b0,b1,b2,b3,b4⟩
    have o0 : F 0 7 % 2 = 1 := hOdd 0 7 b0
    have r0 := (odd_reverse 7 0).2 o0
    have o1 : F 7 6 % 2 = 1 := (odd_reverse 7 6).2 (hOdd 6 7 b1)
    have r1 := (odd_reverse 6 7).2 o1
    have o2 : F 6 2 % 2 = 1 := (odd_reverse 6 2).2 (hOdd 2 6 b2)
    have r2 := (odd_reverse 2 6).2 o2
    have o3 : F 2 8 % 2 = 1 := hOdd 2 8 b3
    have r3 := (odd_reverse 8 2).2 o3
    have o4 : F 8 0 % 2 = 1 := (odd_reverse 8 0).2 (hOdd 0 8 b4)
    have r4 := (odd_reverse 0 8).2 o4
    have t0 := turn 7 0 6 (by unfold petersenAdj; decide) (by unfold petersenAdj; decide) (by decide) r0 o1
    have s0 := antisym 0 7
    have t1 := turn 6 7 2 (by unfold petersenAdj; decide) (by unfold petersenAdj; decide) (by decide) r1 o2
    have s1 := antisym 7 6
    have t2 := turn 2 6 8 (by unfold petersenAdj; decide) (by unfold petersenAdj; decide) (by decide) r2 o3
    have s2 := antisym 6 2
    have t3 := turn 8 2 0 (by unfold petersenAdj; decide) (by unfold petersenAdj; decide) (by decide) r3 o4
    have s3 := antisym 2 8
    have t4 := turn 0 8 7 (by unfold petersenAdj; decide) (by unfold petersenAdj; decide) (by decide) r4 o0
    have s4 := antisym 8 0
    omega
  · rcases h with ⟨b0,b1,b2,b3,b4⟩
    have o0 : F 0 7 % 2 = 1 := hOdd 0 7 b0
    have r0 := (odd_reverse 7 0).2 o0
    have o1 : F 7 3 % 2 = 1 := (odd_reverse 7 3).2 (hOdd 3 7 b1)
    have r1 := (odd_reverse 3 7).2 o1
    have o2 : F 3 5 % 2 = 1 := hOdd 3 5 b2
    have r2 := (odd_reverse 5 3).2 o2
    have o3 : F 5 8 % 2 = 1 := hOdd 5 8 b3
    have r3 := (odd_reverse 8 5).2 o3
    have o4 : F 8 0 % 2 = 1 := (odd_reverse 8 0).2 (hOdd 0 8 b4)
    have r4 := (odd_reverse 0 8).2 o4
    have t0 := turn 7 0 3 (by unfold petersenAdj; decide) (by unfold petersenAdj; decide) (by decide) r0 o1
    have s0 := antisym 0 7
    have t1 := turn 3 7 5 (by unfold petersenAdj; decide) (by unfold petersenAdj; decide) (by decide) r1 o2
    have s1 := antisym 7 3
    have t2 := turn 5 3 8 (by unfold petersenAdj; decide) (by unfold petersenAdj; decide) (by decide) r2 o3
    have s2 := antisym 3 5
    have t3 := turn 8 5 0 (by unfold petersenAdj; decide) (by unfold petersenAdj; decide) (by decide) r3 o4
    have s3 := antisym 5 8
    have t4 := turn 0 8 7 (by unfold petersenAdj; decide) (by unfold petersenAdj; decide) (by decide) r4 o0
    have s4 := antisym 8 0
    omega
  · rcases h with ⟨b0,b1,b2,b3,b4⟩
    have o0 : F 0 7 % 2 = 1 := hOdd 0 7 b0
    have r0 := (odd_reverse 7 0).2 o0
    have o1 : F 7 3 % 2 = 1 := (odd_reverse 7 3).2 (hOdd 3 7 b1)
    have r1 := (odd_reverse 3 7).2 o1
    have o2 : F 3 4 % 2 = 1 := hOdd 3 4 b2
    have r2 := (odd_reverse 4 3).2 o2
    have o3 : F 4 9 % 2 = 1 := hOdd 4 9 b3
    have r3 := (odd_reverse 9 4).2 o3
    have o4 : F 9 0 % 2 = 1 := (odd_reverse 9 0).2 (hOdd 0 9 b4)
    have r4 := (odd_reverse 0 9).2 o4
    have t0 := turn 7 0 3 (by unfold petersenAdj; decide) (by unfold petersenAdj; decide) (by decide) r0 o1
    have s0 := antisym 0 7
    have t1 := turn 3 7 4 (by unfold petersenAdj; decide) (by unfold petersenAdj; decide) (by decide) r1 o2
    have s1 := antisym 7 3
    have t2 := turn 4 3 9 (by unfold petersenAdj; decide) (by unfold petersenAdj; decide) (by decide) r2 o3
    have s2 := antisym 3 4
    have t3 := turn 9 4 0 (by unfold petersenAdj; decide) (by unfold petersenAdj; decide) (by decide) r3 o4
    have s3 := antisym 4 9
    have t4 := turn 0 9 7 (by unfold petersenAdj; decide) (by unfold petersenAdj; decide) (by decide) r4 o0
    have s4 := antisym 9 0
    omega

set_option pp.fullNames true in
#print axioms target_lemma

end CrowdSharp.Lemmas
