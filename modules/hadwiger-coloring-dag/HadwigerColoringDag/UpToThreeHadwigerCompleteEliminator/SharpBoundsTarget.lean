import HadwigerColoringDag.Specs
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

namespace HadwigerColoringDag.UpToThreeHadwigerCompleteEliminator

open Specs SimpleGraph

private theorem singleton_connected {n : ℕ} (adj : Fin n → Fin n → Bool) (x : Fin n) :
    ∀ u ∈ ({x} : Finset (Fin n)), ∀ v ∈ ({x} : Finset (Fin n)),
      ∃ (L : ℕ) (w : ℕ → Fin n), w 0 = u ∧ w L = v ∧
        (∀ s ≤ L, w s ∈ ({x} : Finset (Fin n))) ∧
        (∀ s < L, adj (w s) (w (s + 1)) = true) := by
  intro u hu v hv
  simp only [Finset.mem_singleton] at hu hv
  exact ⟨0, fun _ => x, hu.symm, hv.symm, by simp, by simp⟩

private theorem cycle_minor {n : ℕ} (adj : Fin n → Fin n → Bool) (G : SimpleGraph (Fin n))
    (he : ∀ {a b}, G.Adj a b ↔ adj a b = true)
    (hs : ∀ u v, adj u v = adj v u) {a : Fin n} (w : G.Walk a a) (hw : w.IsCycle) :
    HasKtMinor 3 n adj := by
  classical
  have hl := hw.three_le_length
  let R := (Finset.Ico 2 w.length).image w.getVert
  have hm (i : ℕ) (h2 : 2 ≤ i) (hL : i < w.length) : w.getVert i ∈ R :=
    Finset.mem_image.mpr ⟨i, Finset.mem_Ico.mpr ⟨h2, hL⟩, rfl⟩
  have hnin (i : ℕ) (hi : i < 2) : w.getVert i ∉ R := by
    rintro hz
    obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp hz
    obtain ⟨hj2, hjL⟩ := Finset.mem_Ico.mp hj
    have h := hw.getVert_injOn' (by show j ≤ w.length - 1; omega)
      (by show i ≤ w.length - 1; omega) heq
    omega
  have h01 : w.getVert 0 ≠ w.getVert 1 := fun h =>
    (by decide : 0 ≠ 1) (hw.getVert_injOn' (by show 0 ≤ w.length - 1; omega)
      (by show 1 ≤ w.length - 1; omega) h)
  let B (i : Fin 3) := if i = 0 then {w.getVert 0} else if i = 1 then {w.getVert 1} else R
  have hB0 : B 0 = {w.getVert 0} := rfl
  have hB1 : B 1 = {w.getVert 1} := rfl
  have hB2 : B 2 = R := rfl
  have h01d : Disjoint (B 0) (B 1) := by simpa [hB0, hB1] using h01
  have h02d : Disjoint (B 0) (B 2) := by simpa [hB0, hB2] using hnin 0 (by decide)
  have h12d : Disjoint (B 1) (B 2) := by simpa [hB1, hB2] using hnin 1 (by decide)
  have hReach : ∀ u ∈ R, ∀ v ∈ R, ∃ (L : ℕ) (z : ℕ → Fin n), z 0 = u ∧ z L = v ∧
      (∀ s ≤ L, z s ∈ R) ∧ (∀ s, s < L → adj (z s) (z (s + 1)) = true) := by
    intro u hu v hv
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨hi2, hiL⟩ := Finset.mem_Ico.mp hi
    obtain ⟨hj2, hjL⟩ := Finset.mem_Ico.mp hj
    by_cases hle : i ≤ j
    · refine ⟨j - i, fun s => w.getVert (i + s), by simp, ?_, ?_, ?_⟩
      · change w.getVert (i + (j - i)) = w.getVert j
        rw [Nat.add_sub_of_le hle]
      · intro s h
        exact hm _ (by omega) (by omega)
      · intro s h
        exact he.mp (by simpa only [Nat.add_assoc] using w.adj_getVert_succ (i := i + s) (by omega))
    · refine ⟨i - j, fun s => w.getVert (i - s), by simp, ?_, ?_, ?_⟩
      · change w.getVert (i - (i - j)) = w.getVert j
        rw [show i - (i - j) = j by omega]
      · intro s h
        exact hm _ (by omega) (by omega)
      · intro s h
        exact he.mp (by simpa only [show i - (s + 1) + 1 = i - s by omega] using
          (w.adj_getVert_succ (i := i - (s + 1)) (by omega)).symm)
  have e01 : ∃ u ∈ B 0, ∃ v ∈ B 1, adj u v = true :=
    ⟨w.getVert 0, by simp [hB0], w.getVert 1, by simp [hB1], he.mp (w.adj_getVert_succ (by omega))⟩
  have e12 : ∃ u ∈ B 1, ∃ v ∈ B 2, adj u v = true :=
    ⟨w.getVert 1, by simp [hB1], w.getVert 2, hB2 ▸ hm 2 le_rfl (by omega),
      he.mp (w.adj_getVert_succ (by omega))⟩
  have e20 : ∃ u ∈ B 2, ∃ v ∈ B 0, adj u v = true := by
    refine ⟨w.getVert (w.length - 1), hB2 ▸ hm _ (by omega) (by omega),
      w.getVert 0, by simp [hB0], he.mp ?_⟩
    have h : G.Adj (w.getVert (w.length - 1)) (w.getVert (w.length - 1 + 1)) :=
      w.adj_getVert_succ (by omega)
    simpa only [show w.length - 1 + 1 = w.length by omega, Walk.getVert_length, Walk.getVert_zero] using h
  have esymm {i j : Fin 3} : (∃ u ∈ B i, ∃ v ∈ B j, adj u v = true) →
      ∃ u ∈ B j, ∃ v ∈ B i, adj u v = true := by
    rintro ⟨u, hu, v, hv, h⟩
    exact ⟨v, hv, u, hu, by rwa [hs v u]⟩
  refine ⟨B, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact ⟨w.getVert 0, Finset.mem_singleton_self _⟩
    · exact ⟨w.getVert 1, Finset.mem_singleton_self _⟩
    · exact ⟨_, hB2 ▸ hm 2 le_rfl (by omega)⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;>
      first | contradiction | exact h01d | exact h01d.symm | exact h02d | exact h02d.symm |
        exact h12d | exact h12d.symm
  · intro i
    fin_cases i
    · exact singleton_connected adj (w.getVert 0)
    · exact singleton_connected adj (w.getVert 1)
    · exact hReach
  · intro i j h
    fin_cases i <;> fin_cases j <;>
      first | contradiction | exact e01 | exact esymm e01 | exact e12 | exact esymm e12 |
        exact e20 | exact esymm e20

theorem up_to_three_hadwiger_ok : UpToThreeHadwigerCompleteEliminatorSpec := by
  classical
  intro t n adj ht ht3 hloop hsym
  interval_cases t
  · cases n with
    | zero => exact Or.inl ⟨Fin.elim0, fun u => u.elim0⟩
    | succ n =>
      let B : Fin 1 → Finset (Fin (n + 1)) := fun _ => {0}
      exact Or.inr ⟨B, fun _ => ⟨0, by simp [B]⟩,
        fun i j h => (h (Fin.ext (by have := i.isLt; have := j.isLt; omega))).elim,
        fun _ => singleton_connected adj 0,
        fun i j h => (h (Fin.ext (by have := i.isLt; have := j.isLt; omega))).elim⟩
  · by_cases he : ∃ u v, adj u v = true
    · right
      obtain ⟨u, v, h⟩ := he
      have huv : u ≠ v := by rintro rfl; simp [hloop u] at h
      let B : Fin 2 → Finset (Fin n) := fun i => if i = 0 then {u} else {v}
      refine ⟨B, ?_, ?_, ?_, ?_⟩
      · intro i
        fin_cases i <;> simp [B]
      · intro i j hij
        fin_cases i <;> fin_cases j <;> first | contradiction | simp [B, huv, huv.symm]
      · intro i
        fin_cases i
        · exact singleton_connected adj u
        · exact singleton_connected adj v
      · intro i j hij
        fin_cases i <;> fin_cases j
        · contradiction
        · exact ⟨u, by simp [B], v, by simp [B], h⟩
        · exact ⟨v, by simp [B], u, by simp [B], by rwa [hsym v u]⟩
        · contradiction
    · exact Or.inl ⟨fun _ => 0, fun u v h _ => he ⟨u, v, h⟩⟩
  · let G : SimpleGraph (Fin n) :=
      ⟨fun u v => adj u v = true, ⟨fun {u v} h => by rwa [hsym v u]⟩,
        ⟨fun u => by simp [hloop u]⟩⟩
    by_cases h : G.IsAcyclic
    · obtain ⟨c⟩ := h.colorable_two
      exact Or.inl ⟨c, fun u v h => c.valid (show G.Adj u v from h)⟩
    · change ¬ (∀ {a : Fin n} (p : G.Walk a a), ¬ p.IsCycle) at h
      push Not at h
      obtain ⟨a, w, hw⟩ := h
      exact Or.inr (cycle_minor adj G Iff.rfl hsym w hw)

#print axioms up_to_three_hadwiger_ok

end HadwigerColoringDag.UpToThreeHadwigerCompleteEliminator
