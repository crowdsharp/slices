import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Chain
import Mathlib.Data.Fin.Basic
import Mathlib.Tactic.NormNum

open Classical

namespace SharpBounds

/-- Airtight Mathlib-bound spec for Bell Number `B_5` (number of set partitions / equivalence relations on `Fin 5`):
    `C ≤ |{R : Fin 5 → Fin 5 → Bool // reflexive, symmetric, transitive}|`. -/
def target_pred (C : ℝ) : Prop :=
  C ≤ ((Finset.univ.filter (fun R : Fin 5 → Fin 5 → Bool =>
    (∀ x, R x x = true) ∧ (∀ x y, R x y = R y x) ∧
    (∀ x y z, R x y = true → R y z = true → R x z = true))).card : ℝ)

end SharpBounds

namespace SharpBounds

private def rep (n c : ℕ) (i : Fin (n+1)) : Fin (n+1) :=
  ⟨c / (n+1)^i.val % (n+1), Nat.mod_lt _ (Nat.succ_pos _)⟩

private def recovered (n : ℕ) (f : Fin (n+1) → Fin (n+1)) : ℕ :=
  ((List.finRange (n+1)).map (fun i => (f i).val * (n+1)^i.val)).sum

private def good (n c : ℕ) : Prop :=
  (∀ i, rep n c i ≤ i) ∧ (∀ i, rep n c (rep n c i) = rep n c i) ∧
  c = recovered n (rep n c)

private instance (n c : ℕ) : Decidable (good n c) := by
  unfold good
  infer_instance

private def relation (n c : ℕ) (i j : Fin (n+1)) : Bool :=
  decide (rep n c i = rep n c j)

private theorem relationInj (n a b : ℕ) (ha : good n a) (hb : good n b)
    (he : relation n a = relation n b) : a = b := by
  have hr (i j : Fin (n+1)) : rep n a i = rep n a j ↔ rep n b i = rep n b j := by
    have h := congrFun (congrFun he i) j
    change decide (rep n a i = rep n a j) = decide (rep n b i = rep n b j) at h
    constructor
    · intro h₁
      exact of_decide_eq_true (h ▸ decide_eq_true h₁)
    · intro h₂
      exact of_decide_eq_true (h.symm ▸ decide_eq_true h₂)
  have hread : rep n a = rep n b := by
    funext i
    apply le_antisymm
    · have hRel : rep n b (rep n b i) = rep n b i := hb.2.1 i
      rw [← (hr (rep n b i) i).mpr hRel]
      exact ha.1 _
    · have hRel : rep n a (rep n a i) = rep n a i := ha.2.1 i
      rw [← (hr (rep n a i) i).mp hRel]
      exact hb.1 _
  calc
    a = recovered n (rep n a) := ha.2.2
    _ = recovered n (rep n b) := by rw [hread]
    _ = b := hb.2.2.symm

private theorem certifiedCount (n : ℕ) (codes : List ℕ) (hnd : codes.Nodup)
    (hvalid : codes.all (fun c => decide (good n c)) = true) :
    codes.length ≤ (Finset.univ.filter (fun R : Fin (n+1) → Fin (n+1) → Bool =>
      (∀ x, R x x = true) ∧ (∀ x y, R x y = R y x) ∧
      (∀ x y z, R x y = true → R y z = true → R x z = true))).card := by
  have hgood : ∀ x ∈ codes.toFinset, good n x := by
    intro x hx
    have h := (List.all_eq_true.mp hvalid) x (List.mem_toFinset.mp hx)
    simpa only [decide_eq_true_eq] using h
  rw [← List.toFinset_card_of_nodup hnd]
  classical
  apply Finset.card_le_card_of_injOn (relation n)
  · intro x hx
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
    · intro i
      simp [relation]
    · intro i j
      simp only [relation, eq_comm]
    · intro i j k hij hjk
      simp only [relation, decide_eq_true_eq] at *
      exact hij.trans hjk
  · intro x hx y hy hxy
    exact relationInj n x y (hgood x hx) (hgood y hy) hxy

private def diagramCodes : List ℕ := [
  0, 5, 30, 50, 55, 130, 155, 180, 300, 305, 375, 380,
  405, 425, 430, 630, 655, 680, 755, 780, 805, 930, 1005, 1030,
  1055, 1300, 1305, 1430, 1550, 1555, 1675, 1680, 2250, 2255, 2280, 2300,
  2305, 2500, 2505, 2530, 2550, 2555, 2630, 2655, 2680, 2800, 2805, 2875,
  2880, 2905, 2925, 2930]

set_option maxRecDepth 3500 in
private theorem codesSorted : diagramCodes.IsChain (· < ·) := by
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1600000 in
private theorem codesValid : diagramCodes.all (fun c => decide (good 4 c)) = true := by
  rfl

theorem target_bound : target_pred (52 : ℝ) := by
  unfold target_pred
  have hnd : diagramCodes.Nodup :=
    (List.isChain_iff_pairwise.mp codesSorted).imp (fun h => ne_of_lt h)
  have h := certifiedCount 4 diagramCodes hnd codesValid
  have hlen : diagramCodes.length = 52 := rfl
  rw [hlen] at h
  exact_mod_cast h

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
