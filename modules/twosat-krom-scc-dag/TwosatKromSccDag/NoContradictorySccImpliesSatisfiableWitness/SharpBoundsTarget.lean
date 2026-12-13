import TwosatKromSccDag.Specs
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod

open scoped Classical

namespace TwosatKromSccDag.NoContradictorySccImpliesSatisfiableWitness

private theorem rankReachability {α : Type} [Fintype α] (R : α → α → Prop)
    (hrefl : ∀ x, R x x) (htrans : ∀ {x y z}, R x y → R y z → R x z) :
    ∃ rank : α → ℕ, (∀ x y, R x y → rank y ≤ rank x) ∧
      (∀ x y, rank x = rank y → R x y ∧ R y x) := by
  classical
  let reach (x : α) := Finset.univ.filter (R x)
  let code := Fintype.equivFin α
  let scc (x : α) := (Finset.univ.filter (fun y => R x y ∧ R y x)).image code
  have memReach (x y : α) : y ∈ reach x ↔ R x y := by simp [reach]
  have memScc (x y : α) : code y ∈ scc x ↔ R x y ∧ R y x := by simp [scc]
  have hnon (x : α) : (scc x).Nonempty := ⟨code x, (memScc x x).mpr ⟨hrefl x,hrefl x⟩⟩
  let key (x : α) := (scc x).min' (hnon x)
  let stride := Fintype.card α
  -- Reachability either stays within a component or strictly shrinks the reachable set.
  -- The minimum vertex index distinguishes components of equal reachable-set size.
  let score (x : α) := (reach x).card * stride + (key x).val
  have rankLt {x y : α} (h : (reach x).card < (reach y).card) : score x < score y := by
    have hk : (key x).val < stride := (key x).isLt
    calc
      score x < (reach x).card * stride + stride := Nat.add_lt_add_left hk _
      _ = ((reach x).card + 1) * stride := by simp [Nat.add_mul]
      _ ≤ (reach y).card * stride := Nat.mul_le_mul_right _ h
      _ ≤ score y := Nat.le_add_right _ _
  have reachSub {x y : α} (h : R x y) : reach y ⊆ reach x := by
    intro z hz
    exact (memReach x z).mpr (htrans h ((memReach y z).mp hz))
  refine ⟨score, ?_, ?_⟩
  · intro x y hxy
    by_cases hyx : R y x
    · have hR := Finset.Subset.antisymm (reachSub hxy) (reachSub hyx)
      have hS : scc y = scc x := by
        apply Finset.ext
        intro v
        obtain ⟨z, rfl⟩ := code.surjective v
        rw [memScc, memScc]
        exact ⟨fun ⟨a,b⟩ => ⟨htrans hxy a,htrans b hyx⟩,
          fun ⟨a,b⟩ => ⟨htrans hyx a,htrans b hxy⟩⟩
      have hkey : key y = key x := by simp [key, hS]
      exact le_of_eq (by simp only [score, hR, hkey])
    · apply (rankLt ?_).le
      by_contra! hn
      have he := Finset.eq_of_subset_of_card_le (reachSub hxy) hn
      exact hyx ((memReach y x).mp (he.symm ▸ (memReach x x).mpr (hrefl x)))
  · intro x y h
    have hc : (reach x).card = (reach y).card := by
      by_contra hn
      rcases lt_or_gt_of_ne hn with hlt | hgt
      · exact (rankLt hlt).ne h
      · exact (rankLt hgt).ne h.symm
    have hk : key x = key y := by
      apply Fin.ext
      apply Nat.add_left_cancel (n := (reach y).card * stride)
      simpa only [score, hc] using h
    obtain ⟨z, hz⟩ := code.surjective (key x)
    have hx := (memScc x z).mp (hz ▸ Finset.min'_mem (scc x) (hnon x))
    have hy := (memScc y z).mp (show code z ∈ scc y by
      rw [hz, hk]
      exact Finset.min'_mem _ (hnon y))
    exact ⟨htrans hx.1 hy.2, htrans hy.1 hx.2⟩
theorem no_contra_scc_sat_ok : TwosatKromSccDag.Specs.NoContradictorySccImpliesSatisfiableWitnessSpec := by
  classical
  intro n m c₁ c₂ neg evalLit step hno
  let Lit := Fin n × Bool
  let : Fintype Lit := inferInstanceAs (Fintype (Fin n × Bool))
  let Reach := Relation.ReflTransGen step
  obtain ⟨rank, hmono, heq⟩ :=
    rankReachability Reach (fun _ => .refl) (fun h₁ h₂ => h₁.trans h₂)
  have hneg (a : Lit) : neg (neg a) = a := by
    rcases a with ⟨i,b⟩
    cases b <;> rfl
  -- Contrapositive arcs from CrowdSharp lemma record #2085.
  have contraArc {u v : Lit} (h : step u v) : step (neg v) (neg u) := by
    obtain ⟨r, h | h⟩ := h
    · rcases h with ⟨rfl,rfl⟩
      exact ⟨r, Or.inr ⟨rfl,hneg _⟩⟩
    · rcases h with ⟨rfl,rfl⟩
      exact ⟨r, Or.inl ⟨rfl,hneg _⟩⟩
  have hdistinct (i : Fin n) : rank (i, true) ≠ rank (i, false) :=
    fun h => hno i (heq _ _ h)
  let σ (i : Fin n) : Bool := decide (rank (i,true) < rank (i,false))
  have truth (u : Lit) : (σ u.1 == u.2) = true ↔ rank u < rank (neg u) := by
    rcases u with ⟨i,b⟩
    cases b
    · change (decide (rank (i,true) < rank (i,false)) == false) = true ↔
        rank (i,false) < rank (i,true)
      have hneq := hdistinct i
      simp [decide_eq_false_iff_not]; omega
    · change (decide (rank (i,true) < rank (i,false)) == true) = true ↔
        rank (i,true) < rank (i,false)
      simp
  refine ⟨σ, fun r => ?_⟩
  change (σ (c₁ r).1 == (c₁ r).2) = true ∨ (σ (c₂ r).1 == (c₂ r).2) = true
  by_cases h : rank (c₁ r) < rank (neg (c₁ r))
  · exact Or.inl ((truth _).mpr h)
  · have he : rank (c₁ r) ≠ rank (neg (c₁ r)) := by
      rcases c₁ r with ⟨i,b⟩
      cases b
      · exact (hdistinct i).symm
      · exact hdistinct i
    have hs : step (neg (c₁ r)) (c₂ r) := ⟨r, Or.inl ⟨rfl,rfl⟩⟩
    have hf := hmono _ _ (Relation.ReflTransGen.single hs)
    have hb := hmono _ _ (Relation.ReflTransGen.single (contraArc hs))
    rw [hneg] at hb
    exact Or.inr ((truth _).mpr (by omega))

end TwosatKromSccDag.NoContradictorySccImpliesSatisfiableWitness
