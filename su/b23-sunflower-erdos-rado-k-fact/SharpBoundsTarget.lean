import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace SharpBounds
namespace ClassicalSunflower

theorem finite (w k : ℕ) (hk : 2 ≤ k) (F : Finset (Finset ℕ))
    (hF : ∀ A ∈ F, A.card = w)
    (hcard : w.factorial * (k - 1) ^ w < F.card) :
    ∃ S ⊆ F, S.card = k ∧ ∃ core : Finset ℕ,
      ∀ A ∈ S, ∀ B ∈ S, A ≠ B → A ∩ B = core := by
  induction w generalizing F with
  | zero =>
    have hsub : F ⊆ {∅} := by
      intro A hA
      simpa [Finset.card_eq_zero.mp (hF A hA)]
    have := Finset.card_le_card hsub
    simp at this hcard
    omega
  | succ w ih =>
    classical
    let D := F.powerset.filter (fun M : Finset (Finset ℕ) => (↑M : Set (Finset ℕ)).Pairwise Disjoint)
    have hD : D.Nonempty := ⟨∅, by simp [D]⟩
    obtain ⟨M, hM, hmax⟩ := Finset.exists_max_image D Finset.card hD
    have hM' := Finset.mem_filter.mp hM
    have hMF : M ⊆ F := Finset.mem_powerset.mp hM'.1
    have hd := hM'.2
    by_cases hkM : k ≤ M.card
    · obtain ⟨S, hSM, hS⟩ := Finset.exists_subset_card_eq hkM
      exact ⟨S, hSM.trans hMF, hS, ∅, fun A hA B hB hab =>
        Finset.disjoint_iff_inter_eq_empty.mp (hd (hSM hA) (hSM hB) hab)⟩
    let U := M.biUnion id
    have hhit : ∀ A ∈ F, ∃ x ∈ U, x ∈ A := by
      intro A hA
      by_cases ha : A ∈ M
      · obtain ⟨x, hx⟩ := Finset.card_pos.mp (by rw [hF A hA]; omega)
        exact ⟨x, Finset.mem_biUnion.mpr ⟨A, ha, hx⟩, hx⟩
      · by_contra hnone
        have hdis : ∀ B ∈ M, Disjoint A B := by
          intro B hB
          exact Finset.disjoint_left.mpr fun x hxA hxB =>
            hnone ⟨x, Finset.mem_biUnion.mpr ⟨B, hB, hxB⟩, hxA⟩
        have hnew : insert A M ∈ D := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_⟩
          · exact Finset.insert_subset hA hMF
          · intro B hB C hC hBC
            rcases Finset.mem_insert.mp hB with rfl | hb
            · rcases Finset.mem_insert.mp hC with rfl | hc
              · exact (hBC rfl).elim
              · exact hdis C hc
            · rcases Finset.mem_insert.mp hC with rfl | hc
              · exact (hdis B hb).symm
              · exact hd hb hc hBC
        have := hmax _ hnew
        rw [Finset.card_insert_of_notMem ha] at this
        omega
    have hU : U.card ≤ (k - 1) * (w + 1) := by
      calc
        U.card ≤ ∑ A ∈ M, A.card := Finset.card_biUnion_le
        _ = M.card * (w + 1) := by
          rw [Finset.sum_congr rfl (fun A hA => hF A (hMF hA))]
          simp
        _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
    let fiber (x : ℕ) := F.filter (fun A => x ∈ A)
    have hlarge : ∃ x ∈ U, w.factorial * (k - 1) ^ w < (fiber x).card := by
      by_contra hn
      push Not at hn
      have hcover : F ⊆ U.biUnion fiber := by
        intro A hA
        obtain ⟨x, hxU, hxA⟩ := hhit A hA
        exact Finset.mem_biUnion.mpr ⟨x, hxU, Finset.mem_filter.mpr ⟨hA, hxA⟩⟩
      have hsmall : F.card ≤ (w + 1).factorial * (k - 1) ^ (w + 1) := by
        calc
          F.card ≤ (U.biUnion fiber).card := Finset.card_le_card hcover
          _ ≤ ∑ x ∈ U, (fiber x).card := Finset.card_biUnion_le
          _ ≤ ∑ _x ∈ U, w.factorial * (k - 1) ^ w :=
            Finset.sum_le_sum (fun x hx => hn x hx)
          _ = U.card * (w.factorial * (k - 1) ^ w) := by simp
          _ ≤ ((k - 1) * (w + 1)) * (w.factorial * (k - 1) ^ w) :=
            Nat.mul_le_mul_right _ hU
          _ = _ := by rw [Nat.factorial_succ, pow_succ]; ring
      exact (not_le_of_gt hcard) hsmall
    obtain ⟨x, -, hx⟩ := hlarge
    let E := (fiber x).image (fun A => A.erase x)
    have herase : ∀ A ∈ E, ∃ B ∈ fiber x, B.erase x = A := by
      exact fun _ hA => Finset.mem_image.mp hA
    have hfib : ∀ A ∈ fiber x, A ∈ F ∧ x ∈ A :=
      fun _ hA => Finset.mem_filter.mp hA
    have hE : E.card = (fiber x).card := by
      apply Finset.card_image_of_injOn
      intro A ha B hb heq
      simpa only [Finset.insert_erase (hfib A ha).2, Finset.insert_erase (hfib B hb).2]
        using congrArg (insert x) heq
    have hwE : ∀ A ∈ E, A.card = w := by
      intro A hA
      obtain ⟨B, hb, rfl⟩ := herase A hA
      rw [Finset.card_erase_of_mem (hfib B hb).2, hF B (hfib B hb).1]
      omega
    obtain ⟨S, hSE, hS, core, hcore⟩ := ih E hwE (hE.symm ▸ hx)
    have hrestore : ∀ A ∈ S, insert x A ∈ F := by
      intro A hA
      obtain ⟨B, hb, rfl⟩ := herase A (hSE hA)
      simpa only [Finset.insert_erase (hfib B hb).2] using (hfib B hb).1
    have hmiss : ∀ A ∈ S, x ∉ A := by
      intro A hA
      obtain ⟨B, _, rfl⟩ := herase A (hSE hA)
      exact Finset.notMem_erase _ _
    refine ⟨S.image (insert x), ?_, ?_, insert x core, ?_⟩
    · intro A hA
      obtain ⟨B, hb, rfl⟩ := Finset.mem_image.mp hA
      exact hrestore B hb
    · rw [← hS]
      apply Finset.card_image_of_injOn
      intro A ha B hb heq
      simpa only [Finset.erase_insert (hmiss A ha), Finset.erase_insert (hmiss B hb)]
        using congrArg (fun t => t.erase x) heq
    · intro A hA B hB hab
      obtain ⟨C, hc, rfl⟩ := Finset.mem_image.mp hA
      obtain ⟨D', hd', rfl⟩ := Finset.mem_image.mp hB
      have hCD : C ≠ D' := fun e => hab (congrArg (insert x) e)
      rw [← hcore C hc D' hd' hCD]
      ext y
      simp only [Finset.mem_insert, Finset.mem_inter]
      tauto

end ClassicalSunflower

def B23SunflowerErdosRadoKFactBound (C : ℝ) : Prop :=
  ∀ (w r : ℕ) (F : Finset (Finset ℕ)), 1 ≤ w → 2 ≤ r →
    (∀ A ∈ F, A.card = w) →
    C * ((Nat.factorial w * (r - 1) ^ w : ℕ) : ℝ) < (F.card : ℝ) →
    ∃ (G : Finset (Finset ℕ)) (core : Finset ℕ),
      G ⊆ F ∧ G.card = r ∧ ∀ A ∈ G, ∀ B ∈ G, A ≠ B → A ∩ B = core

theorem target_bound : B23SunflowerErdosRadoKFactBound 1 := by
  intro w r F _ hr hF hcard
  rw [one_mul, Nat.cast_lt] at hcard
  obtain ⟨G, hGF, hG, core, hp⟩ := ClassicalSunflower.finite w r hr F hF hcard
  exact ⟨G, core, hGF, hG, hp⟩

#print axioms target_bound
end SharpBounds
