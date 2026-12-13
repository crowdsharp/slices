import UlamSequenceDensityDag.Specs
import Mathlib.Data.Fintype.Fin

namespace UlamSequenceDensityDag.InitialSevenUlamTermsShard

open UlamSequenceDensityDag.Specs

private def firstSeven (i : ℕ) : ℕ := [1, 2, 3, 4, 6, 8, 11][i]?.getD 0

private def reps (k : ℕ) (u : ℕ → ℕ) (m : ℕ) : ℕ :=
  (((Finset.range (k + 1)).product (Finset.range (k + 1))).filter
    (fun p => p.1 < p.2 ∧ u p.1 + u p.2 = m)).card

private theorem certified_steps : ∀ k : Fin 6, 1 ≤ k.val →
    firstSeven k.val < firstSeven (k.val + 1) ∧
      reps k.val firstSeven (firstSeven (k.val + 1)) = 1 ∧
      ∀ m : Fin 12, firstSeven k.val < m.val → m.val < firstSeven (k.val + 1) →
        reps k.val firstSeven m.val ≠ 1 := by decide

private theorem certified_bound : ∀ k : Fin 7, firstSeven k.val < 12 := by decide

theorem ulam_terms_0_to_6_ok : InitialSevenUlamTermsShardSpec := by
  intro u hu
  have agrees (i : ℕ) (hi : i ≤ 6) : u i = firstSeven i := by
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      cases i with
      | zero => exact hu.1
      | succ k =>
        by_cases hk : k = 0
        · subst k
          exact hu.2.1
        have hk₁ : 1 ≤ k := by omega
        have hk₆ : k < 6 := by omega
        have hprev : u k = firstSeven k := ih k (Nat.lt_succ_self k) (by omega)
        have hEq (m : ℕ) : reps k u m = reps k firstSeven m := by
          unfold reps
          congr 1
          apply Finset.filter_congr
          intro p hp
          obtain ⟨ha, hb⟩ := Finset.mem_product.mp hp
          have ha' := Finset.mem_range.mp ha
          have hb' := Finset.mem_range.mp hb
          rw [ih _ ha' (by omega), ih _ hb' (by omega)]
        obtain ⟨hinc, hcount, hleast⟩ := certified_steps ⟨k, hk₆⟩ hk₁
        rcases lt_trichotomy (u (k + 1)) (firstSeven (k + 1)) with h | h | h
        · have hc : reps k u (u (k + 1)) = 1 := (hu.2.2.2 k hk₁).1
          rw [hEq] at hc
          have hb := certified_bound ⟨k + 1, by omega⟩
          have hm : u (k + 1) < 12 := h.trans hb
          have hlo := hu.2.2.1 (Nat.lt_succ_self k)
          rw [hprev] at hlo
          exact False.elim ((hleast ⟨u (k + 1), hm⟩ hlo h) hc)
        · exact h
        · have hlo : u k < firstSeven (k + 1) := hprev.symm ▸ hinc
          have hc : reps k u (firstSeven (k + 1)) = 1 := (hEq _).trans hcount
          exact False.elim (((hu.2.2.2 k hk₁).2 _ hlo h) hc)
  exact ⟨agrees 0 (by decide), agrees 1 (by decide), agrees 2 (by decide),
    agrees 3 (by decide), agrees 4 (by decide), agrees 5 (by decide), agrees 6 (by decide)⟩

#print axioms ulam_terms_0_to_6_ok

end UlamSequenceDensityDag.InitialSevenUlamTermsShard
