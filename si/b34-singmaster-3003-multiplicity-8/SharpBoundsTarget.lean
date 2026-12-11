import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.IntervalCases

namespace SharpBounds

/-- Exact Multiplicity N(3003) of 3,003 in Pascal's Triangle (Highest Known Multiplicity for Any t > 1) (`#{(n, k) : 0 <= k <= n and Nat.choose n k = 3003} = C = 8`). -/
def target_pred (C : ℝ) : Prop :=
  (((Finset.Icc 1 3003 ×ˢ Finset.Icc 0 3003).filter (fun p => p.2 ≤ p.1 ∧ Nat.choose p.1 p.2 = 3003)).card : ℝ) = C

end SharpBounds

namespace SharpBounds

private def sample : Finset (ℕ × ℕ) := {(14, 6), (14, 8), (15, 5), (15, 10), (78, 2), (78, 76), (3003, 1), (3003, 3002)}

private theorem sample_card : sample.card = 8 := by decide

private theorem sample_property (p : ℕ × ℕ) (hp : p ∈ sample) :
    2 ≤ p.1 ∧ p.1 ≤ 3003 ∧ 1 ≤ p.2 ∧ p.2 < p.1 ∧ Nat.choose p.1 p.2 = 3003 := by
  simp only [sample, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨by decide, by decide, by decide, by decide, ?_⟩
    change Nat.choose 14 6 = 3003
    rw [Nat.choose_eq_fast_choose]
    decide
  · refine ⟨by decide, by decide, by decide, by decide, ?_⟩
    change Nat.choose 14 8 = 3003
    rw [show (8:ℕ)=14-6 by decide, Nat.choose_symm (by decide : 6≤14)]
    rw [Nat.choose_eq_fast_choose]
    decide
  · refine ⟨by decide, by decide, by decide, by decide, ?_⟩
    change Nat.choose 15 5 = 3003
    rw [Nat.choose_eq_fast_choose]
    decide
  · refine ⟨by decide, by decide, by decide, by decide, ?_⟩
    change Nat.choose 15 10 = 3003
    rw [show (10:ℕ)=15-5 by decide, Nat.choose_symm (by decide : 5≤15)]
    rw [Nat.choose_eq_fast_choose]
    decide
  · refine ⟨by decide, by decide, by decide, by decide, ?_⟩
    change Nat.choose 78 2 = 3003
    rw [Nat.choose_eq_fast_choose]
    decide
  · refine ⟨by decide, by decide, by decide, by decide, ?_⟩
    change Nat.choose 78 76 = 3003
    rw [show (76:ℕ)=78-2 by decide, Nat.choose_symm (by decide : 2≤78)]
    rw [Nat.choose_eq_fast_choose]
    decide
  · refine ⟨by decide, by decide, by decide, by decide, ?_⟩
    change Nat.choose 3003 1 = 3003
    rw [Nat.choose_eq_fast_choose]
    decide
  · refine ⟨by decide, by decide, by decide, by decide, ?_⟩
    change Nat.choose 3003 3002 = 3003
    rw [show (3002:ℕ)=3003-1 by decide, Nat.choose_symm (by decide : 1≤3003)]
    rw [Nat.choose_eq_fast_choose]
    decide

private theorem exact_row {n k m : ℕ} (he : Nat.choose n k = 3003)
    (hlo : Nat.choose (m-1) k < 3003) (hhi : 3003 < Nat.choose (m+1) k) : n = m := by
  by_contra hn
  obtain h | h := lt_or_gt_of_ne hn
  · have hmono := Nat.choose_le_choose k (show n ≤ m-1 by omega)
    omega
  · have hmono := Nat.choose_le_choose k (show m+1 ≤ n by omega)
    omega

private theorem no_row {n k m : ℕ} (he : Nat.choose n k = 3003)
    (hlo : Nat.choose m k < 3003) (hhi : 3003 < Nat.choose (m+1) k) : False := by
  by_cases hn : n ≤ m
  · have hmono := Nat.choose_le_choose k hn
    omega
  · have hmono := Nat.choose_le_choose k (show m+1 ≤ n by omega)
    omega

private theorem half_cases {n k : ℕ} (hk : 2*k ≤ n) (he : Nat.choose n k = 3003) :
    (n=14 ∧ k=6) ∨ (n=15 ∧ k=5) ∨ (n=78 ∧ k=2) ∨ (n=3003 ∧ k=1) := by
  have hsmall : k ≤ 6 := by
    by_contra! h
    have hl := Nat.centralBinom_strictMono.monotone (show 7 ≤ k by omega)
    have hmono := Nat.choose_le_choose k hk
    rw [← Nat.centralBinom] at hmono
    have hz : Nat.centralBinom 7 = 3432 := by
      rw [Nat.centralBinom, Nat.choose_eq_fast_choose]
      decide
    omega
  interval_cases k
  · simp at he
  · exact Or.inr (Or.inr (Or.inr ⟨exact_row (m := 3003) he
      (by rw [Nat.choose_eq_fast_choose]; decide) (by rw [Nat.choose_eq_fast_choose]; decide), rfl⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨exact_row (m := 78) he
      (by rw [Nat.choose_eq_fast_choose]; decide) (by rw [Nat.choose_eq_fast_choose]; decide), rfl⟩))
  · exact (no_row (m := 27) he (by rw [Nat.choose_eq_fast_choose]; decide)
      (by rw [Nat.choose_eq_fast_choose]; decide)).elim
  · exact (no_row (m := 17) he (by rw [Nat.choose_eq_fast_choose]; decide)
      (by rw [Nat.choose_eq_fast_choose]; decide)).elim
  · exact Or.inr (Or.inl ⟨exact_row (m := 15) he
      (by rw [Nat.choose_eq_fast_choose]; decide) (by rw [Nat.choose_eq_fast_choose]; decide), rfl⟩)
  · exact Or.inl ⟨exact_row (m := 14) he
      (by rw [Nat.choose_eq_fast_choose]; decide) (by rw [Nat.choose_eq_fast_choose]; decide), rfl⟩

private theorem sample_includes (n k : ℕ) (hk : k ≤ n) (he : Nat.choose n k = 3003) :
    (n,k) ∈ sample := by
      by_cases hh : 2*k ≤ n
      · rcases half_cases hh he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
          decide
      · have hs : Nat.choose n (n-k) = 3003 := (Nat.choose_symm hk).trans he
        rcases half_cases (show 2*(n-k) ≤ n by omega) hs with
          ⟨rfl,h⟩ | ⟨rfl,h⟩ | ⟨rfl,h⟩ | ⟨rfl,h⟩
        · have : k = 8 := by omega
          subst k; decide
        · have : k = 10 := by omega
          subst k; decide
        · have : k = 76 := by omega
          subst k; decide
        · have : k = 3002 := by omega
          subst k; decide
private theorem count_all (t : ℕ) (s : Finset (ℕ × ℕ))
    (forward : ∀ n k, k ≤ n → Nat.choose n k = t → (n,k) ∈ s)
    (backward : ∀ p ∈ s, 1 ≤ p.1 ∧ p.1 ≤ t ∧ p.2 ≤ p.1 ∧ Nat.choose p.1 p.2 = t) :
    ((Finset.Icc 1 t ×ˢ Finset.Icc 0 t).filter (fun p => p.2 ≤ p.1 ∧ Nat.choose p.1 p.2 = t)) = s := by
  apply Finset.Subset.antisymm
  · rintro ⟨n,k⟩ hp
    have hprops : k ≤ n ∧ Nat.choose n k = t := (Finset.mem_filter.mp hp).2
    exact forward n k hprops.1 hprops.2
  · intro p hp
    rcases backward p hp with ⟨hn₁, hn₂, hk, he⟩
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hn₁, hn₂⟩,
        Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩, hk, he⟩

theorem target_bound : target_pred (8 : ℝ) := by
  have hEq := count_all 3003 sample sample_includes (by
    intro p hp
    rcases sample_property p hp with ⟨hn₁, hn₂, _, hk, he⟩
    exact ⟨by omega, hn₂, hk.le, he⟩)
  unfold target_pred
  rw [hEq, sample_card]
  norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
