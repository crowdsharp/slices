import Goldbach.BuchstabCounting

/-! Arithmetic finite Buchstab lower sieve. All conditioned leaf estimates
are proved from CRT/Selberg and exact phases; no analytic count premise is used. -/
open scoped BigOperators
open Classical
noncomputable section
namespace Goldbach
namespace SelbergCounting
open ArithmeticSupports

def buchstabSeed (N L : ℕ) (P : Finset ℕ) : ℝ :=
  if P = ∅ then L else max 0 ((L : ℝ)*goldbachDensity N P-∏ p ∈ P, (1+(nu N p : ℝ)))

theorem buchstabSeed_lower (N c d r L : ℕ) {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hc : ∀ p ∈ P, c.Coprime p)
    (hd : ∀ p ∈ P, d.Coprime p) (hw : ∀ t < L, c*(d*t+r) ≤ N) :
    buchstabSeed N L P ≤
      (survivorCount (Finset.range L) P (fun _ => True) (productBad N c d r) : ℝ) := by
  unfold buchstabSeed
  split_ifs with h
  · subst P
    simp [survivorCount]
  · apply max_le (Nat.cast_nonneg _)
    have h := (abs_le.mp (scaled_product_linear_discrepancy N c d r L hP hc hd hw)).1
    linarith

theorem buchstabPrefix_subset (P Q : Finset ℕ) (q : ℕ) :
    buchstabPrefix P Q q ⊆ P ∪ Q :=
  Finset.union_subset_union_right (Finset.filter_subset _ _)

theorem not_mem_buchstabPrefix {P Q : Finset ℕ} (hPQ : Disjoint P Q) {q : ℕ}
    (hq : q ∈ Q) : q ∉ buchstabPrefix P Q q := by
  simp only [buchstabPrefix, Finset.mem_union, Finset.mem_filter, lt_self_iff_false,
    and_false, or_false]
  exact fun hp => Finset.disjoint_left.mp hPQ hp hq

/-- A leaf uses one congruence root if q divides N, two otherwise. -/
theorem buchstab_leaf_phase_bound (N c d r L : ℕ) {P Q : Finset ℕ}
    (hP : ∀ p ∈ P ∪ Q, p.Prime ∧ 5 ≤ p) (hPQ : Disjoint P Q)
    (hc : ∀ p ∈ P ∪ Q, c.Coprime p) (hd : ∀ p ∈ P ∪ Q, d.Coprime p)
    (hw : ∀ t < L, c*(d*t+r) ≤ N) {q : ℕ} (hq : q ∈ Q)
    {W : ℝ} (hW : 1 ≤ W) :
    (survivorCount (Finset.range L) (buchstabPrefix P Q q)
      (fun t => True ∧ productBad N c d r q t) (productBad N c d r) : ℝ) ≤
      phasePairCost N c d r (buchstabPrefix P Q q) L q 1 W := by
  have hq' := Finset.mem_union_right P hq
  have h := pair_prime_power_phase_bound N c d r L
    (P:=buchstabPrefix P Q q) (fun p hp => hP p (buchstabPrefix_subset P Q q hp))
    hW (hP q hq').1 (by decide : 0 < 1) (not_mem_buchstabPrefix hPQ hq)
    (hc q hq') (hd q hq') (fun p hp => hc p (buchstabPrefix_subset P Q q hp))
    (fun p hp => hd p (buchstabPrefix_subset P Q q hp)) hw
  simpa only [pow_one, productBad, true_and, (hP q hq').1.dvd_mul] using h

def buchstabPhaseLower (N c d r L : ℕ) (P Q : Finset ℕ) (W : ℕ → ℝ) : ℝ :=
  buchstabSeed N L P - ∑ q ∈ Q,
    phasePairCost N c d r (buchstabPrefix P Q q) L q 1 (W q)

theorem buchstab_phase_lower (N c d r L : ℕ) {P Q : Finset ℕ}
    (hP : ∀ p ∈ P ∪ Q, p.Prime ∧ 5 ≤ p) (hPQ : Disjoint P Q)
    (W : ℕ → ℝ) (hW : ∀ q ∈ Q, 1 ≤ W q)
    (hc : ∀ p ∈ P ∪ Q, c.Coprime p) (hd : ∀ p ∈ P ∪ Q, d.Coprime p)
    (hw : ∀ t < L, c*(d*t+r) ≤ N) :
    buchstabPhaseLower N c d r L P Q W ≤
      (survivorCount (Finset.range L) (P ∪ Q) (fun _ => True) (productBad N c d r) : ℝ) := by
  apply survivorCount_buchstab_lower
  · exact buchstabSeed_lower N c d r L
      (fun p hp => (hP p (Finset.mem_union_left Q hp)).1)
      (fun p hp => hc p (Finset.mem_union_left Q hp))
      (fun p hp => hd p (Finset.mem_union_left Q hp)) hw
  · intro q hq
    exact buchstab_leaf_phase_bound N c d r L hP hPQ hc hd hw hq (hW q hq)

/-- Retain the old full-support lower bound if it is better. -/
def buchstabLower (N c d r L : ℕ) (P Q : Finset ℕ) (W : ℕ → ℝ) : ℝ :=
  max (buchstabSeed N L (P ∪ Q)) (buchstabPhaseLower N c d r L P Q W)

theorem buchstab_lower (N c d r L : ℕ) {P Q : Finset ℕ}
    (hP : ∀ p ∈ P ∪ Q, p.Prime ∧ 5 ≤ p) (hPQ : Disjoint P Q)
    (W : ℕ → ℝ) (hW : ∀ q ∈ Q, 1 ≤ W q)
    (hc : ∀ p ∈ P ∪ Q, c.Coprime p) (hd : ∀ p ∈ P ∪ Q, d.Coprime p)
    (hw : ∀ t < L, c*(d*t+r) ≤ N) :
    buchstabLower N c d r L P Q W ≤
      (survivorCount (Finset.range L) (P ∪ Q) (fun _ => True) (productBad N c d r) : ℝ) :=
  max_le (buchstabSeed_lower N c d r L (fun p hp => (hP p hp).1) hc hd hw)
    (buchstab_phase_lower N c d r L hP hPQ W hW hc hd hw)

theorem buchstabSeed_ge_linear (N L : ℕ) (P : Finset ℕ) :
    (L : ℝ)*goldbachDensity N P-(∏ p ∈ P, (1+(nu N p : ℝ))) ≤ buchstabSeed N L P := by
  unfold buchstabSeed
  split_ifs with h
  · subst P
    simp [goldbachDensity]
  · exact le_max_right _ _

theorem buchstabLower_ge_linear (N c d r L : ℕ) (P Q : Finset ℕ) (W : ℕ → ℝ) :
    (L : ℝ)*goldbachDensity N (P ∪ Q)-(∏ p ∈ P ∪ Q, (1+(nu N p : ℝ))) ≤
      buchstabLower N c d r L P Q W :=
  (buchstabSeed_ge_linear N L (P ∪ Q)).trans (le_max_left _ _)

end SelbergCounting
end Goldbach
