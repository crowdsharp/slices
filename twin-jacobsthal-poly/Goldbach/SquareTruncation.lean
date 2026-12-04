import Goldbach.SquareCorrection

/-! The exact square correction terminates at half the original support depth. -/
open scoped BigOperators
noncomputable section
namespace Goldbach
namespace LogDP

theorem square_cofactor_zero_of_large_card {P B d : Finset ℕ} {R : ℕ} {z W : ℝ}
    (hp : ∀ p ∈ P, 1 ≤ p) (hd : d ⊆ B) (hz : 1 ≤ z)
    (hBz : ∀ p ∈ B, z ≤ (p : ℝ)) (hcut : W < (z^2)^(R+1)) (hcard : R < d.card)
    (h : ℕ → ℝ) : supportSum P h (W/(∏ p ∈ d, (p : ℝ)^2)) = 0 := by
  have hz0 : 0 < z := by linarith
  have hz2 : 1 ≤ z^2 := by nlinarith
  have hprod : (z^2)^d.card ≤ ∏ p ∈ d, (p : ℝ)^2 := by
    calc
      (z^2)^d.card = ∏ p ∈ d, z^2 := by simp
      _ ≤ _ := Finset.prod_le_prod (fun _ _ => sq_nonneg _) (fun p hp => by
        have hm := hBz p (hd hp)
        nlinarith)
  have hpow := pow_le_pow_right₀ hz2 (show R+1 ≤ d.card by omega)
  have hpos : 0 < ∏ p ∈ d, (p : ℝ)^2 :=
    (pow_pos (sq_pos_of_pos hz0) _).trans_le hprod
  apply supportSum_eq_zero_of_lt_one hp
  exact (div_lt_one hpos).mpr (hcut.trans_le (hpow.trans hprod))

theorem unrestrictedIE_square_depth {P B : Finset ℕ} {R : ℕ} {z W : ℝ}
    (hB : B ⊆ P) (hp : ∀ p ∈ P, 1 ≤ p) (hz : 1 ≤ z)
    (hBz : ∀ p ∈ B, z ≤ (p : ℝ)) (hcut : W < (z^2)^(R+1)) (h : ℕ → ℝ) :
    unrestrictedIE P B h W =
      ∑ d ∈ B.powerset.filter (fun d => d.card ≤ R),
        (∏ p ∈ d, -(h p)^2)*supportSum (P \ B) h (W/(∏ p ∈ d, (p : ℝ)^2)) := by
  rw [unrestrictedIE_square_identity hB (fun p hp' => lt_of_lt_of_le Nat.zero_lt_one (hp p hp'))]
  unfold dilationSum
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro d hd
  by_cases hc : d.card ≤ R
  · rw [if_pos hc]
  · rw [if_neg hc, square_cofactor_zero_of_large_card
      (fun p hp' => hp p (Finset.mem_sdiff.mp hp').1) (Finset.mem_powerset.mp hd)
      hz hBz hcut (by omega) h]
    ring

/-- The old unrestricted expression IS exact strictly below the first square. -/
theorem unrestrictedIE_exact_below_square {P B : Finset ℕ} {z W : ℝ}
    (hB : B ⊆ P) (hp : ∀ p ∈ P, 1 ≤ p) (hz : 1 ≤ z)
    (hBz : ∀ p ∈ B, z ≤ (p : ℝ)) (hcut : W < z^2) (h : ℕ → ℝ) :
    unrestrictedIE P B h W = supportSum (P \ B) h W := by
  have he : B.powerset.filter (fun d => d.card ≤ 0) = {∅} := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton, Nat.le_zero, Finset.card_eq_zero]
    constructor
    · exact And.right
    · intro he
      simp [he]
  have hi := unrestrictedIE_square_depth (R := 0) hB hp hz hBz (by simpa using hcut) h
  simpa only [he, Finset.sum_singleton, Finset.prod_empty, div_one, one_mul] using hi

/-- The first two subset layers are the empty support and the singleton supports. -/
theorem powerset_le_one (B : Finset ℕ) :
    B.powerset.filter (fun d => d.card ≤ 1) = insert ∅ (B.image fun p => {p}) := by
  ext d
  simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_insert, Finset.mem_image]
  constructor
  · rintro ⟨hd,hcard⟩
    by_cases he : d=∅
    · exact Or.inl he
    · have hc : d.card=1 := by have := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr he); omega
      obtain ⟨p,rfl⟩ := Finset.card_eq_one.mp hc
      exact Or.inr ⟨p,hd (by simp),rfl⟩
  · rintro (rfl | ⟨p,hp,rfl⟩)
    · simp
    · simp [hp]

/-- Below z^4 all multi-square terms vanish, leaving an exact prime sum. -/
theorem unrestrictedIE_below_fourth {P B : Finset ℕ} {z W : ℝ}
    (hB : B ⊆ P) (hp : ∀ p ∈ P, 1 ≤ p) (hz : 1 ≤ z)
    (hBz : ∀ p ∈ B, z ≤ (p : ℝ)) (hcut : W < z^4) (h : ℕ → ℝ) :
    unrestrictedIE P B h W = supportSum (P \ B) h W -
      ∑ p ∈ B, (h p)^2*supportSum (P \ B) h (W/(p : ℝ)^2) := by
  have hc : W < (z^2)^(1+1) := by simpa only [← pow_mul] using hcut
  rw [unrestrictedIE_square_depth hB hp hz hBz hc h, powerset_le_one]
  have he : (∅ : Finset ℕ) ∉ B.image (fun p => {p}) := by simp
  rw [Finset.sum_insert he, Finset.sum_image]
  · simp only [Finset.prod_empty, Finset.prod_singleton, div_one, one_mul, neg_mul,
      Finset.sum_neg_distrib]
    ring
  · intro a ha b hb hab
    simpa only [Finset.singleton_inj] using hab

/-- In this range the unrestricted expression is a genuine lower bound. -/
theorem unrestrictedIE_lower_below_fourth {P B : Finset ℕ} {z W : ℝ}
    (hB : B ⊆ P) (hp : ∀ p ∈ P, 1 ≤ p) (hz : 1 ≤ z)
    (hBz : ∀ p ∈ B, z ≤ (p : ℝ)) (hcut : W < z^4)
    {h : ℕ → ℝ} (hh : ∀ p ∈ P, 0 ≤ h p) :
    unrestrictedIE P B h W ≤ supportSum (P \ B) h W := by
  rw [unrestrictedIE_below_fourth hB hp hz hBz hcut h]
  have hn : 0 ≤ ∑ p ∈ B, (h p)^2*supportSum (P \ B) h (W/(p : ℝ)^2) := by
    apply Finset.sum_nonneg
    intro p hp'
    exact mul_nonneg (sq_nonneg _) (supportSum_nonneg
      (fun q hq => hh q (Finset.mem_sdiff.mp hq).1) _)
  linarith

end LogDP
end Goldbach
