import Goldbach.RankinGridCandidate

/-! An elementary one-unit baseline from a telescoping odd-integer product.
There is no prime enumeration or analytic distribution hypothesis here. -/
open scoped BigOperators
namespace Goldbach
namespace LogDP

def oddPrefix (n : ℕ) : Finset ℕ := (Finset.range n).image (fun k => 2*k+5)

theorem mem_oddPrefix {n p : ℕ} :
    p ∈ oddPrefix n ↔ Odd p ∧ 5 ≤ p ∧ p ≤ 2*n+3 := by
  constructor
  · intro hp
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hp
    have hk' := Finset.mem_range.mp hk
    exact ⟨⟨k+2,by omega⟩,by omega,by omega⟩
  · rintro ⟨⟨k,hk⟩,h5,hu⟩
    exact Finset.mem_image.mpr ⟨k-2,Finset.mem_range.mpr (by omega),by omega⟩

theorem oddPrefix_ge_five {n p : ℕ} (hp : p ∈ oddPrefix n) : 5 ≤ p :=
  (mem_oddPrefix.mp hp).2.1

theorem prime_subset_oddPrefix {P : Finset ℕ} {n : ℕ}
    (hprime : ∀ p ∈ P, p.Prime) (h5 : ∀ p ∈ P, 5 ≤ p)
    (hu : ∀ p ∈ P, p ≤ 2*n+3) : P ⊆ oddPrefix n := by
  intro p hp
  exact mem_oddPrefix.mpr ⟨(hprime p hp).odd_of_ne_two (by have := h5 p hp; omega),h5 p hp,hu p hp⟩

theorem oddPrefix_density (n : ℕ) :
    sieveDensity (oddPrefix n) = 3/(2*(n : ℝ)+3) := by
  unfold sieveDensity oddPrefix
  rw [Finset.prod_image (by intro a _ b _ hab; omega)]
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.prod_range_succ,ih]
    push_cast
    have h3 : 2*(n : ℝ)+3 ≠ 0 := by positivity
    have h5 : 2*(n : ℝ)+5 ≠ 0 := by positivity
    field_simp
    ring

theorem one_le_supportSum {P : Finset ℕ} {h : ℕ → ℝ} (hh : ∀ p ∈ P, 0 ≤ h p)
    {W : ℝ} (hW : 1 ≤ W) : 1 ≤ supportSum P h W := by
  have h := Finset.single_le_sum
    (f := fun d : Finset ℕ => if (∏ p ∈ d, (p : ℝ)) ≤ W then ∏ p ∈ d, h p else 0)
    (s := P.powerset) (a := ∅)
    (fun d hd => by
      dsimp only
      split_ifs
      · exact Finset.prod_nonneg (fun p hp => hh p (Finset.mem_powerset.mp hd hp))
      · exact le_rfl)
    (Finset.mem_powerset.mpr (Finset.empty_subset P))
  simpa only [Finset.prod_empty,if_pos hW,supportSum] using h

theorem density_le_normalizedJ {P : Finset ℕ} (hP : ∀ p ∈ P, 3 ≤ p)
    {W : ℝ} (hW : 1 ≤ W) : sieveDensity P ≤ normalizedJ P W := by
  have h := mul_le_mul_of_nonneg_left
    (one_le_supportSum (fun p hp => jWeight_nonneg (hP p hp)) hW) (sieveDensity_pos hP).le
  simpa only [mul_one,normalizedJ] using h

theorem oddPrefix_normalizedJ_lower {n : ℕ} {W : ℝ} (hW : 1 ≤ W) :
    3/(2*(n : ℝ)+3) ≤ normalizedJ (oddPrefix n) W := by
  rw [← oddPrefix_density]
  exact density_le_normalizedJ (fun p hp => by have := oddPrefix_ge_five hp; omega) hW

theorem prime_normalizedJ_lower {P : Finset ℕ} {n : ℕ}
    (hprime : ∀ p ∈ P, p.Prime) (h5 : ∀ p ∈ P, 5 ≤ p)
    (hu : ∀ p ∈ P, p ≤ 2*n+3) {W : ℝ} (hW : 1 ≤ W) :
    3/(2*(n : ℝ)+3) ≤ normalizedJ P W :=
  (oddPrefix_normalizedJ_lower hW).trans
    (normalizedJ_antitone (prime_subset_oddPrefix hprime h5 hu)
      (fun p hp => by have := oddPrefix_ge_five hp; omega) (by linarith))

theorem prime_baseline_of_odd_cap {P : Finset ℕ} {n : ℕ} {s W : ℝ}
    (hprime : ∀ p ∈ P, p.Prime) (h5 : ∀ p ∈ P, 5 ≤ p)
    (hu : ∀ p ∈ P, p ≤ 2*n+3) (hs : 0 < s)
    (hcap : 2*(n : ℝ)+3 ≤ 3*s) (hW : 1 ≤ W) :
    1/s ≤ normalizedJ P W := by
  apply le_trans _ (prime_normalizedJ_lower hprime h5 hu hW)
  apply (div_le_div_iff₀ hs (by positivity : (0 : ℝ) < 2*(n : ℝ)+3)).mpr
  nlinarith

theorem one_unit_baseline_bounded_cutoff {P : Finset ℕ} {q W : ℝ}
    (hprime : ∀ p ∈ P, p.Prime) (h5 : ∀ p ∈ P, 5 ≤ p)
    (hPq : ∀ p ∈ P, (p : ℝ) < q) (hq : q ≤ 3*(10^15 : ℝ)) (hW : 1 ≤ W) :
    1/(10^15 : ℝ) ≤ normalizedJ P W := by
  apply prime_baseline_of_odd_cap (n := 1499999999999998) hprime h5
    (fun p hp => ?_) (by norm_num) (by norm_num) hW
  have hpR : (p : ℝ) < 3000000000000000 := by
    have := (hPq p hp).trans_le hq
    norm_num at this ⊢
    exact this
  have hpN : p < 3000000000000000 := by exact_mod_cast hpR
  omega

end LogDP
end Goldbach
