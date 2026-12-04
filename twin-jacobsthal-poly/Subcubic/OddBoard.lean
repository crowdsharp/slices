import Subcubic.OddSquarefreeCount
import Oppermann.IntervalRemainders

/-! Contiguous odd-index boards. Divisibility by an odd modulus is counted
by one translated ordinary interval, with strict remainder less than one. -/
namespace Subcubic
open Oppermann
open scoped BigOperators

def oddBoard (m K : ℕ) : Finset ℕ :=
  (Finset.range K).image (fun j => 2*(m+j)+1)

theorem oddBoard_index_injective (m : ℕ) :
    Function.Injective (fun j : ℕ => 2*(m+j)+1) := by
  intro i j h
  dsimp at h
  omega

theorem oddBoard_card (m K : ℕ) : (oddBoard m K).card = K := by
  rw [oddBoard, Finset.card_image_of_injective _ (oddBoard_index_injective m), Finset.card_range]

theorem oddBoard_mem_odd {m K a : ℕ} (ha : a ∈ oddBoard m K) : Odd a := by
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp ha
  exact ⟨m+j, by ring⟩

theorem oddBoard_mem_positive {m K a : ℕ} (ha : a ∈ oddBoard m K) : 0 < a := by
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp ha
  omega

theorem odd_affine_dvd_iff {d t m j : ℕ} (hd : d = 2*t+1) :
    d ∣ 2*(m+j)+1 ↔ d ∣ m+t+1+j := by
  have hcop : Nat.Coprime d 2 := by
    rw [hd]
    exact Nat.coprime_two_right.mpr ⟨t, by omega⟩
  have he : 2*(m+t+1+j) = (2*(m+j)+1)+d := by omega
  calc
    d ∣ 2*(m+j)+1 ↔ d ∣ (2*(m+j)+1)+d := Nat.dvd_add_iff_left (dvd_refl d)
    _ ↔ d ∣ 2*(m+t+1+j) := by rw [he]
    _ ↔ d ∣ m+t+1+j := hcop.dvd_mul_left

theorem shifted_divisibility_card (a K d : ℕ) :
    ((Finset.range K).filter (fun j => d ∣ a+1+j)).card =
      (divisibleSet (Finset.Ioc a (a+K)) d).card := by
  apply Finset.card_bij (fun j _ => a+1+j)
  · intro j hj
    obtain ⟨hj,hd⟩ := Finset.mem_filter.mp hj
    have hjK := Finset.mem_range.mp hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr (by omega), hd⟩
  · intro i hi j hj he
    omega
  · intro b hb
    obtain ⟨hb,hd⟩ := Finset.mem_filter.mp hb
    obtain ⟨hlo,hhi⟩ := Finset.mem_Ioc.mp hb
    refine ⟨b-(a+1), Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩, ?_⟩
    · convert hd using 1; omega
    · omega

theorem oddBoard_divisible_card {d : ℕ} (hd : Odd d) (m K : ℕ) :
    (divisibleSet (oddBoard m K) d).card =
      (divisibleSet (Finset.Ioc (m+d/2) (m+d/2+K)) d).card := by
  obtain ⟨t,ht⟩ := hd
  have hd' : d = 2*t+1 := by omega
  have hhalf : d/2=t := by omega
  rw [hhalf]
  have he : divisibleSet (oddBoard m K) d =
      ((Finset.range K).filter (fun j => d ∣ 2*(m+j)+1)).image (fun j => 2*(m+j)+1) := by
    simp only [divisibleSet, oddBoard, Finset.filter_image]
  rw [he, Finset.card_image_of_injective _ (oddBoard_index_injective m)]
  simp_rw [odd_affine_dvd_iff hd']
  exact shifted_divisibility_card (m+t) K d

theorem oddBoard_divisibility_error {d : ℕ} (hd : Odd d) (m K : ℕ) :
    |((divisibleSet (oddBoard m K) d).card : ℝ) - (K : ℝ)/d| < 1 := by
  have hdpos : 0 < d := by obtain ⟨t,ht⟩ := hd; omega
  rw [oddBoard_divisible_card hd]
  have h := interval_divisibility_error (Nat.le_add_right (m+d/2) K) hdpos
  simpa only [Nat.card_Ioc, Nat.add_sub_cancel_left] using h

theorem mem_oddBoard {m K a : ℕ} : a ∈ oddBoard m K ↔
    Odd a ∧ 2*m+1 ≤ a ∧ a < 2*(m+K)+1 := by
  constructor
  · intro ha
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp ha
    have hjK := Finset.mem_range.mp hj
    exact ⟨⟨m+j, by ring⟩, by omega, by omega⟩
  · rintro ⟨⟨t,ht⟩,hlo,hhi⟩
    refine Finset.mem_image.mpr ⟨t-m, Finset.mem_range.mpr (by omega), ?_⟩
    omega

theorem oddBoard_divisibility_upper {d : ℕ} (hd : Odd d) (m K : ℕ) :
    ((divisibleSet (oddBoard m K) d).card : ℝ) < (K : ℝ)/d+1 := by
  have h := (abs_lt.mp (oddBoard_divisibility_error hd m K)).2
  linarith only [h]

/-- Direct product-divisibility error, without an intermediate +1 in the
quotient board cardinality. In particular, no coprimality of p and d is needed. -/
theorem oddBoard_product_divisibility_error {p d : ℕ} (hp : Odd p) (hd : Odd d)
    (m K : ℕ) :
    |((divisibleSet (oddBoard m K) (p*d)).card : ℝ) - (K : ℝ)/(p*d)| < 1 := by
  simpa only [Nat.cast_mul] using oddBoard_divisibility_error (hp.mul hd) m K

/-- Sum over any positive odd squarefree divisor set at most the real level Y. -/
theorem oddBoard_squarefree_remainder_sum {T : Finset ℕ} {Y : ℝ}
    (hY : 1 ≤ Y) (hT : ∀ d ∈ T, 1 ≤ d ∧ (d : ℝ) ≤ Y ∧ Odd d ∧ Squarefree d)
    (m K : ℕ) :
    (∑ d ∈ T, |((divisibleSet (oddBoard m K) d).card : ℝ) - (K : ℝ)/d|) ≤
      (4/9 : ℝ)*Y+8/9 := by
  have hsub : T ⊆ oddSquarefreeUpTo Y := by
    intro d hd
    exact (mem_oddSquarefreeUpTo (by linarith : 0 ≤ Y)).mpr (hT d hd)
  calc
    _ ≤ ∑ _d ∈ T, (1 : ℝ) := Finset.sum_le_sum (fun d hd =>
      (oddBoard_divisibility_error (hT d hd).2.2.1 m K).le)
    _ = (T.card : ℝ) := by simp
    _ ≤ ((oddSquarefreeUpTo Y).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
    _ ≤ _ := oddSquarefreeUpTo_card_bound hY

/-- The same 4Y/9+8/9 bound for direct p*d remainders. -/
theorem oddBoard_product_squarefree_remainder_sum {T : Finset ℕ} {Y : ℝ} {p : ℕ}
    (hp : Odd p) (hY : 1 ≤ Y)
    (hT : ∀ d ∈ T, 1 ≤ d ∧ (d : ℝ) ≤ Y ∧ Odd d ∧ Squarefree d) (m K : ℕ) :
    (∑ d ∈ T, |((divisibleSet (oddBoard m K) (p*d)).card : ℝ) - (K : ℝ)/(p*d)|) ≤
      (4/9 : ℝ)*Y+8/9 := by
  have hsub : T ⊆ oddSquarefreeUpTo Y := by
    intro d hd
    exact (mem_oddSquarefreeUpTo (by linarith : 0 ≤ Y)).mpr (hT d hd)
  calc
    _ ≤ ∑ _d ∈ T, (1 : ℝ) := Finset.sum_le_sum (fun d hd =>
      (oddBoard_product_divisibility_error hp (hT d hd).2.2.1 m K).le)
    _ = (T.card : ℝ) := by simp
    _ ≤ ((oddSquarefreeUpTo Y).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
    _ ≤ _ := oddSquarefreeUpTo_card_bound hY

end Subcubic
