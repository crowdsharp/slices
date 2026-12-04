import Subcubic.PowerOddBoard
import Oppermann.SieveCutoff

/-! Quotient boards for the linear sieve. Unlike the direct K/(p*d)
remainder used by Selberg, these remainders use the exact cardinality of B_p. -/
namespace Subcubic
open Oppermann
open scoped BigOperators

theorem odd_Ioc_eq_board {a b : ℕ} (hab : a ≤ b) :
    (Finset.Ioc a b).filter Odd = oddBoard ((a+1)/2) ((b+1)/2-(a+1)/2) := by
  have hdiv : (a+1)/2 ≤ (b+1)/2 := Nat.div_le_div_right (by omega)
  ext n
  rw [Finset.mem_filter, Finset.mem_Ioc, mem_oddBoard, Nat.add_sub_of_le hdiv]
  by_cases hn : Odd n
  · obtain ⟨j,hj⟩ := hn
    have hn' : Odd n := ⟨j,hj⟩
    simp only [hn', and_true, true_and]
    omega
  · simp [hn]

theorem odd_Ioc_divisibility_error {a b d : ℕ} (hab : a ≤ b) (hd : Odd d) :
    |((divisibleSet ((Finset.Ioc a b).filter Odd) d).card : ℝ) -
      (((Finset.Ioc a b).filter Odd).card : ℝ)/d| < 1 := by
  rw [odd_Ioc_eq_board hab, oddBoard_card]
  exact oddBoard_divisibility_error hd _ _

theorem oddBoard_eq_odd_Ioc (m K : ℕ) :
    oddBoard m K = (Finset.Ioc (2*m) (2*(m+K))).filter Odd := by
  ext a
  rw [mem_oddBoard, Finset.mem_filter, Finset.mem_Ioc]
  constructor
  · rintro ⟨ho,hlo,hhi⟩
    exact ⟨⟨by omega,by omega⟩,ho⟩
  · rintro ⟨⟨hlo,hhi⟩,ho⟩
    exact ⟨ho,by omega,by omega⟩

/-- Multiples of an odd p, after division by p, are a contiguous odd interval.
The equality also covers an empty quotient interval. -/
theorem odd_Ioc_divisible_image {a b p : ℕ} (hp : Odd p) :
    divisibleSet ((Finset.Ioc a b).filter Odd) p =
      (((Finset.Ioc (a/p) (b/p)).filter Odd).image (fun n => p*n)) := by
  have hp0 : 0 < p := by obtain ⟨k,hk⟩ := hp; omega
  ext n
  simp only [divisibleSet, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_image]
  constructor
  · rintro ⟨⟨⟨han,hnb⟩,hn⟩,⟨k,rfl⟩⟩
    refine ⟨k,⟨⟨?_,?_⟩,?_⟩,rfl⟩
    · exact (Nat.div_lt_iff_lt_mul hp0).mpr (by simpa [Nat.mul_comm] using han)
    · exact (Nat.le_div_iff_mul_le hp0).mpr (by simpa [Nat.mul_comm] using hnb)
    · exact (Nat.odd_mul.mp hn).2
  · rintro ⟨k,⟨⟨hak,hkb⟩,hk⟩,rfl⟩
    refine ⟨⟨⟨?_,?_⟩,hp.mul hk⟩,dvd_mul_right p k⟩
    · simpa [Nat.mul_comm] using (Nat.div_lt_iff_lt_mul hp0).mp hak
    · simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le hp0).mp hkb

theorem odd_Ioc_divisible_card {a b p : ℕ} (hp : Odd p) :
    (divisibleSet ((Finset.Ioc a b).filter Odd) p).card =
      ((Finset.Ioc (a/p) (b/p)).filter Odd).card := by
  have hp0 : 0 < p := by obtain ⟨k,hk⟩ := hp; omega
  rw [odd_Ioc_divisible_image hp, Finset.card_image_of_injective _
    (fun _ _ h => Nat.eq_of_mul_eq_mul_left hp0 h)]

theorem odd_Ioc_product_divisible_card {a b p d : ℕ} (hp : Odd p) :
    (divisibleSet ((Finset.Ioc a b).filter Odd) (p*d)).card =
      (divisibleSet ((Finset.Ioc (a/p) (b/p)).filter Odd) d).card := by
  have hp0 : 0 < p := by obtain ⟨k,hk⟩ := hp; omega
  have he : divisibleSet ((Finset.Ioc a b).filter Odd) (p*d) =
      (divisibleSet ((Finset.Ioc (a/p) (b/p)).filter Odd) d).image (fun n => p*n) := by
    ext n
    constructor
    · intro hn
      obtain ⟨hnA,hdn⟩ := Finset.mem_filter.mp hn
      have hpn : p ∣ n := (dvd_mul_right p d).trans hdn
      have hi : n ∈ divisibleSet ((Finset.Ioc a b).filter Odd) p :=
        Finset.mem_filter.mpr ⟨hnA,hpn⟩
      rw [odd_Ioc_divisible_image hp] at hi
      obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hi
      exact Finset.mem_image.mpr ⟨k,Finset.mem_filter.mpr ⟨hk,
        (Nat.mul_dvd_mul_iff_left hp0).mp hdn⟩,rfl⟩
    · intro hn
      obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hn
      obtain ⟨hkQ,hdk⟩ := Finset.mem_filter.mp hk
      have hi : p*k ∈ divisibleSet ((Finset.Ioc a b).filter Odd) p := by
        rw [odd_Ioc_divisible_image hp]
        exact Finset.mem_image.mpr ⟨k,hkQ,rfl⟩
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).1,
        Nat.mul_dvd_mul_left p hdk⟩
  rw [he, Finset.card_image_of_injective _ (fun _ _ h => Nat.eq_of_mul_eq_mul_left hp0 h)]

theorem oddBoard_sieveRemainder_lt_one {p d : ℕ} (hp : Odd p) (hd : Odd d)
    (m K : ℕ) : |sieveRemainder (oddBoard m K) p d| < 1 := by
  rw [oddBoard_eq_odd_Ioc]
  unfold sieveRemainder
  rw [odd_Ioc_product_divisible_card hp, odd_Ioc_divisible_card hp]
  exact odd_Ioc_divisibility_error (Nat.div_le_div_right (by omega)) hd

theorem oddBoard_basicRemainder_divisible_lt_one {p d : ℕ}
    (hp : Odd p) (hd : Odd d) (hcop : Nat.Coprime p d) (m K : ℕ) :
    |basicRemainder (divisibleSet (oddBoard m K) p) d| < 1 := by
  simpa only [basicRemainder, divisibleSet_nested_of_coprime hcop, sieveRemainder]
    using oddBoard_sieveRemainder_lt_one hp hd m K

theorem powerOddInterval_sieveRemainder_lt_one {x β : ℝ} (hx : 1 ≤ x)
    (hβlo : (247/100 : ℝ) ≤ β) (hβhi : β ≤ 5/2)
    (hX : (132*10^40 : ℝ) ≤ x^β) {p d : ℕ} (hp : Odd p) (hd : Odd d) :
    |sieveRemainder (powerOddInterval β x) p d| < 1 := by
  rw [powerOddInterval_eq_board hx hβlo hβhi hX]
  exact oddBoard_sieveRemainder_lt_one hp hd _ _

end Subcubic
