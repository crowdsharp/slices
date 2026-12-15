import SternOtherGoldbachDag.Specs
import Mathlib.Data.Nat.Sqrt

open scoped Classical

namespace SternOtherGoldbachDag.SternOddCompositeShard2

private def trial (p : ℕ) : Bool :=
  (Nat.ble 2 p && Nat.ble p 6001) && (List.range 76).all fun i => Nat.ble p (i+2) || !(p % (i+2) == 0)

private theorem trialSound {p : ℕ} (h : trial p = true) : Nat.Prime p := by
  obtain ⟨hb, htests⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hp, hcap⟩ := Bool.and_eq_true_iff.mp hb
  have hpS : p.sqrt < 78 :=
    Nat.sqrt_lt'.mpr ((Nat.le_of_ble_eq_true hcap).trans_lt (by decide : 6001 < 78^2))
  refine Nat.prime_def_le_sqrt.mpr ⟨Nat.le_of_ble_eq_true hp, ?_⟩
  intro d hd hds hdiv
  have hm : d-2 ∈ List.range 76 := List.mem_range.mpr (by omega)
  have hb := List.all_eq_true.mp htests (d-2) hm
  rw [show d-2+2 = d by omega, Nat.mod_eq_zero_of_dvd hdiv] at hb
  have hlt : d < p := hds.trans_lt (Nat.sqrt_lt_self (Nat.le_of_ble_eq_true hp))
  cases he : Nat.ble p d with
  | false => simp [he] at hb
  | true => exact (not_le_of_gt hlt) (Nat.le_of_ble_eq_true he)

private def payment (n b : ℕ) : Bool := Nat.ble (2*b^2) n && trial (n-2*b^2)

private def normalAt (n : ℕ) : ℕ → Bool
  | 0 => trial n
  | b+1 => payment n (b+1)

private theorem normalSound {n b : ℕ} (h : normalAt n b = true) (hn : ¬ Nat.Prime n) :
    Specs.HasPrimePlusTwiceSquare n := by
  cases b with
  | zero => exact (hn (trialSound h)).elim
  | succ b =>
    change payment n (b+1) = true at h
    obtain ⟨hbound, hprime⟩ := Bool.and_eq_true_iff.mp h
    have hsize := Nat.le_of_ble_eq_true hbound
    exact ⟨n-2*(b+1)^2, b+1, trialSound hprime, by omega, by omega⟩

private def checkAt (n b : ℕ) : Bool := ((n == 5777) || (n == 5993)) || normalAt n b

private theorem checkAtSound {n b : ℕ} (h : checkAt n b = true) (hn : ¬ Nat.Prime n)
    (he₁ : n ≠ 5777) (he₂ : n ≠ 5993) : Specs.HasPrimePlusTwiceSquare n := by
  have h₁ : (n == 5777) = false := by simpa using he₁
  have h₂ : (n == 5993) = false := by simpa using he₂
  simp only [checkAt, h₁, h₂, Bool.false_or] at h
  exact normalSound h hn

private def scan (lo : ℕ) : List ℕ → Bool
  | [] => true
  | b :: bs => checkAt lo b && scan (lo + 2) bs

private theorem scanSound {lo : ℕ} {bs : List ℕ} (h : scan lo bs = true) (n : ℕ)
    (hlo : lo ≤ n) (hhi : n < lo + 2*bs.length) (hpar : n % 2 = lo % 2)
    (hn : ¬ Nat.Prime n) (he₁ : n ≠ 5777) (he₂ : n ≠ 5993) : Specs.HasPrimePlusTwiceSquare n := by
  induction bs generalizing lo with
  | nil => simp at hhi; omega
  | cons b bs ih =>
    have hc := Bool.and_eq_true_iff.mp h
    by_cases he : n = lo
    · subst n
      exact checkAtSound hc.1 hn he₁ he₂
    · exact ih hc.2 (by omega) (by simp at hhi; omega) (by omega)

private def data1 : List ℕ := [1, 9, 2, 2, 0, 1, 7, 3, 0, 1, 0, 1, 2, 3, 2, 4, 6, 0, 1, 0, 1, 2, 18, 0, 1, 24, 3, 2, 3, 0, 1, 9]
private theorem verified1 : scan 3003 data1 = true := rfl

private def data2 : List ℕ := [0, 1, 6, 4, 2, 12, 0, 1, 0, 1, 2, 0, 1, 4, 6, 2, 4, 3, 10, 13, 3, 0, 1, 6, 4, 2, 0, 0, 1, 9, 2, 2]
private theorem verified2 : scan 3067 data2 = true := rfl

private def data3 : List ℕ := [9, 5, 7, 0, 1, 4, 15, 2, 7, 12, 4, 4, 3, 10, 5, 6, 0, 1, 0, 0, 1, 9, 2, 2, 15, 0, 1, 3, 0, 1, 0, 1]
private theorem verified3 : scan 3131 data3 = true := rfl

private def data4 : List ℕ := [2, 12, 2, 4, 0, 1, 7, 0, 1, 4, 12, 0, 1, 0, 1, 2, 3, 0, 1, 21, 3, 2, 3, 4, 11, 9, 3, 4, 0, 0, 1, 0]
private theorem verified4 : scan 3195 data4 = true := rfl

private def data5 : List ℕ := [0, 1, 6, 2, 2, 3, 0, 1, 3, 3, 2, 6, 4, 4, 12, 3, 4, 6, 8, 8, 0, 0, 1, 18, 0, 1, 12, 0, 1, 3, 0, 1]
private theorem verified5 : scan 3259 data5 = true := rfl

private def data6 : List ℕ := [0, 1, 2, 0, 0, 1, 18, 2, 2, 3, 0, 1, 0, 1, 2, 9, 2, 5, 0, 0, 1, 3, 2, 2, 0, 0, 1, 3, 2, 2, 9, 6]
private theorem verified6 : scan 3323 data6 = true := rfl

private def data7 : List ℕ := [8, 0, 0, 1, 6, 2, 2, 6, 4, 4, 0, 1, 5, 0, 1, 7, 6, 2, 4, 3, 7, 7, 3, 0, 1, 18, 4, 2, 6, 4, 8, 0]
private theorem verified7 : scan 3387 data7 = true := rfl

private def data8 : List ℕ := [1, 10, 12, 0, 1, 0, 0, 1, 0, 0, 1, 15, 2, 2, 3, 3, 5, 3, 3, 4, 0, 1, 4, 12, 0, 1, 21, 6, 2, 3, 0, 1]
private theorem verified8 : scan 3451 data8 = true := rfl

private def data9 : List ℕ := [21, 0, 1, 6, 4, 2, 0, 0, 1, 0, 1, 2, 0, 0, 1, 3, 0, 1, 3, 9, 2, 0, 0, 1, 6, 2, 2, 9, 0, 1, 3, 3]
private theorem verified9 : scan 3515 data9 = true := rfl

private def data10 : List ℕ := [2, 0, 0, 1, 12, 2, 2, 0, 1, 5, 3, 2, 4, 6, 0, 1, 3, 0, 1, 0, 1, 2, 0, 1, 7, 6, 0, 1, 3, 0, 1, 3]
private theorem verified10 : scan 3579 data10 = true := rfl

private def data11 : List ℕ := [0, 1, 12, 3, 2, 6, 3, 5, 0, 1, 4, 6, 2, 4, 0, 0, 1, 0, 1, 2, 21, 2, 5, 3, 0, 1, 3, 0, 1, 0, 1, 2]
private theorem verified11 : scan 3643 data11 = true := rfl

private def data12 : List ℕ := [15, 0, 1, 30, 3, 2, 0, 1, 4, 21, 0, 1, 6, 0, 1, 3, 0, 1, 6, 3, 2, 6, 3, 11, 9, 3, 4, 0, 1, 4, 0, 0]
private theorem verified12 : scan 3707 data12 = true := rfl

private def data13 : List ℕ := [1, 6, 2, 2, 0, 1, 5, 3, 2, 5, 6, 0, 1, 0, 1, 2, 0, 1, 7, 15, 2, 10, 3, 5, 5, 0, 0, 1, 12, 2, 2, 0]
private theorem verified13 : scan 3771 data13 = true := rfl

private def data14 : List ℕ := [1, 7, 3, 2, 5, 12, 0, 1, 0, 0, 1, 15, 2, 2, 0, 1, 7, 3, 2, 5, 6, 0, 1, 0, 1, 2, 30, 0, 1, 6, 3, 2]
private theorem verified14 : scan 3835 data14 = true := rfl

private def data15 : List ℕ := [3, 5, 5, 6, 0, 1, 0, 1, 2, 0, 0, 1, 0, 1, 2, 0, 0, 1, 3, 2, 2, 3, 0, 1, 0, 1, 2, 6, 2, 5, 9, 3]
private theorem verified15 : scan 3899 data15 = true := rfl

private def data16 : List ℕ := [4, 3, 0, 1, 18, 5, 2, 15, 4, 5, 6, 3, 7, 0, 1, 5, 6, 2, 4, 0, 0, 1, 0, 1, 2, 0, 1, 5, 0, 0, 1, 3]
private theorem verified16 : scan 3963 data16 = true := rfl

private def data17 : List ℕ := [0, 1, 3, 4, 2, 3, 3, 7, 9, 3, 8, 0, 0, 1, 12, 0, 1, 6, 5, 2, 3, 3, 5, 0, 1, 5, 0, 1, 4, 6, 2, 4]
private theorem verified17 : scan 4027 data17 = true := rfl

private def data18 : List ℕ := [0, 0, 1, 3, 0, 1, 21, 4, 2, 3, 0, 1, 18, 3, 2, 6, 4, 4, 0, 0, 1, 0, 1, 2, 0, 1, 4, 3, 2, 5, 3, 0]
private theorem verified18 : scan 4091 data18 = true := rfl

private def data19 : List ℕ := [1, 0, 0, 1, 6, 2, 2, 9, 3, 11, 3, 0, 1, 9, 5, 2, 18, 4, 4, 24, 3, 7, 6, 0, 1, 6, 5, 2, 0, 1, 13, 0]
private theorem verified19 : scan 4155 data19 = true := rfl

private def data20 : List ℕ := [0, 1, 30, 2, 2, 0, 0, 1, 3, 2, 2, 0, 0, 1, 3, 2, 2, 0, 1, 7, 0, 0, 1, 18, 2, 2, 0, 0, 1, 3, 2, 2]
private theorem verified20 : scan 4219 data20 = true := rfl

private def data21 : List ℕ := [0, 1, 8, 0, 1, 4, 9, 0, 1, 3, 4, 2, 3, 5, 5, 6, 3, 7, 9, 4, 5, 6, 0, 1, 6, 5, 2, 0, 0, 1, 6, 2]
private theorem verified21 : scan 4283 data21 = true := rfl

private def data22 : List ℕ := [2, 0, 1, 10, 3, 0, 1, 6, 0, 1, 3, 4, 2, 0, 1, 5, 9, 2, 20, 27, 5, 4, 0, 1, 4, 0, 1, 8, 9, 2, 5, 0]
private theorem verified22 : scan 4347 data22 = true := rfl

private def data23 : List ℕ := [1, 5, 3, 2, 10, 0, 0, 1, 3, 2, 2, 9, 6, 7, 3, 0, 1, 6, 0, 1, 0, 1, 2, 0, 1, 7, 0, 1, 8, 3, 2, 4]
private theorem verified23 : scan 4411 data23 = true := rfl

private def data24 : List ℕ := [3, 8, 4, 0, 0, 1, 30, 2, 2, 0, 1, 5, 3, 2, 11, 12, 0, 1, 3, 0, 1, 0, 0, 1, 0, 1, 2, 6, 2, 5, 3, 3]
private theorem verified24 : scan 4475 data24 = true := rfl

private def data25 : List ℕ := [4, 3, 5, 4, 0, 0, 1, 6, 2, 2, 9, 0, 1, 3, 0, 1, 9, 5, 2, 12, 3, 4, 0, 1, 23, 6, 0, 1, 6, 0, 1, 3]
private theorem verified25 : scan 4539 data25 = true := rfl

private def data26 : List ℕ := [0, 1, 15, 3, 2, 9, 3, 5, 6, 0, 1, 9, 12, 2, 36, 5, 4, 0, 0, 1, 0, 1, 2, 0, 0, 1, 3, 0, 1, 3, 0, 1]
private theorem verified26 : scan 4603 data26 = true := rfl

private def data27 : List ℕ := [3, 3, 2, 0, 1, 8, 0, 1, 4, 9, 2, 4, 0, 1, 4, 3, 2, 5, 0, 1, 5, 3, 2, 5, 6, 10, 7, 0, 0, 1, 18, 0]
private theorem verified27 : scan 4667 data27 = true := rfl

private def data28 : List ℕ := [1, 0, 1, 2, 3, 2, 16, 6, 3, 7, 0, 1, 4, 27, 0, 1, 6, 4, 2, 3, 5, 5, 6, 3, 5, 12, 0, 1, 0, 0, 1, 0]
private theorem verified28 : scan 4731 data28 = true := rfl

private def data29 : List ℕ := [1, 2, 0, 0, 1, 3, 2, 2, 3, 0, 1, 0, 1, 2, 6, 2, 7, 21, 0, 1, 3, 5, 2, 9, 5, 4, 15, 3, 5, 9, 6, 7]
private theorem verified29 : scan 4795 data29 = true := rfl

private def data30 : List ℕ := [6, 0, 1, 6, 5, 2, 0, 1, 14, 0, 1, 5, 9, 2, 7, 0, 1, 4, 3, 2, 7, 15, 0, 1, 3, 0, 1, 9, 7, 2, 0, 1]
private theorem verified30 : scan 4859 data30 = true := rfl

private def data31 : List ℕ := [10, 12, 2, 7, 0, 0, 1, 0, 1, 2, 0, 1, 23, 3, 0, 1, 3, 0, 1, 3, 4, 2, 0, 0, 1, 0, 1, 2, 9, 2, 4, 3]
private theorem verified31 : scan 4923 data31 = true := rfl

private def data32 : List ℕ := [0, 1, 3, 0, 1, 15, 0, 1, 0, 1, 2, 0, 0, 1, 6, 2, 2, 0, 0, 1, 3, 2, 2, 9, 4, 5, 0, 1, 4, 6, 2, 5]
private theorem verified32 : scan 4987 data32 = true := rfl

private def data33 : List ℕ := [0, 1, 4, 3, 0, 1, 24, 6, 2, 3, 4, 5, 6, 0, 1, 0, 1, 2, 0, 1, 4, 6, 2, 7, 0, 0, 1, 3, 0, 1, 6, 0]
private theorem verified33 : scan 5051 data33 = true := rfl

private def data34 : List ℕ := [1, 3, 0, 1, 6, 3, 2, 9, 3, 4, 9, 3, 4, 15, 10, 4, 0, 1, 4, 0, 1, 5, 6, 2, 5, 3, 0, 1, 0, 1, 2, 12]
private theorem verified34 : scan 5115 data34 = true := rfl

private def data35 : List ℕ := [0, 1, 9, 3, 2, 0, 1, 10, 18, 0, 1, 9, 4, 2, 3, 0, 1, 9, 3, 2, 6, 4, 10, 6, 0, 1, 0, 0, 1, 0, 1, 2]
private theorem verified35 : scan 5179 data35 = true := rfl

private def data36 : List ℕ := [6, 2, 5, 3, 3, 11, 3, 12, 4, 0, 1, 4, 15, 2, 13, 0, 1, 5, 0, 0, 1, 18, 2, 2, 3, 4, 7, 0, 1, 10, 0, 1]
private theorem verified36 : scan 5243 data36 = true := rfl

private def data37 : List ℕ := [7, 0, 1, 4, 3, 2, 10, 3, 0, 1, 3, 4, 2, 0, 1, 8, 12, 2, 11, 6, 0, 1, 0, 1, 2, 30, 2, 8, 21, 3, 10, 3]
private theorem verified37 : scan 5307 data37 = true := rfl

private def data38 : List ℕ := [7, 5, 6, 7, 4, 0, 1, 14, 0, 1, 14, 0, 1, 5, 0, 1, 14, 3, 0, 1, 3, 0, 1, 0, 0, 1, 6, 2, 2, 21, 0, 1]
private theorem verified38 : scan 5371 data38 = true := rfl

private def data39 : List ℕ := [3, 0, 1, 0, 0, 1, 18, 0, 1, 6, 3, 2, 3, 3, 4, 6, 3, 4, 0, 1, 4, 0, 0, 1, 0, 1, 2, 3, 2, 5, 3, 3]
private theorem verified39 : scan 5435 data39 = true := rfl

private def data40 : List ℕ := [5, 0, 0, 1, 0, 1, 2, 6, 2, 7, 0, 0, 1, 3, 0, 1, 0, 1, 2, 3, 2, 7, 6, 3, 7, 3, 4, 4, 6, 0, 1, 9]
private theorem verified40 : scan 5499 data40 = true := rfl

private def data41 : List ℕ := [0, 1, 12, 0, 1, 0, 1, 2, 6, 0, 1, 12, 3, 2, 0, 1, 4, 12, 2, 4, 6, 4, 5, 3, 8, 4, 18, 7, 5, 12, 0, 1]
private theorem verified41 : scan 5563 data41 = true := rfl

private def data42 : List ℕ := [33, 6, 2, 9, 6, 10, 0, 0, 1, 6, 0, 1, 0, 0, 1, 0, 0, 1, 6, 2, 2, 0, 1, 4, 3, 2, 4, 9, 0, 1, 3, 0]
private theorem verified42 : scan 5627 data42 = true := rfl

private def data43 : List ℕ := [1, 0, 1, 2, 18, 0, 1, 12, 3, 2, 0, 1, 4, 0, 1, 4, 6, 2, 10, 3, 6, 4, 3, 0, 1, 0, 0, 1, 15, 0, 1, 9]
private theorem verified43 : scan 5691 data43 = true := rfl

private def data44 : List ℕ := [3, 2, 3, 3, 10, 6, 3, 4, 12, 4, 4, 0, 0, 1, 0, 1, 2, 6, 0, 1, 12, 3, 2, 0, 1, 11, 0, 1, 4, 0, 1, 8]
private theorem verified44 : scan 5755 data44 = true := rfl

private def data45 : List ℕ := [3, 0, 1, 3, 0, 1, 3, 4, 2, 15, 0, 1, 0, 1, 2, 0, 0, 1, 6, 0, 1, 0, 1, 2, 0, 0, 1, 6, 2, 2, 0, 0]
private theorem verified45 : scan 5819 data45 = true := rfl

private def data46 : List ℕ := [1, 3, 2, 2, 15, 4, 11, 0, 1, 4, 0, 1, 5, 18, 2, 4, 3, 5, 5, 3, 0, 1, 0, 1, 2, 6, 2, 7, 0, 1, 10, 3]
private theorem verified46 : scan 5883 data46 = true := rfl

private def data47 : List ℕ := [2, 7, 6, 0, 1, 3, 4, 2, 9, 7, 7, 6, 3, 5, 6, 5, 7, 0, 1, 4, 0, 1, 10, 0, 2, 8, 3, 7]
private theorem verified47 : scan 5947 data47 = true := rfl
theorem stern_shard2_6001_ok : SternOtherGoldbachDag.Specs.SternOddCompositeShard2Spec := by
  intro n hlo hhi hpar hn he₁ he₂
  by_cases h1 : n < 3067
  · exact scanSound verified1 n (by omega) (by change n < 3067; omega)
      (by simpa using hpar) hn he₁ he₂
  by_cases h2 : n < 3131
  · exact scanSound verified2 n (by omega) (by change n < 3131; omega)
      (by simpa using hpar) hn he₁ he₂
  by_cases h3 : n < 3195
  · exact scanSound verified3 n (by omega) (by change n < 3195; omega)
      (by simpa using hpar) hn he₁ he₂
  by_cases h4 : n < 3259
  · exact scanSound verified4 n (by omega) (by change n < 3259; omega)
      (by simpa using hpar) hn he₁ he₂
  by_cases h5 : n < 3323
  · exact scanSound verified5 n (by omega) (by change n < 3323; omega)
      (by simpa using hpar) hn he₁ he₂
  by_cases h6 : n < 3387
  · exact scanSound verified6 n (by omega) (by change n < 3387; omega)
      (by simpa using hpar) hn he₁ he₂
  by_cases h7 : n < 3451
  · exact scanSound verified7 n (by omega) (by change n < 3451; omega)
      (by simpa using hpar) hn he₁ he₂
  by_cases h8 : n < 3515
  · exact scanSound verified8 n (by omega) (by change n < 3515; omega)
      (by simpa using hpar) hn he₁ he₂
  by_cases h9 : n < 3579
  · exact scanSound verified9 n (by omega) (by change n < 3579; omega)
      (by simpa using hpar) hn he₁ he₂
  by_cases h10 : n < 3643
  · exact scanSound verified10 n (by omega) (by change n < 3643; omega)
      (by simpa using hpar) hn he₁ he₂
  by_cases h11 : n < 3707
  · exact scanSound verified11 n (by omega) (by change n < 3707; omega)
      (by simpa using hpar) hn he₁ he₂
  by_cases h12 : n < 3771
  · exact scanSound verified12 n (by omega) (by change n < 3771; omega)
      (by simpa using hpar) hn he₁ he₂
  by_cases h13 : n < 3835
  · exact scanSound verified13 n (by omega) (by change n < 3835; omega)
      (by simpa using hpar) hn he₁ he₂
  by_cases h14 : n < 3899
  · exact scanSound verified14 n (by omega) (by change n < 3899; omega)
      (by simpa using hpar) hn he₁ he₂
  by_cases h15 : n < 3963
  · exact scanSound verified15 n (by omega) (by change n < 3963; omega)
      (by simpa using hpar) hn he₁ he₂
  by_cases h16 : n < 4027
  · exact scanSound verified16 n (by omega) (by change n < 4027; omega)
      (by simpa using hpar) hn he₁ he₂
  by_cases h17 : n < 4091
  · exact scanSound verified17 n (by omega) (by change n < 4091; omega)
      (by simpa using hpar) hn he₁ he₂
  by_cases h18 : n < 4155
  · exact scanSound verified18 n (by omega) (by change n < 4155; omega)
      (by simpa using hpar) hn he₁ he₂
  by_cases h19 : n < 4219
  · exact scanSound verified19 n (by omega) (by change n < 4219; omega)
      (by simpa using hpar) hn he₁ he₂
  by_cases h20 : n < 4283
  · exact scanSound verified20 n (by omega) (by change n < 4283; omega)
      (by simpa using hpar) hn he₁ he₂
  by_cases h21 : n < 4347
  · exact scanSound verified21 n (by omega) (by change n < 4347; omega)
      (by simpa using hpar) hn he₁ he₂
  by_cases h22 : n < 4411
  · exact scanSound verified22 n (by omega) (by change n < 4411; omega)
      (by simpa using hpar) hn he₁ he₂
  by_cases h23 : n < 4475
  · exact scanSound verified23 n (by omega) (by change n < 4475; omega)
      (by simpa using hpar) hn he₁ he₂
  by_cases h24 : n < 4539
  · exact scanSound verified24 n (by omega) (by change n < 4539; omega)
      (by simpa using hpar) hn he₁ he₂
  by_cases h25 : n < 4603
  · exact scanSound verified25 n (by omega) (by change n < 4603; omega)
      (by simpa using hpar) hn he₁ he₂
  by_cases h26 : n < 4667
  · exact scanSound verified26 n (by omega) (by change n < 4667; omega)
      (by simpa using hpar) hn he₁ he₂
  by_cases h27 : n < 4731
  · exact scanSound verified27 n (by omega) (by change n < 4731; omega)
      (by simpa using hpar) hn he₁ he₂
  by_cases h28 : n < 4795
  · exact scanSound verified28 n (by omega) (by change n < 4795; omega)
      (by simpa using hpar) hn he₁ he₂
  by_cases h29 : n < 4859
  · exact scanSound verified29 n (by omega) (by change n < 4859; omega)
      (by simpa using hpar) hn he₁ he₂
  by_cases h30 : n < 4923
  · exact scanSound verified30 n (by omega) (by change n < 4923; omega)
      (by simpa using hpar) hn he₁ he₂
  by_cases h31 : n < 4987
  · exact scanSound verified31 n (by omega) (by change n < 4987; omega)
      (by simpa using hpar) hn he₁ he₂
  by_cases h32 : n < 5051
  · exact scanSound verified32 n (by omega) (by change n < 5051; omega)
      (by simpa using hpar) hn he₁ he₂
  by_cases h33 : n < 5115
  · exact scanSound verified33 n (by omega) (by change n < 5115; omega)
      (by simpa using hpar) hn he₁ he₂
  by_cases h34 : n < 5179
  · exact scanSound verified34 n (by omega) (by change n < 5179; omega)
      (by simpa using hpar) hn he₁ he₂
  by_cases h35 : n < 5243
  · exact scanSound verified35 n (by omega) (by change n < 5243; omega)
      (by simpa using hpar) hn he₁ he₂
  by_cases h36 : n < 5307
  · exact scanSound verified36 n (by omega) (by change n < 5307; omega)
      (by simpa using hpar) hn he₁ he₂
  by_cases h37 : n < 5371
  · exact scanSound verified37 n (by omega) (by change n < 5371; omega)
      (by simpa using hpar) hn he₁ he₂
  by_cases h38 : n < 5435
  · exact scanSound verified38 n (by omega) (by change n < 5435; omega)
      (by simpa using hpar) hn he₁ he₂
  by_cases h39 : n < 5499
  · exact scanSound verified39 n (by omega) (by change n < 5499; omega)
      (by simpa using hpar) hn he₁ he₂
  by_cases h40 : n < 5563
  · exact scanSound verified40 n (by omega) (by change n < 5563; omega)
      (by simpa using hpar) hn he₁ he₂
  by_cases h41 : n < 5627
  · exact scanSound verified41 n (by omega) (by change n < 5627; omega)
      (by simpa using hpar) hn he₁ he₂
  by_cases h42 : n < 5691
  · exact scanSound verified42 n (by omega) (by change n < 5691; omega)
      (by simpa using hpar) hn he₁ he₂
  by_cases h43 : n < 5755
  · exact scanSound verified43 n (by omega) (by change n < 5755; omega)
      (by simpa using hpar) hn he₁ he₂
  by_cases h44 : n < 5819
  · exact scanSound verified44 n (by omega) (by change n < 5819; omega)
      (by simpa using hpar) hn he₁ he₂
  by_cases h45 : n < 5883
  · exact scanSound verified45 n (by omega) (by change n < 5883; omega)
      (by simpa using hpar) hn he₁ he₂
  by_cases h46 : n < 5947
  · exact scanSound verified46 n (by omega) (by change n < 5947; omega)
      (by simpa using hpar) hn he₁ he₂
  exact scanSound verified47 n (by omega) (by change n < 6003; omega)
    (by simpa using hpar) hn he₁ he₂

end SternOtherGoldbachDag.SternOddCompositeShard2
