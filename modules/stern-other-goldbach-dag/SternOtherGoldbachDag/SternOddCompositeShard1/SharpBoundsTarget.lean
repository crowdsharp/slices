import SternOtherGoldbachDag.Specs
import Mathlib.Data.Nat.Sqrt

open scoped Classical

namespace SternOtherGoldbachDag.SternOddCompositeShard1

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

private def checkAt (n : ℕ) : ℕ → Bool
  | 0 => trial n
  | b+1 => payment n (b+1)

private theorem checkAtSound {n b : ℕ} (h : checkAt n b = true) (hn : ¬ Nat.Prime n) :
    Specs.HasPrimePlusTwiceSquare n := by
  cases b with
  | zero => exact (hn (trialSound h)).elim
  | succ b =>
    change payment n (b+1) = true at h
    obtain ⟨hbound, hprime⟩ := Bool.and_eq_true_iff.mp h
    have hsize := Nat.le_of_ble_eq_true hbound
    exact ⟨n-2*(b+1)^2, b+1, trialSound hprime, by omega, by omega⟩

private def scan (lo : ℕ) : List ℕ → Bool
  | [] => true
  | b :: bs => checkAt lo b && scan (lo + 2) bs

private theorem scanSound {lo : ℕ} {bs : List ℕ} (h : scan lo bs = true) (n : ℕ)
    (hlo : lo ≤ n) (hhi : n < lo + 2*bs.length) (hpar : n % 2 = lo % 2)
    (hn : ¬ Nat.Prime n) : Specs.HasPrimePlusTwiceSquare n := by
  induction bs generalizing lo with
  | nil => simp at hhi; omega
  | cons b bs ih =>
    have hc := Bool.and_eq_true_iff.mp h
    by_cases he : n = lo
    · subst n
      exact checkAtSound hc.1 hn
    · exact ih hc.2 (by omega) (by simp at hhi; omega) (by omega)

private def data1 : List ℕ := [1, 0, 0, 1, 0, 0, 1, 0, 1, 2, 0, 0, 1, 3, 0, 1, 0, 0, 1, 0, 1, 2, 0, 1, 5, 0, 0, 1, 3, 0, 1, 0]
private theorem verified1 : scan 9 data1 = true := rfl

private def data2 : List ℕ := [0, 1, 3, 0, 1, 0, 1, 2, 0, 1, 4, 6, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1, 2, 3, 2, 5, 3, 0, 1, 0, 1, 2]
private theorem verified2 : scan 73 data2 = true := rfl

private def data3 : List ℕ := [0, 0, 1, 6, 2, 2, 0, 0, 1, 3, 0, 1, 6, 0, 1, 0, 1, 2, 0, 1, 5, 0, 0, 1, 3, 2, 2, 0, 0, 1, 0, 0]
private theorem verified3 : scan 137 data3 = true := rfl

private def data4 : List ℕ := [1, 6, 2, 2, 3, 0, 1, 3, 3, 2, 6, 0, 1, 0, 0, 1, 0, 1, 2, 0, 0, 1, 3, 2, 2, 0, 1, 4, 0, 1, 4, 0]
private theorem verified4 : scan 201 data4 = true := rfl

private def data5 : List ℕ := [1, 8, 0, 0, 1, 3, 0, 1, 0, 0, 1, 3, 2, 2, 0, 1, 7, 3, 2, 4, 6, 0, 1, 0, 0, 1, 0, 1, 2, 6, 2, 5]
private theorem verified5 : scan 265 data5 = true := rfl

private def data6 : List ℕ := [3, 0, 1, 3, 0, 1, 6, 4, 2, 0, 0, 1, 0, 1, 2, 0, 1, 4, 3, 0, 1, 3, 0, 1, 3, 0, 1, 0, 1, 2, 0, 1]
private theorem verified6 : scan 329 data6 = true := rfl

private def data7 : List ℕ := [10, 9, 0, 1, 0, 1, 2, 3, 0, 1, 9, 3, 2, 0, 0, 1, 6, 2, 2, 0, 0, 1, 3, 0, 1, 0, 1, 2, 0, 1, 4, 6]
private theorem verified7 : scan 393 data7 = true := rfl

private def data8 : List ℕ := [0, 1, 0, 0, 1, 0, 1, 2, 6, 2, 7, 0, 1, 5, 3, 0, 1, 0, 1, 2, 3, 0, 1, 0, 1, 2, 0, 1, 5, 6, 2, 4]
private theorem verified8 : scan 457 data8 = true := rfl

private def data9 : List ℕ := [0, 0, 1, 3, 2, 2, 6, 4, 5, 3, 0, 1, 9, 0, 1, 6, 4, 2, 0, 1, 7, 0, 1, 8, 0, 0, 1, 3, 0, 1, 3, 9]
private theorem verified9 : scan 521 data9 = true := rfl

private def data10 : List ℕ := [2, 0, 1, 5, 0, 1, 5, 0, 0, 1, 3, 0, 1, 3, 0, 1, 0, 0, 1, 9, 2, 2, 6, 0, 1, 3, 3, 2, 0, 0, 1, 0]
private theorem verified10 : scan 585 data10 = true := rfl

private def data11 : List ℕ := [1, 2, 0, 1, 5, 0, 0, 1, 3, 2, 2, 3, 0, 1, 0, 1, 2, 0, 1, 10, 6, 0, 1, 3, 5, 2, 0, 1, 4, 12, 0, 1]
private theorem verified11 : scan 649 data11 = true := rfl

private def data12 : List ℕ := [6, 4, 2, 0, 1, 4, 6, 0, 1, 6, 0, 1, 3, 0, 1, 0, 1, 2, 6, 0, 1, 6, 0, 1, 0, 1, 2, 12, 0, 1, 0, 1]
private theorem verified12 : scan 713 data12 = true := rfl

private def data13 : List ℕ := [2, 3, 2, 4, 18, 0, 1, 3, 4, 2, 0, 1, 4, 9, 2, 5, 0, 0, 1, 3, 2, 2, 0, 0, 1, 0, 0, 1, 6, 2, 2, 0]
private theorem verified13 : scan 777 data13 = true := rfl

private def data14 : List ℕ := [1, 4, 3, 2, 7, 12, 0, 1, 0, 0, 1, 0, 1, 2, 6, 2, 5, 3, 0, 1, 0, 0, 1, 0, 1, 2, 6, 2, 8, 3, 3, 5]
private theorem verified14 : scan 841 data14 = true := rfl

private def data15 : List ℕ := [3, 0, 1, 0, 1, 2, 15, 0, 1, 9, 3, 2, 0, 1, 5, 6, 0, 1, 0, 1, 2, 0, 1, 4, 0, 1, 5, 3, 2, 14, 3, 0]
private theorem verified15 : scan 905 data15 = true := rfl

private def data16 : List ℕ := [1, 0, 1, 2, 0, 1, 7, 0, 1, 5, 3, 0, 1, 3, 0, 1, 3, 4, 2, 12, 0, 1, 0, 1, 2, 0, 0, 1, 6, 2, 2, 0]
private theorem verified16 : scan 969 data16 = true := rfl

private def data17 : List ℕ := [0, 1, 3, 0, 1, 6, 4, 2, 0, 0, 1, 6, 2, 2, 0, 0, 1, 3, 0, 1, 9, 7, 2, 3, 3, 4, 6, 0, 1, 0, 0, 1]
private theorem verified17 : scan 1033 data17 = true := rfl

private def data18 : List ℕ := [0, 1, 2, 0, 1, 7, 0, 1, 5, 3, 0, 1, 3, 0, 1, 3, 0, 1, 6, 3, 2, 9, 3, 5, 9, 3, 4, 0, 0, 1, 18, 2]
private theorem verified18 : scan 1097 data18 = true := rfl

private def data19 : List ℕ := [2, 0, 1, 5, 3, 0, 1, 6, 8, 2, 0, 1, 4, 0, 1, 7, 0, 1, 8, 3, 0, 1, 3, 7, 2, 3, 0, 1, 0, 1, 2, 0]
private theorem verified19 : scan 1161 data19 = true := rfl

private def data20 : List ℕ := [1, 7, 0, 0, 1, 3, 0, 1, 3, 5, 2, 3, 0, 1, 6, 3, 2, 0, 1, 4, 6, 2, 4, 9, 5, 11, 0, 0, 1, 0, 1, 2]
private theorem verified20 : scan 1225 data20 = true := rfl

private def data21 : List ℕ := [0, 0, 1, 3, 0, 1, 0, 0, 1, 0, 1, 2, 9, 2, 10, 0, 0, 1, 3, 0, 1, 6, 4, 2, 3, 3, 5, 9, 3, 5, 6, 4]
private theorem verified21 : scan 1289 data21 = true := rfl

private def data22 : List ℕ := [4, 6, 5, 4, 0, 1, 8, 0, 1, 5, 0, 1, 5, 3, 0, 1, 3, 7, 2, 3, 4, 7, 12, 0, 1, 15, 4, 2, 0, 1, 4, 24]
private theorem verified22 : scan 1353 data22 = true := rfl

private def data23 : List ℕ := [2, 7, 9, 0, 1, 0, 0, 1, 0, 1, 2, 0, 1, 11, 3, 0, 1, 0, 0, 1, 3, 0, 1, 9, 3, 2, 3, 0, 1, 12, 3, 2]
private theorem verified23 : scan 1417 data23 = true := rfl

private def data24 : List ℕ := [0, 0, 1, 0, 0, 1, 0, 1, 2, 0, 1, 4, 3, 2, 5, 0, 1, 4, 3, 2, 4, 0, 1, 7, 3, 0, 1, 9, 5, 2, 3, 0]
private theorem verified24 : scan 1481 data24 = true := rfl

private def data25 : List ℕ := [1, 12, 0, 1, 0, 1, 2, 0, 1, 4, 6, 0, 1, 0, 1, 2, 3, 0, 1, 0, 1, 2, 3, 2, 5, 6, 0, 1, 0, 1, 2, 0]
private theorem verified25 : scan 1545 data25 = true := rfl

private def data26 : List ℕ := [0, 1, 0, 1, 2, 0, 0, 1, 3, 0, 1, 3, 4, 2, 0, 1, 4, 6, 2, 5, 9, 4, 4, 3, 0, 1, 9, 0, 1, 0, 0, 1]
private theorem verified26 : scan 1609 data26 = true := rfl

private def data27 : List ℕ := [6, 2, 2, 6, 3, 10, 3, 3, 4, 6, 0, 1, 0, 0, 1, 21, 2, 2, 0, 1, 5, 3, 2, 5, 0, 0, 1, 3, 2, 2, 0, 1]
private theorem verified27 : scan 1673 data27 = true := rfl

private def data28 : List ℕ := [8, 3, 0, 1, 9, 0, 1, 3, 0, 1, 15, 0, 1, 9, 3, 2, 6, 3, 4, 9, 0, 1, 6, 0, 1, 0, 0, 1, 6, 2, 2, 9]
private theorem verified28 : scan 1737 data28 = true := rfl

private def data29 : List ℕ := [0, 1, 3, 3, 2, 0, 1, 4, 15, 2, 4, 0, 1, 5, 3, 0, 1, 18, 5, 2, 3, 4, 7, 0, 1, 5, 21, 2, 7, 6, 0, 1]
private theorem verified29 : scan 1801 data29 = true := rfl

private def data30 : List ℕ := [3, 0, 1, 0, 0, 1, 0, 0, 1, 6, 2, 2, 0, 1, 4, 3, 2, 4, 0, 1, 4, 0, 1, 4, 0, 1, 5, 3, 2, 5, 3, 5]
private theorem verified30 : scan 1865 data30 = true := rfl

private def data31 : List ℕ := [5, 0, 0, 1, 15, 2, 2, 6, 4, 10, 0, 0, 1, 12, 2, 2, 6, 4, 4, 3, 3, 7, 0, 1, 7, 0, 1, 4, 6, 0, 1, 3]
private theorem verified31 : scan 1929 data31 = true := rfl

private def data32 : List ℕ := [0, 1, 0, 0, 1, 0, 1, 2, 9, 0, 1, 3, 0, 1, 3, 5, 2, 0, 0, 1, 9, 2, 2, 0, 1, 4, 3, 2, 4, 6, 0, 1]
private theorem verified32 : scan 1993 data32 = true := rfl

private def data33 : List ℕ := [3, 4, 2, 0, 1, 5, 0, 1, 10, 6, 2, 5, 0, 0, 1, 0, 0, 1, 9, 2, 2, 0, 1, 5, 3, 2, 7, 0, 0, 1, 3, 2]
private theorem verified33 : scan 2057 data33 = true := rfl

private def data34 : List ℕ := [2, 24, 6, 7, 0, 0, 1, 6, 0, 1, 0, 0, 1, 3, 2, 2, 0, 1, 8, 3, 0, 1, 9, 7, 2, 3, 4, 4, 12, 0, 1, 6]
private theorem verified34 : scan 2121 data34 = true := rfl

private def data35 : List ℕ := [4, 2, 9, 5, 4, 12, 3, 10, 6, 0, 1, 0, 1, 2, 0, 1, 8, 12, 0, 1, 3, 7, 2, 3, 6, 4, 0, 0, 1, 0, 1, 2]
private theorem verified35 : scan 2185 data35 = true := rfl

private def data36 : List ℕ := [9, 0, 1, 3, 3, 2, 3, 5, 8, 0, 0, 1, 0, 1, 2, 6, 0, 1, 3, 0, 1, 3, 0, 1, 0, 1, 2, 9, 2, 8, 0, 0]
private theorem verified36 : scan 2249 data36 = true := rfl

private def data37 : List ℕ := [1, 3, 2, 2, 15, 5, 4, 3, 3, 5, 0, 1, 5, 0, 0, 1, 6, 0, 1, 0, 1, 2, 0, 1, 5, 15, 2, 7, 3, 0, 1, 3]
private theorem verified37 : scan 2313 data37 = true := rfl

private def data38 : List ℕ := [0, 1, 0, 0, 1, 12, 0, 1, 0, 1, 2, 0, 1, 4, 6, 2, 4, 0, 1, 4, 0, 1, 4, 0, 1, 5, 3, 2, 5, 3, 0, 1]
private theorem verified38 : scan 2377 data38 = true := rfl

private def data39 : List ℕ := [0, 1, 2, 0, 1, 10, 6, 2, 17, 0, 1, 11, 3, 0, 1, 6, 0, 1, 0, 1, 2, 6, 2, 5, 6, 3, 10, 3, 5, 4, 9, 0]
private theorem verified39 : scan 2441 data39 = true := rfl

private def data40 : List ℕ := [1, 27, 4, 2, 6, 7, 5, 6, 0, 1, 12, 5, 2, 0, 1, 4, 15, 0, 1, 0, 1, 2, 0, 0, 1, 9, 0, 1, 3, 4, 2, 3]
private theorem verified40 : scan 2505 data40 = true := rfl

private def data41 : List ℕ := [3, 4, 9, 3, 10, 0, 1, 4, 9, 2, 4, 0, 0, 1, 3, 2, 2, 6, 8, 5, 0, 1, 11, 6, 0, 1, 0, 1, 2, 3, 2, 8]
private theorem verified41 : scan 2569 data41 = true := rfl

private def data42 : List ℕ := [0, 1, 7, 3, 2, 5, 12, 0, 1, 3, 4, 2, 0, 0, 1, 0, 1, 2, 12, 0, 1, 3, 0, 1, 3, 0, 1, 0, 0, 1, 0, 1]
private theorem verified42 : scan 2633 data42 = true := rfl

private def data43 : List ℕ := [2, 0, 1, 4, 3, 0, 1, 0, 0, 1, 3, 0, 1, 15, 3, 2, 0, 0, 1, 6, 2, 2, 0, 1, 4, 3, 0, 1, 0, 1, 2, 3]
private theorem verified43 : scan 2697 data43 = true := rfl

private def data44 : List ℕ := [2, 4, 6, 0, 1, 3, 4, 2, 0, 1, 4, 6, 2, 7, 0, 0, 1, 3, 0, 1, 0, 0, 1, 3, 2, 2, 6, 3, 5, 0, 1, 4]
private theorem verified44 : scan 2761 data44 = true := rfl

private def data45 : List ℕ := [6, 2, 4, 12, 0, 1, 0, 1, 2, 0, 1, 5, 6, 0, 1, 3, 0, 1, 0, 1, 2, 12, 2, 10, 6, 3, 8, 0, 1, 4, 18, 0]
private theorem verified45 : scan 2825 data45 = true := rfl

private def data46 : List ℕ := [1, 6, 4, 2, 0, 1, 5, 0, 1, 5, 0, 1, 10, 3, 0, 1, 3, 6, 2, 0, 1, 7, 6, 2, 5, 0, 1, 14, 3, 2, 4, 6]
private theorem verified46 : scan 2889 data46 = true := rfl

private def data47 : List ℕ := [0, 1, 0, 1, 2, 0, 1, 5, 0, 0, 1, 3, 2, 2, 3, 11, 4, 3, 3, 10, 15, 4, 10, 0, 0]
private theorem verified47 : scan 2953 data47 = true := rfl
theorem stern_shard1_3001_ok : SternOtherGoldbachDag.Specs.SternOddCompositeShard1Spec := by
  intro n hlo hhi hpar hn
  by_cases h1 : n < 73
  · exact scanSound verified1 n (by omega) (by change n < 73; omega) (by simpa using hpar) hn
  by_cases h2 : n < 137
  · exact scanSound verified2 n (by omega) (by change n < 137; omega) (by simpa using hpar) hn
  by_cases h3 : n < 201
  · exact scanSound verified3 n (by omega) (by change n < 201; omega) (by simpa using hpar) hn
  by_cases h4 : n < 265
  · exact scanSound verified4 n (by omega) (by change n < 265; omega) (by simpa using hpar) hn
  by_cases h5 : n < 329
  · exact scanSound verified5 n (by omega) (by change n < 329; omega) (by simpa using hpar) hn
  by_cases h6 : n < 393
  · exact scanSound verified6 n (by omega) (by change n < 393; omega) (by simpa using hpar) hn
  by_cases h7 : n < 457
  · exact scanSound verified7 n (by omega) (by change n < 457; omega) (by simpa using hpar) hn
  by_cases h8 : n < 521
  · exact scanSound verified8 n (by omega) (by change n < 521; omega) (by simpa using hpar) hn
  by_cases h9 : n < 585
  · exact scanSound verified9 n (by omega) (by change n < 585; omega) (by simpa using hpar) hn
  by_cases h10 : n < 649
  · exact scanSound verified10 n (by omega) (by change n < 649; omega) (by simpa using hpar) hn
  by_cases h11 : n < 713
  · exact scanSound verified11 n (by omega) (by change n < 713; omega) (by simpa using hpar) hn
  by_cases h12 : n < 777
  · exact scanSound verified12 n (by omega) (by change n < 777; omega) (by simpa using hpar) hn
  by_cases h13 : n < 841
  · exact scanSound verified13 n (by omega) (by change n < 841; omega) (by simpa using hpar) hn
  by_cases h14 : n < 905
  · exact scanSound verified14 n (by omega) (by change n < 905; omega) (by simpa using hpar) hn
  by_cases h15 : n < 969
  · exact scanSound verified15 n (by omega) (by change n < 969; omega) (by simpa using hpar) hn
  by_cases h16 : n < 1033
  · exact scanSound verified16 n (by omega) (by change n < 1033; omega) (by simpa using hpar) hn
  by_cases h17 : n < 1097
  · exact scanSound verified17 n (by omega) (by change n < 1097; omega) (by simpa using hpar) hn
  by_cases h18 : n < 1161
  · exact scanSound verified18 n (by omega) (by change n < 1161; omega) (by simpa using hpar) hn
  by_cases h19 : n < 1225
  · exact scanSound verified19 n (by omega) (by change n < 1225; omega) (by simpa using hpar) hn
  by_cases h20 : n < 1289
  · exact scanSound verified20 n (by omega) (by change n < 1289; omega) (by simpa using hpar) hn
  by_cases h21 : n < 1353
  · exact scanSound verified21 n (by omega) (by change n < 1353; omega) (by simpa using hpar) hn
  by_cases h22 : n < 1417
  · exact scanSound verified22 n (by omega) (by change n < 1417; omega) (by simpa using hpar) hn
  by_cases h23 : n < 1481
  · exact scanSound verified23 n (by omega) (by change n < 1481; omega) (by simpa using hpar) hn
  by_cases h24 : n < 1545
  · exact scanSound verified24 n (by omega) (by change n < 1545; omega) (by simpa using hpar) hn
  by_cases h25 : n < 1609
  · exact scanSound verified25 n (by omega) (by change n < 1609; omega) (by simpa using hpar) hn
  by_cases h26 : n < 1673
  · exact scanSound verified26 n (by omega) (by change n < 1673; omega) (by simpa using hpar) hn
  by_cases h27 : n < 1737
  · exact scanSound verified27 n (by omega) (by change n < 1737; omega) (by simpa using hpar) hn
  by_cases h28 : n < 1801
  · exact scanSound verified28 n (by omega) (by change n < 1801; omega) (by simpa using hpar) hn
  by_cases h29 : n < 1865
  · exact scanSound verified29 n (by omega) (by change n < 1865; omega) (by simpa using hpar) hn
  by_cases h30 : n < 1929
  · exact scanSound verified30 n (by omega) (by change n < 1929; omega) (by simpa using hpar) hn
  by_cases h31 : n < 1993
  · exact scanSound verified31 n (by omega) (by change n < 1993; omega) (by simpa using hpar) hn
  by_cases h32 : n < 2057
  · exact scanSound verified32 n (by omega) (by change n < 2057; omega) (by simpa using hpar) hn
  by_cases h33 : n < 2121
  · exact scanSound verified33 n (by omega) (by change n < 2121; omega) (by simpa using hpar) hn
  by_cases h34 : n < 2185
  · exact scanSound verified34 n (by omega) (by change n < 2185; omega) (by simpa using hpar) hn
  by_cases h35 : n < 2249
  · exact scanSound verified35 n (by omega) (by change n < 2249; omega) (by simpa using hpar) hn
  by_cases h36 : n < 2313
  · exact scanSound verified36 n (by omega) (by change n < 2313; omega) (by simpa using hpar) hn
  by_cases h37 : n < 2377
  · exact scanSound verified37 n (by omega) (by change n < 2377; omega) (by simpa using hpar) hn
  by_cases h38 : n < 2441
  · exact scanSound verified38 n (by omega) (by change n < 2441; omega) (by simpa using hpar) hn
  by_cases h39 : n < 2505
  · exact scanSound verified39 n (by omega) (by change n < 2505; omega) (by simpa using hpar) hn
  by_cases h40 : n < 2569
  · exact scanSound verified40 n (by omega) (by change n < 2569; omega) (by simpa using hpar) hn
  by_cases h41 : n < 2633
  · exact scanSound verified41 n (by omega) (by change n < 2633; omega) (by simpa using hpar) hn
  by_cases h42 : n < 2697
  · exact scanSound verified42 n (by omega) (by change n < 2697; omega) (by simpa using hpar) hn
  by_cases h43 : n < 2761
  · exact scanSound verified43 n (by omega) (by change n < 2761; omega) (by simpa using hpar) hn
  by_cases h44 : n < 2825
  · exact scanSound verified44 n (by omega) (by change n < 2825; omega) (by simpa using hpar) hn
  by_cases h45 : n < 2889
  · exact scanSound verified45 n (by omega) (by change n < 2889; omega) (by simpa using hpar) hn
  by_cases h46 : n < 2953
  · exact scanSound verified46 n (by omega) (by change n < 2953; omega) (by simpa using hpar) hn
  exact scanSound verified47 n (by omega) (by change n < 3003; omega) (by simpa using hpar) hn

end SternOtherGoldbachDag.SternOddCompositeShard1
