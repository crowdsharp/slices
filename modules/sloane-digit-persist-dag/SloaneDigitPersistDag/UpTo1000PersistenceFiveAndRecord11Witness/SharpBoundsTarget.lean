import SloaneDigitPersistDag.Specs

open scoped Classical

namespace SloaneDigitPersistDag.UpTo1000PersistenceFiveAndRecord11Witness

open SloaneDigitPersistDag.Specs

private theorem product_bound (n : ℕ) : 0 < n → (Nat.digits 10 n).prod ≤ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    by_cases h : n < 10
    · rw [Nat.digits_of_lt _ _ hn.ne' h]
      simp
    · have hdpos : 0 < n / 10 := by omega
      have hdlt : n / 10 < n := by omega
      have ihd := ih _ hdlt hdpos
      rw [Nat.digits_def' (by decide : 1 < 10) hn, List.prod_cons]
      have hb := Nat.mul_le_mul (show n % 10 ≤ 9 by omega) ihd
      omega

private theorem product_strict (n : ℕ) (hn : 10 ≤ n) : (Nat.digits 10 n).prod < n := by
  have hdpos : 0 < n / 10 := by omega
  have hb := Nat.mul_le_mul (show n % 10 ≤ 9 by omega) (product_bound _ hdpos)
  rw [Nat.digits_def' (by decide : 1 < 10) (by omega : 0 < n), List.prod_cons]
  omega
private def digitsRun : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k+1, n => if n = 0 then [] else (n % 10) :: digitsRun k (n/10)

private theorem digitsRunCorrect (k n : ℕ) (hn : n < 10^k) :
    digitsRun k n = Nat.digits 10 n := by
  induction k generalizing n with
  | zero =>
    have he : n = 0 := by simpa using Nat.lt_one_iff.mp (by simpa using hn)
    subst n
    simp [digitsRun]
  | succ k ih =>
    by_cases he : n = 0
    · subst n
      simp [digitsRun]
    · have hdec : n / 10 < 10^k := (Nat.div_lt_iff_lt_mul (by decide : 0 < 10)).mpr
        (by rwa [← Nat.pow_succ])
      rw [Nat.digits_def' (by decide : 1 < 10) (Nat.pos_of_ne_zero he)]
      simp only [digitsRun, ite_eq_right he, ih _ hdec]

private def step (n : ℕ) : ℕ :=
  if n < 10 then n else (digitsRun 15 n).prod

private theorem stepCorrect (n : ℕ) (h : n < 10^15) : step n = digitProd10 n := by
  simp only [step, digitProd10, digitsRunCorrect 15 n h]

private theorem stepCap (n : ℕ) (h : n < 10^15) : step n < 10^15 := by
  rw [stepCorrect n h]
  by_cases hs : n < 10
  · simpa only [digitProd10, ite_eq_left hs] using h
  · have hstrict := product_strict n (by omega)
    exact (show digitProd10 n < n by simpa only [digitProd10, ite_eq_right hs] using hstrict).trans h

private def eval : ℕ → ℕ → ℕ
  | 0, n => n
  | k+1, n => eval k (step n)

private theorem evalCorrect (k n : ℕ) (hn : n < 10^15) : eval k n = (digitProd10^[k]) n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [eval, Function.iterate_succ_apply, ih _ (stepCap n hn), stepCorrect n hn]

private def scan : ℕ → ℕ → Bool
  | 0, _ => true
  | k+1, lo => Nat.blt (eval 5 lo) 10 && scan k (lo+1)

private theorem scanSound {k lo : ℕ} (h : scan k lo = true)
    (n : ℕ) (hlo : lo ≤ n) (hhi : n < lo + k) : eval 5 n < 10 := by
  induction k generalizing lo with
  | zero => omega
  | succ k ih =>
    have he := Bool.and_eq_true_iff.mp h
    by_cases hn : n = lo
    · subst n
      exact Nat.le_of_ble_eq_true he.1
    · exact ih he.2 (by omega) (by omega)

private theorem scanned1 : scan 50 0 = true := rfl
private theorem scanned2 : scan 50 50 = true := rfl
private theorem scanned3 : scan 50 100 = true := rfl
private theorem scanned4 : scan 50 150 = true := rfl
private theorem scanned5 : scan 50 200 = true := rfl
private theorem scanned6 : scan 50 250 = true := rfl
private theorem scanned7 : scan 50 300 = true := rfl
private theorem scanned8 : scan 50 350 = true := rfl
private theorem scanned9 : scan 50 400 = true := rfl
private theorem scanned10 : scan 50 450 = true := rfl
private theorem scanned11 : scan 50 500 = true := rfl
private theorem scanned12 : scan 50 550 = true := rfl
private theorem scanned13 : scan 50 600 = true := rfl
private theorem scanned14 : scan 50 650 = true := rfl
private theorem scanned15 : scan 50 700 = true := rfl
private theorem scanned16 : scan 50 750 = true := rfl
private theorem scanned17 : scan 50 800 = true := rfl
private theorem scanned18 : scan 50 850 = true := rfl
private theorem scanned19 : scan 50 900 = true := rfl
private theorem scanned20 : scan 50 950 = true := rfl
private theorem scanned21 : scan 1 1000 = true := rfl

private theorem recordTen : 10 ≤ eval 10 277777788888899 := by decide
private theorem recordEleven : eval 11 277777788888899 < 10 := by decide
theorem le1000_persist5_rec11_ok : SloaneDigitPersistDag.Specs.UpTo1000PersistenceFiveAndRecord11WitnessSpec := by
  constructor
  · intro n hn
    have hcap : n < 10^15 := by omega
    rw [← evalCorrect 5 n hcap]
    by_cases h1 : n < 50
    · exact scanSound scanned1 n (by omega) h1
    by_cases h2 : n < 100
    · exact scanSound scanned2 n (by omega) h2
    by_cases h3 : n < 150
    · exact scanSound scanned3 n (by omega) h3
    by_cases h4 : n < 200
    · exact scanSound scanned4 n (by omega) h4
    by_cases h5 : n < 250
    · exact scanSound scanned5 n (by omega) h5
    by_cases h6 : n < 300
    · exact scanSound scanned6 n (by omega) h6
    by_cases h7 : n < 350
    · exact scanSound scanned7 n (by omega) h7
    by_cases h8 : n < 400
    · exact scanSound scanned8 n (by omega) h8
    by_cases h9 : n < 450
    · exact scanSound scanned9 n (by omega) h9
    by_cases h10 : n < 500
    · exact scanSound scanned10 n (by omega) h10
    by_cases h11 : n < 550
    · exact scanSound scanned11 n (by omega) h11
    by_cases h12 : n < 600
    · exact scanSound scanned12 n (by omega) h12
    by_cases h13 : n < 650
    · exact scanSound scanned13 n (by omega) h13
    by_cases h14 : n < 700
    · exact scanSound scanned14 n (by omega) h14
    by_cases h15 : n < 750
    · exact scanSound scanned15 n (by omega) h15
    by_cases h16 : n < 800
    · exact scanSound scanned16 n (by omega) h16
    by_cases h17 : n < 850
    · exact scanSound scanned17 n (by omega) h17
    by_cases h18 : n < 900
    · exact scanSound scanned18 n (by omega) h18
    by_cases h19 : n < 950
    · exact scanSound scanned19 n (by omega) h19
    by_cases h20 : n < 1000
    · exact scanSound scanned20 n (by omega) h20
    exact scanSound scanned21 n (by omega) (by omega)
  · have hcap : 277777788888899 < 10^15 := by decide
    rw [← evalCorrect 10 _ hcap, ← evalCorrect 11 _ hcap]
    exact ⟨recordTen, recordEleven⟩

end SloaneDigitPersistDag.UpTo1000PersistenceFiveAndRecord11Witness
