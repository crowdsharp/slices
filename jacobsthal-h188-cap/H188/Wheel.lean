import JacobsthalFormal.Periodicity

namespace JacobsthalH188

open JacobsthalLean JacobsthalFormal

def wheel : ℕ := 15015

/-- The successive counts in the first `count` positions after `start`, including zero. -/
def prefixFrom (q start : ℕ) : (count acc : ℕ) → List ℕ
  | 0, acc => [acc]
  | n + 1, acc => acc :: prefixFrom q (start + 1) n
      (acc + if intCoprime ((start : ℤ) + 1) q then 1 else 0)

private theorem prefixFrom_length (q start count acc : ℕ) :
    (prefixFrom q start count acc).length = count + 1 := by
  induction count generalizing start acc with
  | zero => rfl
  | succ _ ih => simp [prefixFrom, ih]

private theorem prefixFrom_get (q start count acc i : ℕ)
    (hi : i < (prefixFrom q start count acc).length) :
    (prefixFrom q start count acc)[i] = acc + coprimeCount q (start : ℤ) i := by
  induction count generalizing start acc i with
  | zero =>
    have : i = 0 := by simpa [prefixFrom] using hi
    subst i
    simp [prefixFrom, coprimeCount_zero]
  | succ n ih =>
    cases i with
    | zero => simp [prefixFrom, coprimeCount_zero]
    | succ i =>
      simp only [prefixFrom, List.getElem_cons_succ]
      rw [ih]
      rw [show i + 1 = 1 + i by omega, coprimeCount_add, coprimeCount_succ,
        coprimeCount_zero]
      simp [Nat.cast_add, add_assoc]

private def wheelPrefix : List ℕ := prefixFrom wheel 0 (2 * wheel) 0

/-- Counts for all translates modulo the wheel, by subtracting two prefix counts. -/
def wheelWindows (r : ℕ) : List ℕ :=
  List.zipWith (· - ·) (wheelPrefix.drop r) (wheelPrefix.take wheel)

private theorem wheelWindow_mem (a r : ℕ) (ha : a < wheel) (hr : r < wheel) :
    coprimeCount wheel (a : ℤ) r ∈ wheelWindows r := by
  have hlen : wheelPrefix.length = 2 * wheel + 1 := by
    simp [wheelPrefix, prefixFrom_length]
  have hi : a < (wheelWindows r).length := by
    simp only [wheelWindows, List.length_zipWith, List.length_drop, List.length_take, hlen]
    omega
  have he : (wheelWindows r)[a] = coprimeCount wheel (a : ℤ) r := by
    simp only [wheelWindows, List.getElem_zipWith, List.getElem_drop, List.getElem_take,
      wheelPrefix, prefixFrom_get, Nat.cast_zero, zero_add]
    rw [show r + a = a + r by omega, coprimeCount_add]
    simp
  rw [← he]
  exact List.getElem_mem _

def checkWheelLower (r v : ℕ) : Bool := (wheelWindows r).all (fun c => v ≤ c)

def checkWheelUpper (r v : ℕ) : Bool := (wheelWindows r).all (fun c => c ≤ v)

theorem wheel_lower {r v : ℕ} (hr : r < wheel) (h : checkWheelLower r v = true) :
    Lower wheel r v := by
  apply (lower_iff_residues (by decide : 0 < wheel)).mpr
  intro a ha
  simpa [checkWheelLower] using
    (List.all_eq_true.mp h _ (wheelWindow_mem a r ha hr))

theorem wheel_upper {r v : ℕ} (hr : r < wheel) (h : checkWheelUpper r v = true) :
    Upper wheel r v := by
  apply (upper_iff_residues (by decide : 0 < wheel)).mpr
  intro a ha
  simpa [checkWheelUpper] using
    (List.all_eq_true.mp h _ (wheelWindow_mem a r ha hr))

end JacobsthalH188

