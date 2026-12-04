import Goldbach.LogDP

/-! A bounded descending array loop. Locality makes every update use the
original lower-index cells, even though all updates share one array. -/
set_option Elab.async false
namespace Goldbach
namespace InPlaceDP

abbrev Buffer := Array ℤ

def read (a : Buffer) (b : ℕ) : ℤ := a[b]?.getD 0

def Local (step : (ℕ → ℤ) → ℕ → ℤ) : Prop :=
  ∀ x y b, (∀ j, j ≤ b → x j = y j) → step x b = step y b

def descend (lo : ℕ) (step : (ℕ → ℤ) → ℕ → ℤ) : ℕ → Buffer → Buffer
  | 0, a => a
  | n+1, a => if lo ≤ n then
      descend lo step n (a.setIfInBounds n (step (read a) n)) else a

theorem read_set (a : Buffer) {n : ℕ} (hn : n < a.size) (v : ℤ) (b : ℕ) :
    read (a.setIfInBounds n v) b = if n=b then v else read a b := by
  simp only [read, Array.getElem?_setIfInBounds]
  by_cases h : n=b
  · subst b; simp [hn]
  · simp [h]

theorem descend_size (lo : ℕ) (step : (ℕ → ℤ) → ℕ → ℤ) (n : ℕ) (a : Buffer) :
    (descend lo step n a).size = a.size := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    simp only [descend]
    split_ifs <;> simp [ih]

theorem descend_spec (lo : ℕ) {step : (ℕ → ℤ) → ℕ → ℤ} (hloc : Local step)
    (n : ℕ) (a : Buffer) (hn : n ≤ a.size) (b : ℕ) :
    read (descend lo step n a) b =
      if lo ≤ b ∧ b < n then step (read a) b else read a b := by
  induction n generalizing a with
  | zero => simp [descend]
  | succ n ih =>
    have hn' : n < a.size := by omega
    by_cases hlo : lo ≤ n
    · rw [descend,if_pos hlo,ih _ (by simpa using (show n ≤ a.size by omega))]
      by_cases hb : b < n
      · have hlocal : step (read (a.setIfInBounds n (step (read a) n))) b =
            step (read a) b := by
          apply hloc
          intro j hj
          rw [read_set a hn']
          simp [show n ≠ j by omega]
        rw [hlocal,read_set a hn']
        simp [hb,show b < n+1 by omega,show n ≠ b by omega]
      · by_cases he : n=b
        · subst b
          simp [hlo,read_set a hn']
        · rw [read_set a hn']
          simp [hb,he,show ¬b<n+1 by omega]
    · have hall : ¬(lo ≤ b ∧ b < n+1) := by omega
      simp [descend,hlo,hall]

theorem descend_below (lo : ℕ) {step : (ℕ → ℤ) → ℕ → ℤ} (hloc : Local step)
    (n : ℕ) (a : Buffer) (hn : n ≤ a.size) {b : ℕ} (hb : b < lo) :
    read (descend lo step n a) b = read a b := by
  rw [descend_spec lo hloc n a hn]
  simp [show ¬lo ≤ b by omega]

theorem descend_above (lo : ℕ) {step : (ℕ → ℤ) → ℕ → ℤ} (hloc : Local step)
    (n : ℕ) (a : Buffer) (hn : n ≤ a.size) {b : ℕ} (hb : n ≤ b) :
    read (descend lo step n a) b = read a b := by
  rw [descend_spec lo hloc n a hn]
  simp [show ¬b < n by omega]

end InPlaceDP
end Goldbach
