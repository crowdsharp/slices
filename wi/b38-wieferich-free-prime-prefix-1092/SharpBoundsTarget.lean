import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Certified Wieferich-Free Prime Prefix: Every Odd Prime 3 ≤ p ≤ C Satisfies 2^{p−1} ≢ 1 (mod p²) (`forall 3 <= p <= C prime, 2^(p-1) % p^2 != 1  (sharp ceiling = 1092, before Meissner's 1093)`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ p : ℕ, 3 ≤ p ∧ (p : ℝ) ≤ C + 0 * (p : ℝ) ∧ Nat.Prime p → 2 ^ (p - 1) % (p ^ 2) ≠ 1

end SharpBounds

namespace SharpBounds
/-- Square-and-multiply with explicit fuel for kernel reduction. -/
private def powModFuel (b e m : ℕ) : ℕ → ℕ
  | 0 => 1 % m
  | k + 1 => if e = 0 then 1 % m else
    let r := powModFuel (b * b % m) (e / 2) m k
    if e % 2 = 1 then r * b % m else r

private theorem powModFuel_eq (b e m k : ℕ) (he : e < 2 ^ k) :
    powModFuel b e m k = Nat.powMod b e m := by
  induction k generalizing b e with
  | zero =>
    have hzero : e = 0 := by simpa using he
    subst e
    exact (Nat.powMod_zero b m).symm
  | succ k ih =>
    have hhalf : e / 2 < 2 ^ k := by
      rw [Nat.pow_succ] at he
      omega
    rw [powModFuel, Nat.powMod]
    split
    · rfl
    · rw [ih _ _ hhalf]

private def checkRange (start : ℕ) : ℕ → Bool
  | 0 => true
  | len + 1 => decide (powModFuel 2 (start - 1) (start ^ 2) 11 ≠ 1) &&
      checkRange (start + 1) len

private theorem checkedRange {start len p : ℕ}
    (checked : checkRange start len = true) (hlo : start ≤ p) (hhi : p < start + len)
    (hbound : p ≤ 1092) : 2 ^ (p - 1) % (p ^ 2) ≠ 1 := by
  induction len generalizing start with
  | zero => simp at hhi; omega
  | succ len ih =>
    have hs : powModFuel 2 (start - 1) (start ^ 2) 11 ≠ 1 ∧
        checkRange (start + 1) len = true := by
      simpa only [checkRange, Bool.and_eq_true, decide_eq_true_eq] using checked
    by_cases h : p = start
    · subst p
      simpa only [powModFuel_eq 2 (start - 1) (start ^ 2) 11 (by omega), Nat.powMod_def] using hs.1
    · exact ih hs.2 (by omega) (by omega)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 400000 in
private theorem check3 : checkRange 3 128 = true := rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 400000 in
private theorem check131 : checkRange 131 128 = true := rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 400000 in
private theorem check259 : checkRange 259 128 = true := rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 400000 in
private theorem check387 : checkRange 387 128 = true := rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 400000 in
private theorem check515 : checkRange 515 128 = true := rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 400000 in
private theorem check643 : checkRange 643 128 = true := rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 400000 in
private theorem check771 : checkRange 771 128 = true := rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 400000 in
private theorem check899 : checkRange 899 128 = true := rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 400000 in
private theorem check1027 : checkRange 1027 66 = true := rfl

theorem target_bound : target_pred (1092 : ℝ) := by
  rintro p ⟨hl, hu, _⟩
  have hp : (p : ℝ) ≤ 1092 := by simpa using hu
  have hb : p ≤ 1092 := by exact_mod_cast hp
  by_cases h3 : p < 131
  · exact checkedRange check3 (by omega) h3 hb
  by_cases h131 : p < 259
  · exact checkedRange check131 (by omega) h131 hb
  by_cases h259 : p < 387
  · exact checkedRange check259 (by omega) h259 hb
  by_cases h387 : p < 515
  · exact checkedRange check387 (by omega) h387 hb
  by_cases h515 : p < 643
  · exact checkedRange check515 (by omega) h515 hb
  by_cases h643 : p < 771
  · exact checkedRange check643 (by omega) h643 hb
  by_cases h771 : p < 899
  · exact checkedRange check771 (by omega) h771 hb
  by_cases h899 : p < 1027
  · exact checkedRange check899 (by omega) h899 hb
  exact checkedRange check1027 (by omega) (by omega) hb

end SharpBounds

#print axioms SharpBounds.target_bound
