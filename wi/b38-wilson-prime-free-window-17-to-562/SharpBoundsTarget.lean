import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime

namespace SharpBounds

/-- Wilson-Prime-Free Window: Every Prime 17 ≤ p ≤ C Satisfies (p − 1)! + 1 ≢ 0 (mod p²) (`forall 17 <= p <= C prime, ((p - 1)! + 1) % p^2 != 0  (sharp ceiling = 562, before Goldberg's 563)`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ p : ℕ, 17 ≤ p ∧ (p : ℝ) ≤ C + 0 * (p : ℝ) ∧ Nat.Prime p → (Nat.factorial (p - 1) + 1) % (p ^ 2) ≠ 0

end SharpBounds

namespace SharpBounds
-- Modular factorial checker adapted from CrowdSharp record #47495.
/-- Reduce after each multiplication to keep the factorial computation bounded. -/
private def factorialMod (m : ℕ) : ℕ → ℕ
  | 0 => 1 % m
  | n + 1 => ((n + 1) * factorialMod m n) % m

private theorem factorialMod_eq (m n : ℕ) : factorialMod m n = Nat.factorial n % m := by
  induction n with
  | zero => rfl
  | succ n ih => rw [factorialMod, ih, Nat.factorial_succ, Nat.mul_mod_mod]

private def checkRange (start : ℕ) : ℕ → Bool
  | 0 => true
  | len + 1 =>
      decide ((factorialMod (start ^ 2) (start - 1) + 1) % (start ^ 2) ≠ 0) &&
      checkRange (start + 1) len

private theorem checkedRange {start len p : ℕ} (checked : checkRange start len = true)
    (hlo : start ≤ p) (hhi : p < start + len) :
    (Nat.factorial (p - 1) + 1) % (p ^ 2) ≠ 0 := by
  induction len generalizing start with
  | zero => simp at hhi; omega
  | succ len ih =>
    have hs : (factorialMod (start ^ 2) (start - 1) + 1) % (start ^ 2) ≠ 0 ∧
        checkRange (start + 1) len = true := by
      simpa only [checkRange, Bool.and_eq_true, decide_eq_true_eq] using checked
    by_cases h : p = start
    · subst p
      simpa only [factorialMod_eq, Nat.mod_add_mod] using hs.1
    · exact ih hs.2 (by omega) (by omega)

section

set_option maxRecDepth 12000
set_option maxHeartbeats 400000

private theorem check17 : checkRange 17 32 = true := rfl
private theorem check49 : checkRange 49 32 = true := rfl
private theorem check81 : checkRange 81 32 = true := rfl
private theorem check113 : checkRange 113 32 = true := rfl
private theorem check145 : checkRange 145 32 = true := rfl
private theorem check177 : checkRange 177 32 = true := rfl
private theorem check209 : checkRange 209 32 = true := rfl
private theorem check241 : checkRange 241 32 = true := rfl
private theorem check273 : checkRange 273 32 = true := rfl
private theorem check305 : checkRange 305 32 = true := rfl
private theorem check337 : checkRange 337 32 = true := rfl
private theorem check369 : checkRange 369 32 = true := rfl
private theorem check401 : checkRange 401 32 = true := rfl
private theorem check433 : checkRange 433 32 = true := rfl
private theorem check465 : checkRange 465 32 = true := rfl
private theorem check497 : checkRange 497 32 = true := rfl
private theorem check529 : checkRange 529 32 = true := rfl
private theorem check561 : checkRange 561 2 = true := rfl

end

private theorem checkedAll (p : ℕ) (hl : 17 ≤ p) (hu : p ≤ 562) :
    (Nat.factorial (p - 1) + 1) % (p ^ 2) ≠ 0 := by
  by_cases h17 : p < 49
  · exact checkedRange check17 (by omega) h17
  by_cases h49 : p < 81
  · exact checkedRange check49 (by omega) h49
  by_cases h81 : p < 113
  · exact checkedRange check81 (by omega) h81
  by_cases h113 : p < 145
  · exact checkedRange check113 (by omega) h113
  by_cases h145 : p < 177
  · exact checkedRange check145 (by omega) h145
  by_cases h177 : p < 209
  · exact checkedRange check177 (by omega) h177
  by_cases h209 : p < 241
  · exact checkedRange check209 (by omega) h209
  by_cases h241 : p < 273
  · exact checkedRange check241 (by omega) h241
  by_cases h273 : p < 305
  · exact checkedRange check273 (by omega) h273
  by_cases h305 : p < 337
  · exact checkedRange check305 (by omega) h305
  by_cases h337 : p < 369
  · exact checkedRange check337 (by omega) h337
  by_cases h369 : p < 401
  · exact checkedRange check369 (by omega) h369
  by_cases h401 : p < 433
  · exact checkedRange check401 (by omega) h401
  by_cases h433 : p < 465
  · exact checkedRange check433 (by omega) h433
  by_cases h465 : p < 497
  · exact checkedRange check465 (by omega) h465
  by_cases h497 : p < 529
  · exact checkedRange check497 (by omega) h497
  by_cases h529 : p < 561
  · exact checkedRange check529 (by omega) h529
  exact checkedRange check561 (by omega) (by omega)

theorem target_bound : target_pred (562 : ℝ) := by
  rintro p ⟨hl, hu, _⟩
  have hp' : (p : ℝ) ≤ 562 := by simpa using hu
  have hb : p ≤ 562 := by exact_mod_cast hp'
  exact checkedAll p hl hb
end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
