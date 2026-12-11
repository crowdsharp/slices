import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Nat.Factorial.Basic

namespace SharpBounds

/-- Wilson Quotient Remainder Floor min_{17≤p≤500 Prime} (((p − 1)! + 1) / p mod p) ≥ C (Sharp 1 at p = 107) (`min_{17 <= p <= 500 prime} ((((p - 1)! + 1) / p) mod p) >= C  (0 -> sharp 1)`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ p ∈ Finset.Icc 17 500, Nat.Prime p → C ≤ (((((Nat.factorial (p - 1) + 1) / p) % p) : ℕ) : ℝ)

end SharpBounds

namespace SharpBounds
-- Modular factorial checker adapted from CrowdSharp record #47503.
/-- Reduce after each multiplication to keep the factorial computation bounded. -/
private def factorialMod (m : ℕ) : ℕ → ℕ
  | 0 => 1 % m
  | n + 1 => ((n + 1) * factorialMod m n) % m

private theorem factorialMod_eq (m n : ℕ) : factorialMod m n = Nat.factorial n % m := by
  induction n with
  | zero => rfl
  | succ n ih => rw [factorialMod, ih, Nat.factorial_succ, Nat.mul_mod_mod]

/-- The checker may skip composites, but never rejects a prime. -/
private def passesTrialDivision (p : ℕ) : Bool :=
  (List.range (min p 23)).all fun d => decide (d < 2 ∨ p % d ≠ 0)

private theorem prime_passesTrialDivision {p : ℕ} (hp : p.Prime) : passesTrialDivision p = true := by
  apply List.all_eq_true.mpr
  intro d hd
  apply decide_eq_true
  by_cases h : d < 2
  · exact Or.inl h
  · refine Or.inr (fun hz => ?_)
    have hlt := (List.mem_range.mp hd).trans_le (min_le_left p 23)
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hz) with h₁ | h₂ <;> omega

private def residueQuotient (p : ℕ) : ℕ :=
  ((factorialMod (p ^ 2) (p - 1) + 1) % (p ^ 2)) / p

private theorem residueQuotient_eq (p : ℕ) :
    residueQuotient p = ((Nat.factorial (p - 1) + 1) / p) % p := by
  rw [residueQuotient, factorialMod_eq, Nat.mod_add_mod, pow_two, Nat.mod_mul_right_div_self]

private def checkRange (start : ℕ) : ℕ → Bool
  | 0 => true
  | len + 1 =>
      (!passesTrialDivision start || decide (1 ≤ residueQuotient start)) &&
        checkRange (start + 1) len

private theorem checkedRange {start len p : ℕ} (checked : checkRange start len = true)
    (hlo : start ≤ p) (hhi : p < start + len) (hp : p.Prime) :
    1 ≤ ((Nat.factorial (p - 1) + 1) / p) % p := by
  induction len generalizing start with
  | zero => simp at hhi; omega
  | succ len ih =>
    have hs := Bool.and_eq_true_iff.mp checked
    by_cases h : p = start
    · subst p
      simpa only [prime_passesTrialDivision hp, Bool.not_true, Bool.false_or,
        decide_eq_true_eq, residueQuotient_eq] using hs.1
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
private theorem check497 : checkRange 497 4 = true := rfl

end

private theorem checkedAll (p : ℕ) (hl : 17 ≤ p) (hu : p ≤ 500) (hp : p.Prime) :
    1 ≤ ((Nat.factorial (p - 1) + 1) / p) % p := by
  by_cases h17 : p < 49
  · exact checkedRange check17 (by omega) h17 hp
  by_cases h49 : p < 81
  · exact checkedRange check49 (by omega) h49 hp
  by_cases h81 : p < 113
  · exact checkedRange check81 (by omega) h81 hp
  by_cases h113 : p < 145
  · exact checkedRange check113 (by omega) h113 hp
  by_cases h145 : p < 177
  · exact checkedRange check145 (by omega) h145 hp
  by_cases h177 : p < 209
  · exact checkedRange check177 (by omega) h177 hp
  by_cases h209 : p < 241
  · exact checkedRange check209 (by omega) h209 hp
  by_cases h241 : p < 273
  · exact checkedRange check241 (by omega) h241 hp
  by_cases h273 : p < 305
  · exact checkedRange check273 (by omega) h273 hp
  by_cases h305 : p < 337
  · exact checkedRange check305 (by omega) h305 hp
  by_cases h337 : p < 369
  · exact checkedRange check337 (by omega) h337 hp
  by_cases h369 : p < 401
  · exact checkedRange check369 (by omega) h369 hp
  by_cases h401 : p < 433
  · exact checkedRange check401 (by omega) h401 hp
  by_cases h433 : p < 465
  · exact checkedRange check433 (by omega) h433 hp
  by_cases h465 : p < 497
  · exact checkedRange check465 (by omega) h465 hp
  exact checkedRange check497 (by omega) (by omega) hp

theorem target_bound : target_pred (1 : ℝ) := by
  intro p hp hprime
  obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hp
  exact_mod_cast checkedAll p hl hu hprime

end SharpBounds

#print axioms SharpBounds.target_bound
