import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime

namespace SharpBounds

/-- Exact Count of Wilson Primes p ≤ 600 Satisfying (p − 1)! ≡ −1 (mod p²) (`#{p <= 600 prime : p^2 | ((p - 1)! + 1)} = C = 3  ({5, 13, 563})`). -/
def target_pred (C : ℝ) : Prop :=
  (((Finset.Icc 2 600).filter (fun p => p.Prime ∧ (p ^ 2) ∣ (Nat.factorial (p - 1) + 1))).card : ℝ) = C

end SharpBounds

namespace SharpBounds
/-- Reduce after each multiplication to keep the factorial computation bounded. -/
private def factorialMod (m : ℕ) : ℕ → ℕ
  | 0 => 1 % m
  | n + 1 => ((n + 1) * factorialMod m n) % m

private theorem factorialMod_eq (m n : ℕ) : factorialMod m n = Nat.factorial n % m := by
  induction n with
  | zero => rfl
  | succ n ih => rw [factorialMod, ih, Nat.factorial_succ, Nat.mul_mod_mod]

private def checkWilson (p : ℕ) : Bool :=
  decide (((factorialMod (p ^ 2) (p - 1) + 1) % (p ^ 2) = 0) ↔ p = 5 ∨ p = 13 ∨ p = 563)

private def checkRange (start : ℕ) : ℕ → Bool
  | 0 => true
  | len + 1 => checkWilson start && checkRange (start + 1) len

private theorem checkedRange {start len p : ℕ} (checked : checkRange start len = true)
    (hlo : start ≤ p) (hhi : p < start + len) :
    (p ^ 2) ∣ (Nat.factorial (p - 1) + 1) ↔ p = 5 ∨ p = 13 ∨ p = 563 := by
  induction len generalizing start with
  | zero => simp at hhi; omega
  | succ len ih =>
    have hs : checkWilson start = true ∧ checkRange (start + 1) len = true := by
      simpa only [checkRange, Bool.and_eq_true] using checked
    by_cases h : p = start
    · subst p
      simpa only [checkWilson, decide_eq_true_eq, factorialMod_eq, Nat.mod_add_mod,
        Nat.dvd_iff_mod_eq_zero] using hs.1
    · exact ih hs.2 (by omega) (by omega)

section

set_option maxRecDepth 12000
set_option maxHeartbeats 400000

private theorem check2 : checkRange 2 32 = true := rfl
private theorem check34 : checkRange 34 32 = true := rfl
private theorem check66 : checkRange 66 32 = true := rfl
private theorem check98 : checkRange 98 32 = true := rfl
private theorem check130 : checkRange 130 32 = true := rfl
private theorem check162 : checkRange 162 32 = true := rfl
private theorem check194 : checkRange 194 32 = true := rfl
private theorem check226 : checkRange 226 32 = true := rfl
private theorem check258 : checkRange 258 32 = true := rfl
private theorem check290 : checkRange 290 32 = true := rfl
private theorem check322 : checkRange 322 32 = true := rfl
private theorem check354 : checkRange 354 32 = true := rfl
private theorem check386 : checkRange 386 32 = true := rfl
private theorem check418 : checkRange 418 32 = true := rfl
private theorem check450 : checkRange 450 32 = true := rfl
private theorem check482 : checkRange 482 32 = true := rfl
private theorem check514 : checkRange 514 32 = true := rfl
private theorem check546 : checkRange 546 32 = true := rfl
private theorem check578 : checkRange 578 23 = true := rfl

end

private theorem residueAll (p : ℕ) (hl : 2 ≤ p) (hu : p ≤ 600) :
    (p ^ 2) ∣ (Nat.factorial (p - 1) + 1) ↔ p = 5 ∨ p = 13 ∨ p = 563 := by
  by_cases h2 : p < 34
  · exact checkedRange check2 (by omega) h2
  by_cases h34 : p < 66
  · exact checkedRange check34 (by omega) h34
  by_cases h66 : p < 98
  · exact checkedRange check66 (by omega) h66
  by_cases h98 : p < 130
  · exact checkedRange check98 (by omega) h98
  by_cases h130 : p < 162
  · exact checkedRange check130 (by omega) h130
  by_cases h162 : p < 194
  · exact checkedRange check162 (by omega) h162
  by_cases h194 : p < 226
  · exact checkedRange check194 (by omega) h194
  by_cases h226 : p < 258
  · exact checkedRange check226 (by omega) h226
  by_cases h258 : p < 290
  · exact checkedRange check258 (by omega) h258
  by_cases h290 : p < 322
  · exact checkedRange check290 (by omega) h290
  by_cases h322 : p < 354
  · exact checkedRange check322 (by omega) h322
  by_cases h354 : p < 386
  · exact checkedRange check354 (by omega) h354
  by_cases h386 : p < 418
  · exact checkedRange check386 (by omega) h386
  by_cases h418 : p < 450
  · exact checkedRange check418 (by omega) h418
  by_cases h450 : p < 482
  · exact checkedRange check450 (by omega) h450
  by_cases h482 : p < 514
  · exact checkedRange check482 (by omega) h482
  by_cases h514 : p < 546
  · exact checkedRange check514 (by omega) h514
  by_cases h546 : p < 578
  · exact checkedRange check546 (by omega) h546
  exact checkedRange check578 (by omega) (by omega)

private theorem checkedAll (p : ℕ) (hl : 2 ≤ p) (hu : p ≤ 600) :
    (Nat.Prime p ∧ (p ^ 2) ∣ (Nat.factorial (p - 1) + 1)) ↔ p = 5 ∨ p = 13 ∨ p = 563 := by
  rw [residueAll p hl hu]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  rcases h with rfl | rfl | rfl <;> norm_num

theorem target_bound : target_pred (3 : ℝ) := by
  have hcard : (Finset.Icc 2 600 |>.filter
      (fun p => p.Prime ∧ (p^2) ∣ (Nat.factorial (p-1)+1))).card = 3 := by
    have he : (Finset.Icc 2 600 |>.filter
        (fun p => p.Prime ∧ (p^2) ∣ (Nat.factorial (p-1)+1))) =
          ({5,13,563} : Finset ℕ) := by
      apply Finset.ext
      intro p
      constructor
      · intro hp
        obtain ⟨hmem,hpred⟩ := Finset.mem_filter.mp hp
        obtain ⟨h₁,h₂⟩ := Finset.mem_Icc.mp hmem
        simpa using (checkedAll p h₁ h₂).mp hpred
      · intro hp
        simp only [Finset.mem_insert,Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl
        all_goals
          exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr (by decide),
            (checkedAll _ (by decide) (by decide)).mpr (by decide)⟩
    rw [he]
    decide +kernel
  norm_num [target_pred,hcard]
end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
