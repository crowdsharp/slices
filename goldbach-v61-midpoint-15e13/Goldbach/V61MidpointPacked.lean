import Goldbach.V61MidpointFirstBands

namespace Goldbach
namespace MidpointPacked

/-- Decode one 36-bit record carrying an offset and two floor square roots. -/
private def validRow (modulus maxD half packed : ℕ) : Bool :=
  let d := packed % 1024
  let x := (packed / 1024) % 8192
  let y := (packed / 8388608) % 8192
  let a := half - d
  let b := half + d
  decide (d ≤ maxD) && decide (1 < a) &&
    (Nat.gcd a modulus == 1) && (Nat.gcd b modulus == 1) &&
    (Nat.gcd a (2 * half) == 1) &&
    decide (x * x < a) && decide (a < (x + 1) * (x + 1)) &&
    decide (y * y < b) && decide (b < (y + 1) * (y + 1))

/-- Kernel-reducible validation of consecutive records, least significant record first. -/
def check (modulus maxD : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | count + 1, half, packed =>
    validRow modulus maxD half packed &&
      check modulus maxD count (half + 1) (packed / 68719476736)

private theorem witness_of_validRow {modulus maxD half packed : ℕ}
    (h : validRow modulus maxD half packed = true)
    (hp : (2 * maxD) ^ 25 < (2 * half) ^ 23) :
    ∃ d, d ≤ maxD ∧ MidpointCertificate half modulus d := by
  simp only [validRow, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, and_assoc] at h
  obtain ⟨hd, ha, haMod, hbMod, hab, hla, hua, hlb, hub⟩ := h
  refine ⟨packed % 1024, hd, ha, haMod, hbMod, hab, ?_, ?_, ?_⟩
  · exact ne_sq_of_strict_sq_bracket (by simpa only [pow_two] using hla)
      (by simpa only [pow_two] using hua)
  · exact ne_sq_of_strict_sq_bracket (by simpa only [pow_two] using hlb)
      (by simpa only [pow_two] using hub)
  · exact (Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 hd) 25).trans_lt hp

private theorem validRow_of_check {modulus maxD start count packed half : ℕ}
    (h : check modulus maxD count start packed = true)
    (hlo : start ≤ half) (hhi : half < start + count) :
    ∃ row, validRow modulus maxD half row = true := by
  induction count generalizing start packed with
  | zero => omega
  | succ count ih =>
    simp only [check, Bool.and_eq_true] at h
    by_cases he : half = start
    · subst half
      exact ⟨packed, h.1⟩
    · exact ih h.2 (by omega) (by omega)

/-- Coverage of the half-input interval [start, start + count). -/
def Covered (modulus maxD start count : ℕ) : Prop :=
  ∀ ⦃half⦄, start ≤ half → half < start + count →
    ∃ d, d ≤ maxD ∧ MidpointCertificate half modulus d

theorem covered_of_check {modulus maxD start count packed : ℕ}
    (h : check modulus maxD count start packed = true)
    (hp : (2 * maxD) ^ 25 < (2 * start) ^ 23) :
    Covered modulus maxD start count := by
  intro half hlo hhi
  obtain ⟨row, hr⟩ := validRow_of_check h hlo hhi
  exact witness_of_validRow hr
    (hp.trans_le (Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 hlo) 23))

theorem Covered.append {modulus maxD start count next : ℕ}
    (left : Covered modulus maxD start count)
    (right : Covered modulus maxD (start + count) next) :
    Covered modulus maxD start (count + next) := by
  intro half hlo hhi
  by_cases h : half < start + count
  · exact left hlo h
  · exact right (by omega) (by omega)

end MidpointPacked
end Goldbach
