import Mathlib.Data.Nat.Periodic
import Mathlib.Data.Nat.Totient
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
Finite wheel counts. All counts use the manuscript's convention (a, a+n].
The scaled discrepancy avoids division and is suitable for exact certificates.
-/
namespace Subcubic.Wheel210
open Finset

def unitIndicator (Q n : ℕ) : ℤ := if n.Coprime Q then 1 else 0

def prefixCount (Q N : ℕ) : ℤ := ∑ i ∈ range N, unitIndicator Q (i + 1)

def block (Q a n : ℕ) : ℤ := ∑ i ∈ range n, unitIndicator Q (a + i + 1)

def mass (Q : ℕ) : ℤ := prefixCount Q Q

def scaledError (Q N : ℕ) : ℤ := (Q : ℤ) * prefixCount Q N - mass Q * N

@[simp]
theorem prefix_zero (Q : ℕ) : prefixCount Q 0 = 0 := by simp [prefixCount]

theorem prefix_succ (Q N : ℕ) :
    prefixCount Q (N + 1) = prefixCount Q N + unitIndicator Q (N + 1) := by
  simp [prefixCount, sum_range_succ]

theorem indicator_periodic (Q : ℕ) : Function.Periodic (unitIndicator Q) Q := by
  intro n
  simp [unitIndicator, Nat.coprime_add_self_left]

theorem indicator_reflect {Q n : ℕ} (hn : n ≤ Q) :
    unitIndicator Q (Q - n) = unitIndicator Q n := by
  simp only [unitIndicator, Nat.coprime_self_sub_left hn]

theorem indicator_at_period {Q : ℕ} (hQ : 2 ≤ Q) : unitIndicator Q Q = 0 := by
  simp [unitIndicator, Nat.coprime_self, show Q ≠ 1 by omega]

theorem prefix_add (Q a n : ℕ) : prefixCount Q (a + n) = prefixCount Q a + block Q a n := by
  simp only [prefixCount, block, sum_range_add]

theorem prefix_period (Q N : ℕ) : prefixCount Q (N + Q) = prefixCount Q N + mass Q := by
  induction N with
  | zero => simp [mass]
  | succ N ih =>
    rw [show N + 1 + Q = (N + Q) + 1 by omega, prefix_succ, ih, prefix_succ]
    rw [show N + Q + 1 = (N + 1) + Q by omega, indicator_periodic Q]
    ring

theorem block_eq_prefix_sub (Q a n : ℕ) : block Q a n = prefixCount Q (a + n) - prefixCount Q a := by
  rw [prefix_add]
  ring

theorem block_period (Q a n : ℕ) : block Q (a + Q) n = block Q a n := by
  simp only [block_eq_prefix_sub]
  rw [show a + Q + n = (a + n) + Q by omega, prefix_period, prefix_period]
  ring

theorem block_mod (Q a n : ℕ) : block Q (a % Q) n = block Q a n :=
  Function.Periodic.map_mod_nat (f := fun a => block Q a n) (fun a => block_period Q a n) a

theorem block_add_period (Q a n : ℕ) : block Q a (n + Q) = block Q a n + mass Q := by
  simp only [block_eq_prefix_sub]
  rw [show a + (n + Q) = (a + n) + Q by omega, prefix_period]
  ring

theorem block_decompose (Q a q s : ℕ) :
    block Q a (q * Q + s) = (q : ℤ) * mass Q + block Q a s := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show (q + 1) * Q + s = (q * Q + s) + Q by ring, block_add_period, ih]
    push_cast
    ring

theorem scaledError_period (Q N : ℕ) : scaledError Q (N + Q) = scaledError Q N := by
  simp only [scaledError, prefix_period, Nat.cast_add]
  ring

theorem scaledError_mod (Q N : ℕ) : scaledError Q (N % Q) = scaledError Q N :=
  Function.Periodic.map_mod_nat (scaledError_period Q) N

/-- The counting identity behind Lemma 3.2; no squarefreeness is needed. -/
theorem prefix_palindrome {Q : ℕ} (hQ : 2 ≤ Q) {N : ℕ} (hN : N < Q) :
    prefixCount Q (Q - 1 - N) + prefixCount Q N = mass Q := by
  induction N with
  | zero =>
    have h := prefix_succ Q (Q - 1)
    rw [show Q - 1 + 1 = Q by omega, indicator_at_period hQ] at h
    simpa [mass] using h.symm
  | succ N ih =>
    have ih' := ih (by omega)
    have hs := prefix_succ Q (Q - 1 - (N + 1))
    have he : Q - 1 - (N + 1) + 1 = Q - (N + 1) := by omega
    have he' : Q - (N + 1) = Q - 1 - N := by omega
    rw [he, indicator_reflect (by omega : N + 1 ≤ Q), he'] at hs
    rw [prefix_succ]
    linarith

/-- Integer-scaled form of r(Q-1-N) = density - r(N). -/
theorem scaledError_palindrome {Q : ℕ} (hQ : 2 ≤ Q) {N : ℕ} (hN : N < Q) :
    scaledError Q (Q - 1 - N) = mass Q - scaledError Q N := by
  have h := prefix_palindrome hQ hN
  have hn : ((Q - 1 - N : ℕ) : ℤ) = (Q : ℤ) - 1 - N := by omega
  simp only [scaledError, hn]
  nlinarith

theorem mass_eq_totient (Q : ℕ) : mass Q = (Q.totient : ℤ) := by
  have he : unitIndicator Q Q = unitIndicator Q 0 := by simp [unitIndicator]
  have hs := sum_range_succ' (unitIndicator Q) Q
  rw [sum_range_succ, he] at hs
  have hp : prefixCount Q Q = ∑ i ∈ range Q, unitIndicator Q i := by
    simpa only [prefixCount] using (add_right_cancel hs).symm
  rw [mass, hp, Nat.totient_eq_card_coprime]
  simp only [unitIndicator, Nat.coprime_comm, sum_boole]

theorem indicator_nonneg (Q n : ℕ) : 0 ≤ unitIndicator Q n := by
  unfold unitIndicator
  split_ifs <;> norm_num

theorem block_nonneg (Q a n : ℕ) : 0 ≤ block Q a n :=
  sum_nonneg (fun i _ => indicator_nonneg Q (a + i + 1))

/-- A finite, executable maximum over one period. -/
def upperEnvelope (Q n : ℕ) : ℕ := (range Q).sup (fun a => (block Q a n).toNat)

theorem block_le_upperEnvelope {Q : ℕ} (hQ : 0 < Q) (a n : ℕ) :
    block Q a n ≤ (upperEnvelope Q n : ℤ) := by
  have h := le_sup (f := fun a => (block Q a n).toNat) (mem_range.mpr (Nat.mod_lt a hQ))
  dsimp only at h
  rw [block_mod] at h
  have h' : ((block Q a n).toNat : ℤ) ≤ (upperEnvelope Q n : ℤ) := by exact_mod_cast h
  simpa only [Int.toNat_of_nonneg (block_nonneg Q a n)] using h'

theorem scaledError_bounds_of_finite {Q : ℕ} (hQ : 0 < Q) {lo hi : ℤ}
    (hc : ∀ r : Fin Q, lo ≤ scaledError Q r ∧ scaledError Q r ≤ hi) (N : ℕ) :
    lo ≤ scaledError Q N ∧ scaledError Q N ≤ hi := by
  simpa only [scaledError_mod] using hc ⟨N % Q, Nat.mod_lt N hQ⟩

end Subcubic.Wheel210
