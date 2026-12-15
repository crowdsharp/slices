/- CrowdSharp Record #27026 | b49-packing-d24-density-lower = 0.00193 (385914861/200000000000) (exact: 385914861/200000000000)
   Contributor: ChubbyChaCha (solver)
   Offsite credit: N/A | Source: N/A
   Reference: https://github.com/crowdsharp/slices/tree/main/pa/b49-packing-d24-density-lower
   SHA-256: 2ff2c1ada6123db979609d77949ab985d943d6e3cb6e8358ac08727b6acdbada
-/

import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Real.Pi.Bounds

namespace SharpBounds

/-- Airtight Mathlib-bound spec for lattice sphere-packing density `Δ_24 ≥ C`:
    existence of a full-rank lattice `B` in `ℝ^24` with minimum nonzero norm squared `≥ 4 r²`
    whose packing density `(Real.pi ^ 12 / 479001600) · r^24 / |det B|` is at least `C`. -/
def target_pred (C : ℝ) : Prop :=
  ∃ (B : Matrix (Fin 24) (Fin 24) ℝ) (r : ℝ),
    0 < r ∧ B.det ≠ 0 ∧
    C * |B.det| ≤ (Real.pi ^ 12 / 479001600) * r ^ 24 ∧
    ∀ z : Fin 24 → ℤ, z ≠ 0 →
      4 * r ^ 2 ≤ ∑ i : Fin 24, (∑ j : Fin 24, B i j * (z j : ℝ)) ^ 2

end SharpBounds

namespace SharpBounds
open Matrix

private def H : Matrix (Fin 24) (Fin 24) ℤ := Matrix.of ![![8, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 2, 2, 0, 0, 0, 2, 2, 2, 0, 2, 0, -3], ![0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0, 0, 0, 2, 2, 2, 0, 2, 1], ![0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 0, 2, 2, 0, 2, 0, 0, 1], ![0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 0, 2, 2, 0, 2, 0, 1], ![0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 0, 2, 2, 0, 2, 1], ![0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 2, 2, 0, 2, 2, 0, 0, 2, 2, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 2, 2, 0, 2, 2, 0, 0, 2, 2, 0, 1], ![0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 2, 2, 0, 2, 2, 0, 0, 2, 2, 1], ![0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 2, 2, 0, 2, 2, 2, 0, 0, 0, 2, 2, 1], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 2, 0, 2, 0, 2, 0, 0, 2, 0, 2, 2, 1], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 2, 0, 0, 2, 0, 0, 2, 2, 2, 2, 2, 1], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 2, 0, 0, 0, 2, 2, 2, 0, 2, 0, 2, 1], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 1], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 1], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]]

private def J : Matrix (Fin 24) (Fin 24) ℤ := Matrix.of ![![4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 0, 0, 0, 1, 1, 1, 0, 1, 0, -3], ![0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 1, 1, 0, 1, 1], ![0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 1, 1, 0, 1, 0, 0, 1], ![0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 1, 1, 0, 1, 0, 1], ![0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 1, 1, 0, 1, 1], ![0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 0, 0, 1, 1, 0, 1], ![0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 0, 0, 1, 1, 1], ![0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 1, 1, 0, 1, 1, 1, 0, 0, 0, 1, 1, 1], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 1, 1], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 1, 0, 0, 1, 0, 0, 1, 1, 1, 1, 1, 1], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 0, 0, 0, 1, 1, 1, 0, 1, 0, 1, 1], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]]

private def T : Matrix (Fin 24) (Fin 24) ℤ := Matrix.of ![![4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 2, 2, 0, 0, 0, 2, 2, 2, 0, 2, 0, -3], ![0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 2, 1, 0, 0, 1, 2, 2, 1, 1, 1, -1], ![0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 0, 2, 2, 1, 1, 1, 0, -1], ![0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 2, 1, 1, 1, 1, 2, 2, 0, 2, 0, -1], ![0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 1, 2, 1, 1, 1, -1], ![0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 1, 1, 1, 1, 2, 1, 1, 0, -1], ![0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 1, 2, 1, 0, 1, 2, 1, 1, 1, 2, 0, -1], ![0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 0, 2, 2, 1, 0, 2, 1, -1], ![0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 0, 1, 1, 2, 1, 1, 0, 2, 1, -1], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 1, 1, 0, 1, 1, 1, 2, 0, 2, 1, -1], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 1, 0, 1, 0, 1, 2, 2, 1, 2, 1, -1], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 1, 0, 0, 1, 2, 2, 1, 1, 1, 1, -1], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 1, 2, 2, 2, 2, 2, 2, 2, 2, 1], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 1, 2, 2, 2, 2, 2], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 1, 2, 2, 2, 1], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 1], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 1], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 2, 2], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 1], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2]]

private def bits0 : ℕ → ℕ
  | 1 => 7973
  | 2 => 8559
  | 3 => 15946
  | 4 => 17118
  | 5 => 24059
  | 6 => 25521
  | 7 => 31892
  | 8 => 34236
  | 9 => 39577
  | 10 => 42195
  | 11 => 48118
  | 12 => 51042
  | 13 => 55367
  | 14 => 58893
  | 15 => 63784
  | _ => 0
private def bits1 : ℕ → ℕ
  | 1 => 68472
  | 2 => 133589
  | 3 => 197293
  | 4 => 265359
  | 5 => 329719
  | 6 => 394586
  | 7 => 462370
  | 8 => 525883
  | 9 => 593219
  | 10 => 659438
  | 11 => 722070
  | 12 => 789172
  | 13 => 852428
  | 14 => 918369
  | 15 => 985113
  | _ => 0
private def bits2 : ℕ → ℕ
  | 1 => 1051766
  | 2 => 2099145
  | 3 => 3148735
  | 4 => 4198290
  | 5 => 5243876
  | 6 => 6293595
  | 7 => 7341101
  | 8 => 16777215
  | 9 => 15725449
  | 10 => 14678070
  | 11 => 13628480
  | 12 => 12578925
  | 13 => 11533339
  | 14 => 10483620
  | 15 => 9436114
  | _ => 0

private def chunkMask : ℕ → ℕ → ℕ
  | 0 => bits0
  | 1 => bits1
  | _ => bits2

private def tab (g : Fin 3) (m : Fin 16) (k : Fin 24) : ℤ :=
  (((chunkMask g.val m.val).testBit k.val).toNat : ℤ)
private def idx (g : Fin 3) (l : Fin 4) : Fin 24 := ⟨12+4*g.val+l.val, by omega⟩
private def bit (m : Fin 16) (l : Fin 4) : ℤ := ((m.val / 2^l.val % 2 : ℕ) : ℤ)
private def par (a b c : Fin 16) (k : Fin 24) := (tab 0 a k + tab 1 b k + tab 2 c k)%2
private def wt (a b c : Fin 16) := ∑ k, par a b c k


private def word (a b c : ℕ) := bits0 a ^^^ bits1 b ^^^ bits2 c
private def count (v : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => count v n + (v.testBit n).toNat

private theorem count_eq (v k : ℕ) :
    ∑ i ∈ Finset.range k, ((v.testBit i).toNat : ℤ) = (count v k : ℤ) := by
  induction k with
  | zero => simp [count]
  | succ k ih => rw [Finset.sum_range_succ,ih,count,Nat.cast_add]

private theorem parity_bit (u v w : Bool) :
    ((u.toNat : ℤ) + v.toNat + w.toNat) % 2 = ((u ^^ v ^^ w).toNat : ℤ) := by
  cases u <;> cases v <;> cases w <;> decide

private theorem wt_count (a b c : Fin 16) :
    wt a b c = (count (word a.val b.val c.val) 24 : ℤ) := by
  have coord (k : Fin 24) : par a b c k = (((word a.val b.val c.val).testBit k.val).toNat : ℤ) := by
    unfold word par tab
    rw [Nat.testBit_xor,Nat.testBit_xor]
    exact parity_bit _ _ _
  unfold wt
  simp_rw [coord]
  exact (Fin.sum_univ_eq_sum_range (fun k => (((word a.val b.val c.val).testBit k).toNat : ℤ)) 24).trans (count_eq _ _)

private def every (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => every f n && f n

private theorem every_at {f : ℕ → Bool} {n : ℕ} (h : every f n = true) (k : ℕ) (hk : k < n) :
    f k = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    change (every f n && f n) = true at h
    have both := Bool.and_eq_true_iff.mp h
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with v|v
    · exact ih both.1 v
    · simpa only [v] using both.2


private def ok (a b c : ℕ) : Bool :=
  decide (a=0 ∧ b=0 ∧ c=0 ∨ 8 ≤ count (word a b c) 24)
private def rowOK (a : ℕ) := every (fun b => every (ok a b) 16) 16
private theorem row0 : rowOK 0 = true := rfl
private theorem row1 : rowOK 1 = true := rfl
private theorem row2 : rowOK 2 = true := rfl
private theorem row3 : rowOK 3 = true := rfl
private theorem row4 : rowOK 4 = true := rfl
private theorem row5 : rowOK 5 = true := rfl
private theorem row6 : rowOK 6 = true := rfl
private theorem row7 : rowOK 7 = true := rfl
private theorem row8 : rowOK 8 = true := rfl
private theorem row9 : rowOK 9 = true := rfl
private theorem row10 : rowOK 10 = true := rfl
private theorem row11 : rowOK 11 = true := rfl
private theorem row12 : rowOK 12 = true := rfl
private theorem row13 : rowOK 13 = true := rfl
private theorem row14 : rowOK 14 = true := rfl
private theorem row15 : rowOK 15 = true := rfl

private theorem weight (a b c : Fin 16) : a=0 ∧ b=0 ∧ c=0 ∨ 8 ≤ wt a b c := by
  have ha : rowOK a.val = true := by
    fin_cases a
    · exact row0
    · exact row1
    · exact row2
    · exact row3
    · exact row4
    · exact row5
    · exact row6
    · exact row7
    · exact row8
    · exact row9
    · exact row10
    · exact row11
    · exact row12
    · exact row13
    · exact row14
    · exact row15
  have hb := every_at (f:=fun b => every (ok a.val b) 16) ha b.val b.isLt
  have hc := every_at hb c.val c.isLt
  unfold ok at hc
  rcases of_decide_eq_true hc with ⟨ea,eb,ec⟩|h
  · exact Or.inl ⟨Fin.ext ea,Fin.ext eb,Fin.ext ec⟩
  · right
    rw [wt_count]
    exact_mod_cast h

private theorem pack (f : Fin 4 → ℤ) : ∃ m : Fin 16, ∀ l, bit m l = f l % 2 := by
  let u (l : Fin 4) := (f l % 2).toNat
  have ht (l : Fin 4) : (u l : ℤ) = f l % 2 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have hl (l : Fin 4) : u l ≤ 1 := by have := ht l; omega
  refine ⟨⟨u 0 + 2*u 1 + 4*u 2 + 8*u 3, by have := hl 0; have := hl 1; have := hl 2; have := hl 3; omega⟩,?_⟩
  intro l
  rw [← ht l]
  have h0 := hl 0; have h1 := hl 1; have h2 := hl 2; have h3 := hl 3
  fin_cases l <;> simp [bit] <;> omega

private theorem repr (x : Fin 24 → ℤ) : ∃ a b c : Fin 16, ∀ k, (J.mulVec x k)%2 = par a b c k := by
  obtain ⟨a,ha⟩ := pack (fun l => x (idx 0 l))
  obtain ⟨b,hb⟩ := pack (fun l => x (idx 1 l))
  obtain ⟨c,hc⟩ := pack (fun l => x (idx 2 l))
  refine ⟨a,b,c,?_⟩
  intro k
  let head := ∑ l : Fin 12, J k (Fin.castLE (by decide) l)*x (Fin.castLE (by decide) l)
  let part (g : Fin 3) := ∑ l, J k (idx g l)*x (idx g l)
  have decomp : J.mulVec x k = head + part 0 + part 1 + part 2 := by
    change (∑ j, J k j*x j) = _
    simp [head,part,Fin.sum_univ_succ] <;> ring_nf <;> rfl
  have ev : ∀ (k : Fin 24) (l : Fin 12), 2 ∣ J k (Fin.castLE (by decide) l) := by decide
  have hhead : head ≡ 0 [ZMOD 2] := Int.modEq_zero_iff_dvd.mpr (Finset.dvd_sum fun l _ => dvd_mul_of_dvd_left (ev k l) _)
  have tabs : ∀ (g : Fin 3) (m : Fin 16) (k : Fin 24), (∑ l, J k (idx g l)*bit m l)%2 = tab g m k := by decide
  have chunk (g : Fin 3) (m : Fin 16) (hm : ∀ l, bit m l = x (idx g l)%2) : part g ≡ tab g m k [ZMOD 2] := by
    rw [← tabs g m k]
    have h : part g ≡ ∑ l, J k (idx g l)*bit m l [ZMOD 2] := by
      apply Int.ModEq.sum
      intro l _
      apply Int.ModEq.mul_left
      rw [hm]
      simp [Int.ModEq]
    simpa [Int.ModEq] using h
  have h := ((hhead.add (chunk 0 a ha)).add (chunk 1 b hb)).add (chunk 2 c hc)
  simpa only [decomp,par,Int.ModEq,zero_add] using h

private theorem detH : H.det = 68719476736 := by
  have tri (i j : Fin 24) : i ≤ j ∨ H i j=0 := by first | (revert j; fin_cases i <;> decide) | (fin_cases i <;> fin_cases j <;> decide)
  rw [Matrix.det_of_isUpperTriangular (show H.IsUpperTriangular from fun i j h => (tri i j).resolve_left (not_le.mpr h))]
  decide

private theorem norm_div (z : Fin 24 → ℤ) : 16 ∣ ∑ k, (H.mulVec z k)^2 := by
  have entries : ∀ i j, (H.transpose * H) i j = ((8:ℤ) • (T+T.transpose)) i j := by decide
  have hg := Matrix.ext (M:=H.transpose*H) (N:=(8:ℤ) • (T+T.transpose)) entries
  refine ⟨dotProduct z (T.mulVec z),?_⟩
  change (∑ k, (H.mulVec z k)^2) = _
  simp only [sq]
  change dotProduct (H.mulVec z) (H.mulVec z) = _
  rw [← Matrix.dotProduct_transpose_mulVec H z (H.mulVec z),Matrix.mulVec_mulVec,hg,
    Matrix.smul_mulVec, dotProduct_smul,Matrix.add_mulVec,dotProduct_add,Matrix.dotProduct_transpose_mulVec]
  simp only [smul_eq_mul]
  ring

private theorem checker : ∀ (d : ℕ) (z : Fin d → ℤ),
    z ≠ 0 → Even (∑ i : Fin d, z i) →
    (2 : ℤ) ≤ ∑ i : Fin d, (z i) ^ 2 := by
  intro d z hz he
  obtain ⟨i,hi⟩ : ∃ i, z i ≠ 0 := by
    by_contra! ha
    exact hz (funext ha)
  have hp : 0 < ∑ k, (z k)^2 :=
    lt_of_lt_of_le (sq_pos_of_ne_zero hi) (Finset.single_le_sum (fun k _ => sq_nonneg (z k)) (Finset.mem_univ i))
  have hd : 2 ∣ ∑ k, ((z k)^2-z k) := Finset.dvd_sum fun k _ =>
    by simpa [mul_sub,sq] using (even_iff_two_dvd.mp (z k).even_mul_pred_self)
  rw [Finset.sum_sub_distrib] at hd
  have hs := even_iff_two_dvd.mp he
  omega

private theorem minH (z : Fin 24 → ℤ) (hz : z ≠ 0) : (32 : ℤ) ≤ ∑ k, (H.mulVec z k)^2 := by
  let w := H.mulVec z
  let t := z 23
  have wd : w ≠ 0 := fun e => hz (H.mulVec_injective_of_det_ne_zero (by rw [detH]; decide) (e.trans H.mulVec_zero.symm))
  have coeff (k j : Fin 24) : H k j = (if j=23 then 1 else 2)*J k j := by
    first | (revert j; fin_cases k <;> decide) | (fin_cases k <;> fin_cases j <;> decide)
  have oddcoeff (k j : Fin 24) : H k j % 2 = (if j=23 then 1 else 0) := by
    first | (revert j; fin_cases k <;> decide) | (fin_cases k <;> fin_cases j <;> decide)
  have wmod (k : Fin 24) : w k ≡ t [ZMOD 2] := by
    have h : ∑ j, H k j * z j ≡ ∑ j : Fin 24, (if j=23 then 1 else 0)*z j [ZMOD 2] := by
      apply Int.ModEq.sum
      intro j _
      apply Int.ModEq.mul_right
      simp only [Int.ModEq,oddcoeff]
      split <;> decide
    simpa [w,t,Matrix.mulVec,dotProduct,ite_mul] using h
  by_cases e : t % 2 = 0
  · let x (j : Fin 24) := if j=23 then t/2 else z j
    let v := J.mulVec x
    have agree (k : Fin 24) : w k = 2 * v k := by
      change (∑ j, H k j * z j) = 2 * ∑ j, J k j*x j
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [coeff]
      by_cases h : j=23
      · subst j
        simp only [x,eq_self,ite_true,one_mul]
        change J k 23 * t = _
        conv_lhs => rw [show t=2*(t/2) by omega]
        ring
      · simp [x,h,mul_assoc]
    have wnorm : (∑ k, (w k)^2) = 4 * ∑ k, (v k)^2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [agree]; ring
    obtain ⟨a,b,c,r⟩ := repr x
    change 32 ≤ ∑ k, (w k)^2
    rw [wnorm]
    rcases weight a b c with ⟨rfl,rfl,rfl⟩ | hwt
    · have zero : ∀ k : Fin 24, par 0 0 0 k = 0 := by decide
      let y (k) := v k / 2
      have vy (k) : v k = 2*y k := by
        have h : v k % 2 = 0 := (r k).trans (zero k)
        dsimp [y]; omega
      have ny : y ≠ 0 := by
        intro hy
        apply wd
        funext k
        rw [agree,vy,show y k=0 from congrFun hy k]
        norm_num
      have sums : ∀ j : Fin 24, 4 ∣ ∑ k, J k j := by decide
      have sv : 4 ∣ ∑ k, v k := by
        change 4 ∣ ∑ k, ∑ j, J k j * x j
        rw [Finset.sum_comm]
        apply Finset.dvd_sum
        intro j _
        rw [← Finset.sum_mul]
        exact dvd_mul_of_dvd_left (sums j) _
      have sy : Even (∑ k, y k) := by
        simp_rw [vy] at sv
        rw [← Finset.mul_sum] at sv
        apply even_iff_two_dvd.mpr
        omega
      have bound := checker 24 y ny sy
      have vs : ∑ k, (v k)^2 = 4*∑ k, (y k)^2 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        rw [vy]; ring
      omega
    · have low : wt a b c ≤ ∑ k, (v k)^2 := by
        apply Finset.sum_le_sum
        intro k _
        rw [← r]
        change v k % 2 ≤ (v k)^2
        by_cases h : v k=0
        · simp [h]
        · have := sq_pos_of_ne_zero h
          omega
      omega
  · have low : (24:ℤ) ≤ ∑ k, (w k)^2 := by
      have h (k : Fin 24) : (1:ℤ) ≤ (w k)^2 := by
        change 0+1 ≤ (w k)^2
        apply Int.add_one_le_iff.mpr
        apply sq_pos_of_ne_zero
        intro ek
        have he := wmod k
        exact e (by simpa [Int.ModEq,ek] using he.symm)
      simpa using Finset.sum_le_sum (s:=Finset.univ) (fun k _ => h k)
    have d : 16 ∣ ∑ k, (w k)^2 := norm_div z
    change 32 ≤ ∑ k, (w k)^2
    omega

private theorem leech : ∃ B : Matrix (Fin 24) (Fin 24) ℝ, B.det = 68719476736 ∧
    ∀ z : Fin 24 → ℤ, z ≠ 0 → (32:ℝ) ≤ ∑ i, (∑ j, B i j*(z j : ℝ))^2 := by
  let B := H.map (Int.castRingHom ℝ)
  refine ⟨B,?_,?_⟩
  · change (H.map (Int.castRingHom ℝ)).det = _
    change ((Int.castRingHom ℝ).mapMatrix H).det = _
    rw [← RingHom.map_det,detH]; norm_num
  · intro z hz
    have rows (i : Fin 24) : (∑ j, B i j*(z j : ℝ)) = ((H.mulVec z i : ℤ) : ℝ) := by
      change (∑ j, (H i j : ℝ)*(z j : ℝ)) = ((∑ j, H i j*z j : ℤ) : ℝ)
      push_cast <;> rfl
    simp_rw [rows]
    exact_mod_cast minH z hz

theorem target_bound : target_pred (12059839433774519/6250000000000000000) := by
  obtain ⟨B,d,h⟩ := leech
  have r2 := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 8)
  refine ⟨B,Real.sqrt 8,by positivity,by rw [d]; norm_num,?_,?_⟩
  · have hp : (3.14159265358979323846:ℝ) ≤ Real.pi := by linarith only [Real.pi_gt_d20]
    have q := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3.14159265358979323846) hp 12
    rw [d,abs_of_pos (by norm_num),show 24=2*12 by decide,pow_mul,r2]
    linarith only [q]
  · intro z hz
    rw [r2]
    exact le_trans (by norm_num) (h z hz)
end SharpBounds

#print axioms SharpBounds.target_bound
