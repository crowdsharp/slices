/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/la/b34-lagrange-four-squares-nonneg-characterization/ (exclude .lake/) -/

import Mathlib.NumberTheory.SumFourSquares
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace SharpBounds

/-- Hilbert's Tenth Over ℚ Positive-Rational Quantifier Elimination: Minimum Squares Defining x ∈ ℚ_{≥0} (`min {s : forall q : Q >= 0, exists x_1..x_s : Q, q = sum x_i^2} = C = 4  (q = 7 fails for s = 3)`). -/
def target_pred (C : ℝ) : Prop :=
  (∃ s : ℕ, (s : ℝ) ≤ C ∧ ∀ n : ℕ, ∃ f : Fin s → ℚ, (n : ℚ) = Finset.univ.sum (fun i => (f i) ^ 2)) ∧ (∀ s : ℕ, (s : ℝ) < C → ¬ (∀ n : ℕ, ∃ f : Fin s → ℚ, (n : ℚ) = Finset.univ.sum (fun i => (f i) ^ 2)))

private theorem square_mod_four (a : ℕ) : a^2%4 = a%2 := by
  have h : a%4%2 = a%2 := Nat.mod_mod_of_dvd a (by decide)
  rw [Nat.pow_mod, ← h]
  have hb := Nat.mod_lt a (by decide : 0 < 4)
  interval_cases a%4 <;> norm_num

private theorem square_mod_eight (a : ℕ) : a^2%8 = 0 ∨ a^2%8 = 1 ∨ a^2%8 = 4 := by
  rw [Nat.pow_mod]
  have h := Nat.mod_lt a (by decide : 0 < 8)
  interval_cases a%8 <;> norm_num

private theorem odd_square_mod_eight (a : ℕ) (ha : a%2 ≠ 0) : a^2%8 = 1 := by
  have h : a%8%2 = a%2 := Nat.mod_mod_of_dvd a (by decide)
  rw [← h] at ha
  rw [Nat.pow_mod]
  have hb := Nat.mod_lt a (by decide : 0 < 8)
  interval_cases a%8 <;> norm_num at ha <;> norm_num

private theorem reduce_three (a b c k : ℕ) (h : a^2+b^2+c^2=4*k) :
    (a/2)^2+(b/2)^2+(c/2)^2=k := by
  have hmods : a%2+b%2+c%2=0 := by
    have ha := square_mod_four a
    have hb := square_mod_four b
    have hc := square_mod_four c
    have h1 := Nat.mod_add_div (a^2) 4
    have h2 := Nat.mod_add_div (b^2) 4
    have h3 := Nat.mod_add_div (c^2) 4
    omega
  have h' : 4*((a/2)^2+(b/2)^2+(c/2)^2)=4*k := by
    calc
      _ = (2*(a/2))^2+(2*(b/2))^2+(2*(c/2))^2 := by ring
      _ = a^2+b^2+c^2 := by
        rw [show 2*(a/2)=a by omega,show 2*(b/2)=b by omega,show 2*(c/2)=c by omega]
      _ = _ := h
  exact Nat.eq_of_mul_eq_mul_left (by decide) h'

private theorem no_three_nat (d : ℕ) :
    0 < d → ∀ a b c : ℕ, a^2+b^2+c^2 ≠ 7*d^2 := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro hd a b c he
    by_cases hE : d % 2 = 0
    · have hh : a^2+b^2+c^2 = 4*(7*(d/2)^2) := calc
        _ = 7*d^2 := he
        _ = 7*(2*(d/2))^2 := by rw [show 2*(d/2)=d by omega]
        _ = _ := by ring
      exact ih (d/2) (by omega) (by omega) (a/2) (b/2) (c/2) (reduce_three a b c _ hh)
    · have hm : (7*d^2)%8 = 7 := by rw [Nat.mul_mod,odd_square_mod_eight d hE]
      have ha := square_mod_eight a
      have hb := square_mod_eight b
      have hc := square_mod_eight c
      have h1 := Nat.mod_add_div (a^2) 8
      have h2 := Nat.mod_add_div (b^2) 8
      have h3 := Nat.mod_add_div (c^2) 8
      have h4 := Nat.mod_add_div (7*d^2) 8
      omega

private theorem sq_abs_cast (z : ℤ) : ((z.natAbs^2 : ℕ) : ℤ) = z^2 := by
  rw [← Int.natAbs_pow]
  exact Int.natAbs_of_nonneg (sq_nonneg z)

private theorem no_three_rat (a b c : ℚ) : a^2+b^2+c^2 ≠ 7 := by
  intro h
  let d : ℕ := a.den*b.den*c.den
  let A : ℤ := a.num*(b.den:ℤ)*(c.den:ℤ)
  let B : ℤ := b.num*(a.den:ℤ)*(c.den:ℤ)
  let C : ℤ := c.num*(a.den:ℤ)*(b.den:ℤ)
  have hd : 0 < d := Nat.mul_pos (Nat.mul_pos a.den_pos b.den_pos) c.den_pos
  have clear (x : ℚ) : x*(x.den:ℚ) = (x.num:ℚ) :=
    (eq_div_iff (by exact_mod_cast x.den_ne_zero)).1 x.num_div_den.symm
  have ha : a*(d:ℚ) = (A:ℚ) := by
    push_cast [d,A]
    rw [← mul_assoc,← mul_assoc,clear]
  have hb : b*(d:ℚ) = (B:ℚ) := by
    push_cast [d,B]
    calc
      _ = (b*(b.den:ℚ))*a.den*c.den := by ring
      _ = _ := by rw [clear]
  have hc : c*(d:ℚ) = (C:ℚ) := by
    push_cast [d,C]
    calc
      _ = (c*(c.den:ℚ))*a.den*b.den := by ring
      _ = _ := by rw [clear]
  have hs : (A:ℚ)^2+(B:ℚ)^2+(C:ℚ)^2=7*(d:ℚ)^2 := by
    rw [← ha,← hb,← hc]
    linear_combination (d:ℚ)^2 * h
  have hi : A^2+B^2+C^2=7*(d:ℤ)^2 := by exact_mod_cast hs
  have habs (z : ℤ) : (z.natAbs:ℤ)^2 = z^2 := by
    rw [← Nat.cast_pow]
    exact sq_abs_cast z
  have hn : A.natAbs^2+B.natAbs^2+C.natAbs^2=7*d^2 := by
    apply Int.ofNat_inj.mp
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,habs] using hi
  exact no_three_nat d hd _ _ _ hn

theorem target_bound : target_pred 4 := by
  constructor
  · refine ⟨4,by norm_num,?_⟩
    intro n
    obtain ⟨a,b,c,d,hn⟩ := Nat.sum_four_squares n
    refine ⟨![(a:ℚ),(b:ℚ),(c:ℚ),(d:ℚ)],?_⟩
    rw [Fin.sum_univ_four]
    change (n:ℚ) = (a:ℚ)^2+(b:ℚ)^2+(c:ℚ)^2+(d:ℚ)^2
    exact_mod_cast hn.symm
  · intro s hs h
    have hs' : s < 4 := by exact_mod_cast hs
    obtain ⟨f,hf⟩ := h 7
    interval_cases s
    · simp at hf
    · rw [Fin.sum_univ_one] at hf
      exact no_three_rat (f 0) 0 0 (by simpa using hf.symm)
    · rw [Fin.sum_univ_two] at hf
      exact no_three_rat (f 0) (f 1) 0 (by simpa using hf.symm)
    · rw [Fin.sum_univ_three] at hf
      exact no_three_rat (f 0) (f 1) (f 2) (by simpa [add_assoc] using hf.symm)

#print axioms target_bound

end SharpBounds
