import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Primality.Lucas
import Mathlib.Tactic.NormNum.Prime

namespace SharpBounds

/-- Largest exponent `n ≥ C` certified in Lean 4 for which the Thābit number `3 · 2^n - 1` is prime
    (`n = 11` gives `3 · 2^{11} - 1 = 6143`, higher exponents `n = 18, 30, ...` advance the record). -/
def target_pred (C : ℝ) : Prop :=
  ∃ n : ℕ, C ≤ (n : ℝ) ∧ Nat.Prime (3 * 2 ^ n - 1)

open Mathlib.Tactic.Primality

private theorem prime_2 : Nat.Prime 2 := by norm_num

private theorem prime_11 : Nat.Prime 11 := by norm_num

private theorem prime_47 : Nat.Prime 47 := by norm_num

private theorem prime_107 : Nat.Prime 107 := by norm_num

private theorem prime_3 : Nat.Prime 3 := by norm_num

private theorem prime_7 : Nat.Prime 7 := by norm_num

private theorem prime_257 : Nat.Prime 257 := by norm_num

private theorem prime_421 : Nat.Prime 421 := by norm_num

private theorem prime_163 : Nat.Prime 163 := by norm_num

private theorem prime_449 : Nat.Prime 449 := by norm_num

private theorem prime_719 : Nat.Prime 719 := by norm_num

private theorem prime_5 : Nat.Prime 5 := by norm_num

private theorem prime_3529 : Nat.Prime 3529 := by norm_num

private theorem prime_141161 : Nat.Prime 141161 :=
  prime_of_lucasCheck (p := 141161) (a := 3) (factorization := [(2, 3), (5, 1), (3529, 1)])
    (List.forall_mem_cons.mpr ⟨prime_2, List.forall_mem_cons.mpr ⟨prime_5, List.forall_mem_cons.mpr ⟨prime_3529, List.forall_mem_nil _⟩⟩⟩) (by decide +kernel)

private theorem prime_273426880747 : Nat.Prime 273426880747 :=
  prime_of_lucasCheck (p := 273426880747) (a := 2) (factorization := [(2, 1), (3, 1), (449, 1), (719, 1), (141161, 1)])
    (List.forall_mem_cons.mpr ⟨prime_2, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_449, List.forall_mem_cons.mpr ⟨prime_719, List.forall_mem_cons.mpr ⟨prime_141161, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_29 : Nat.Prime 29 := by norm_num

private theorem prime_19 : Nat.Prime 19 := by norm_num

private theorem prime_191 : Nat.Prime 191 := by norm_num

private theorem prime_883 : Nat.Prime 883 := by norm_num

private theorem prime_115358653 : Nat.Prime 115358653 :=
  prime_of_lucasCheck (p := 115358653) (a := 2) (factorization := [(2, 2), (3, 2), (19, 1), (191, 1), (883, 1)])
    (List.forall_mem_cons.mpr ⟨prime_2, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_19, List.forall_mem_cons.mpr ⟨prime_191, List.forall_mem_cons.mpr ⟨prime_883, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_582099763039 : Nat.Prime 582099763039 :=
  prime_of_lucasCheck (p := 582099763039) (a := 6) (factorization := [(2, 1), (3, 1), (29, 2), (115358653, 1)])
    (List.forall_mem_cons.mpr ⟨prime_2, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_29, List.forall_mem_cons.mpr ⟨prime_115358653, List.forall_mem_nil _⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_155452617710383852480161660569 : Nat.Prime 155452617710383852480161660569 :=
  prime_of_lucasCheck (p := 155452617710383852480161660569) (a := 6) (factorization := [(2, 3), (7, 1), (107, 1), (163, 1), (273426880747, 1), (582099763039, 1)])
    (List.forall_mem_cons.mpr ⟨prime_2, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_107, List.forall_mem_cons.mpr ⟨prime_163, List.forall_mem_cons.mpr ⟨prime_273426880747, List.forall_mem_cons.mpr ⟨prime_582099763039, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_302347455646305380721845816165987655769 : Nat.Prime 302347455646305380721845816165987655769 :=
  prime_of_lucasCheck (p := 302347455646305380721845816165987655769) (a := 22) (factorization := [(2, 3), (3, 1), (7, 1), (107, 1), (257, 1), (421, 1), (155452617710383852480161660569, 1)])
    (List.forall_mem_cons.mpr ⟨prime_2, List.forall_mem_cons.mpr ⟨prime_3, List.forall_mem_cons.mpr ⟨prime_7, List.forall_mem_cons.mpr ⟨prime_107, List.forall_mem_cons.mpr ⟨prime_257, List.forall_mem_cons.mpr ⟨prime_421, List.forall_mem_cons.mpr ⟨prime_155452617710383852480161660569, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩) (by decide +kernel)

private theorem prime_33451117797795934712303577408972542258970623 : Nat.Prime 33451117797795934712303577408972542258970623 :=
  prime_of_lucasCheck (p := 33451117797795934712303577408972542258970623) (a := 5) (factorization := [(2, 1), (11, 1), (47, 1), (107, 1), (302347455646305380721845816165987655769, 1)])
    (List.forall_mem_cons.mpr ⟨prime_2, List.forall_mem_cons.mpr ⟨prime_11, List.forall_mem_cons.mpr ⟨prime_47, List.forall_mem_cons.mpr ⟨prime_107, List.forall_mem_cons.mpr ⟨prime_302347455646305380721845816165987655769, List.forall_mem_nil _⟩⟩⟩⟩⟩) (by decide +kernel)

theorem prime_at_143 : Nat.Prime (3 * 2 ^ 143 - 1) :=
  prime_33451117797795934712303577408972542258970623

theorem target_bound : target_pred (143) := by
  exact ⟨143, by norm_num, prime_at_143⟩

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
