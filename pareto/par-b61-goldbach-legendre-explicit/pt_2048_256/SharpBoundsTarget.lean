import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime

set_option maxHeartbeats 400000

private theorem goldbach_block_0 (m : ℕ) (hmin : 2≤m) (hmax : m≤33) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q=2*m := by
  interval_cases m
  · exact ⟨2, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 11, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 13, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 13, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 17, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 19, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 19, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 23, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 23, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 23, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 29, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 31, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 31, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 31, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 37, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 37, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 41, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 43, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 43, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 47, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 47, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 47, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 53, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 53, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 53, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 59, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 61, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 61, by norm_num, by norm_num, by norm_num⟩

private theorem goldbach_block_1 (m : ℕ) (hmin : 34≤m) (hmax : m≤65) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q=2*m := by
  interval_cases m
  · exact ⟨7, 61, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 67, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 67, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 71, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 73, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 73, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 73, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 79, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 79, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 83, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 83, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 83, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 89, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 89, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 89, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 79, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 97, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 97, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 101, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 103, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 103, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 107, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 109, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 109, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 113, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 113, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 113, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 109, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 113, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 113, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 109, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 127, by norm_num, by norm_num, by norm_num⟩

private theorem goldbach_block_2 (m : ℕ) (hmin : 66≤m) (hmax : m≤97) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q=2*m := by
  interval_cases m
  · exact ⟨5, 127, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 131, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 131, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 131, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 137, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 139, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 139, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 139, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 137, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 139, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 149, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 151, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 151, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 151, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 157, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 157, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 157, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 163, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 163, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 167, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 167, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 167, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 173, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 173, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 173, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 179, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 181, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 181, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 181, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 179, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 181, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 191, by norm_num, by norm_num, by norm_num⟩

private theorem goldbach_block_3 (m : ℕ) (hmin : 98≤m) (hmax : m≤129) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q=2*m := by
  interval_cases m
  · exact ⟨3, 193, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 193, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 197, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 199, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 199, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 199, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 197, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 199, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 199, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 211, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 211, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 211, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 197, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 211, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 211, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 223, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 223, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 227, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 229, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 229, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 233, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 233, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 233, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 239, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 241, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 241, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 241, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 239, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 241, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 251, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 251, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 251, by norm_num, by norm_num, by norm_num⟩

private theorem goldbach_block_4 (m : ℕ) (hmin : 130≤m) (hmax : m≤161) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q=2*m := by
  interval_cases m
  · exact ⟨3, 257, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 257, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 257, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 263, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 263, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 263, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 269, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 271, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 271, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 271, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 277, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 277, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 281, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 283, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 283, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 283, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 281, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 283, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 293, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 293, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 293, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 283, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 293, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 293, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 277, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 307, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 307, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 311, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 313, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 313, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 317, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 317, by norm_num, by norm_num, by norm_num⟩

private theorem goldbach_block_5 (m : ℕ) (hmin : 162≤m) (hmax : m≤193) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q=2*m := by
  interval_cases m
  · exact ⟨7, 317, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 313, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 317, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 317, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 313, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 331, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 331, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 331, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 337, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 337, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 337, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 317, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 337, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 347, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 349, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 349, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 353, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 353, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 353, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 359, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 359, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 359, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 349, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 367, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 367, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 367, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 373, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 373, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 373, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 379, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 379, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 383, by norm_num, by norm_num, by norm_num⟩

private theorem goldbach_block_6 (m : ℕ) (hmin : 194≤m) (hmax : m≤225) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q=2*m := by
  interval_cases m
  · exact ⟨5, 383, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 383, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 389, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 389, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 389, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 379, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 397, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 397, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 401, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 401, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 401, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 397, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 409, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 409, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 409, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 401, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 409, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 419, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 421, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 421, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 421, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 419, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 421, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 431, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 433, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 433, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 433, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 439, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 439, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 443, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 443, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 443, by norm_num, by norm_num, by norm_num⟩

private theorem goldbach_block_7 (m : ℕ) (hmin : 226≤m) (hmax : m≤257) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q=2*m := by
  interval_cases m
  · exact ⟨3, 449, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 449, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 449, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 439, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 457, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 457, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 461, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 463, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 463, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 467, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 467, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 467, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 463, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 467, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 467, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 479, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 479, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 479, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 457, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 487, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 487, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 491, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 491, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 491, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 487, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 499, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 499, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 503, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 503, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 503, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 509, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 509, by norm_num, by norm_num, by norm_num⟩

private theorem goldbach_block_8 (m : ℕ) (hmin : 258≤m) (hmax : m≤289) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q=2*m := by
  interval_cases m
  · exact ⟨7, 509, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 499, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 509, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 509, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 521, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 523, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 523, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 523, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 521, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 523, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 523, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 521, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 523, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 523, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 541, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 541, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 541, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 547, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 547, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 547, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨47, 509, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 547, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 557, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 557, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 557, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 563, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 563, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 563, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 569, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 571, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 571, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 571, by norm_num, by norm_num, by norm_num⟩

private theorem goldbach_block_9 (m : ℕ) (hmin : 290≤m) (hmax : m≤321) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q=2*m := by
  interval_cases m
  · exact ⟨3, 577, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 577, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 577, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 569, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 577, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 587, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 587, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 587, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 593, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 593, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 593, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 599, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 601, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 601, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 601, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 607, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 607, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 607, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 613, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 613, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 617, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 619, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 619, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 619, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 617, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 619, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 619, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 631, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 631, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 631, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 617, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 631, by norm_num, by norm_num, by norm_num⟩

private theorem goldbach_block_10 (m : ℕ) (hmin : 322≤m) (hmax : m≤353) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q=2*m := by
  interval_cases m
  · exact ⟨3, 641, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 643, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 643, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 647, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 647, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 647, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 653, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 653, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 653, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 659, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 661, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 661, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 661, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 659, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 661, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 661, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 673, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 673, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 677, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 677, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 677, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 683, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 683, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 683, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 673, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 691, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 691, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 691, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 683, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 691, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 701, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 701, by norm_num, by norm_num, by norm_num⟩

private theorem goldbach_block_11 (m : ℕ) (hmin : 354≤m) (hmax : m≤385) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q=2*m := by
  interval_cases m
  · exact ⟨7, 701, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 691, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 709, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 709, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 709, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 701, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 709, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 719, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 719, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 719, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 709, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 727, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 727, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 727, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 733, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 733, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 733, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 739, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 739, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 743, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 743, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 743, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 739, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 751, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 751, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 751, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 757, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 757, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 761, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 761, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 761, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 757, by norm_num, by norm_num, by norm_num⟩

private theorem goldbach_block_12 (m : ℕ) (hmin : 386≤m) (hmax : m≤417) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q=2*m := by
  interval_cases m
  · exact ⟨3, 769, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 769, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 773, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 773, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 773, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 769, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 773, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 773, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 769, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 787, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 787, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 787, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 773, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 787, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 797, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 797, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 797, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 787, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 797, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 797, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 809, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 811, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 811, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 811, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 809, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 811, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 821, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 823, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 823, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 827, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 829, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 829, by norm_num, by norm_num, by norm_num⟩

private theorem goldbach_block_13 (m : ℕ) (hmin : 418≤m) (hmax : m≤449) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q=2*m := by
  interval_cases m
  · exact ⟨7, 829, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 827, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 829, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 839, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 839, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 839, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 829, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 839, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 839, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 823, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 853, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 853, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 857, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 859, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 859, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 863, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 863, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 863, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 859, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 863, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 863, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 859, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 877, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 877, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 881, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 883, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 883, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 887, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 887, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 887, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 883, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 887, by norm_num, by norm_num, by norm_num⟩

private theorem goldbach_block_14 (m : ℕ) (hmin : 450≤m) (hmax : m≤481) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q=2*m := by
  interval_cases m
  · exact ⟨13, 887, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 883, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 887, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 887, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 877, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 907, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 907, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 911, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 911, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 911, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 907, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 919, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 919, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 919, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 911, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 919, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 929, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 929, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 929, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 919, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 937, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 937, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 941, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 941, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 941, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 947, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 947, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 947, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 953, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 953, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 953, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨43, 919, by norm_num, by norm_num, by norm_num⟩

private theorem goldbach_block_15 (m : ℕ) (hmin : 482≤m) (hmax : m≤513) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q=2*m := by
  interval_cases m
  · exact ⟨11, 953, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 953, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 937, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 967, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 967, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 971, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 971, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 971, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 977, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 977, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 977, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 983, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 983, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 983, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨73, 919, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 991, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 991, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 991, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 997, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 997, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 997, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 983, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 997, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 997, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1009, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1009, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1013, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1013, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1013, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1019, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1021, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1021, by norm_num, by norm_num, by norm_num⟩

private theorem goldbach_block_16 (m : ℕ) (hmin : 514≤m) (hmax : m≤545) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q=2*m := by
  interval_cases m
  · exact ⟨7, 1021, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1019, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1021, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1031, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1033, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1033, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1033, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1039, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1039, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1039, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 1031, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1039, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1049, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1051, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1051, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1051, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1049, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1051, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1061, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1063, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1063, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1063, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1069, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1069, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1069, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 1061, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1069, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1069, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 1061, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 1069, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 1069, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1087, by norm_num, by norm_num, by norm_num⟩

private theorem goldbach_block_17 (m : ℕ) (hmin : 546≤m) (hmax : m≤577) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q=2*m := by
  interval_cases m
  · exact ⟨5, 1087, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1091, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1093, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1093, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1097, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1097, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1097, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1103, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1103, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1103, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1109, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1109, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1109, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 1087, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1117, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1117, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1117, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1123, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1123, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1123, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1129, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1129, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1129, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 1109, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1129, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1129, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 1103, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 1129, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 1129, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 1109, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 1129, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1151, by norm_num, by norm_num, by norm_num⟩

private theorem goldbach_block_18 (m : ℕ) (hmin : 578≤m) (hmax : m≤609) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q=2*m := by
  interval_cases m
  · exact ⟨3, 1153, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1153, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1153, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1151, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1153, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1163, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1163, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1163, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 1153, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1171, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1171, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1171, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 1163, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1171, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1181, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1181, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1181, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1187, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1187, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1187, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1193, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1193, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1193, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 1171, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1201, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1201, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1201, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 1193, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1201, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1201, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1213, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1213, by norm_num, by norm_num, by norm_num⟩

private theorem goldbach_block_19 (m : ℕ) (hmin : 610≤m) (hmax : m≤641) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q=2*m := by
  interval_cases m
  · exact ⟨3, 1217, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1217, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1217, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1223, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1223, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1223, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1229, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1231, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1231, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1231, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1237, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1237, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1237, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 1229, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1237, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1237, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1249, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1249, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1249, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 1229, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1249, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1259, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1259, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1259, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 1249, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1259, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1259, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 1237, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 1259, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 1259, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1277, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1279, by norm_num, by norm_num, by norm_num⟩

private theorem goldbach_block_20 (m : ℕ) (hmin : 642≤m) (hmax : m≤673) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q=2*m := by
  interval_cases m
  · exact ⟨5, 1279, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1283, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1283, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1283, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1289, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1291, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1291, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1291, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1297, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1297, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1301, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1303, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1303, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1307, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1307, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1307, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1303, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1307, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1307, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1319, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1321, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1321, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1321, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1327, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1327, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1327, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 1319, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1327, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1327, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 1319, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 1327, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 1327, by norm_num, by norm_num, by norm_num⟩

private theorem goldbach_block_21 (m : ℕ) (hmin : 674≤m) (hmax : m≤705) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q=2*m := by
  interval_cases m
  · exact ⟨29, 1319, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 1327, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 1321, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨47, 1307, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 1327, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 1327, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 1319, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 1321, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1361, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1361, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1361, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1367, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1367, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1367, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1373, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1373, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1373, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨61, 1321, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1381, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1381, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1381, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 1373, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1381, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1381, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 1373, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 1381, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 1381, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1399, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1399, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1399, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 1367, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1399, by norm_num, by norm_num, by norm_num⟩

private theorem goldbach_block_22 (m : ℕ) (hmin : 706≤m) (hmax : m≤737) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q=2*m := by
  interval_cases m
  · exact ⟨3, 1409, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1409, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1409, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 1399, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1409, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1409, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨43, 1381, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1423, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1423, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1427, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1429, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1429, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1433, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1433, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1433, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1439, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1439, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1439, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 1429, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1447, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1447, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1451, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1453, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1453, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1453, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1459, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1459, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1459, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 1451, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1459, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1459, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1471, by norm_num, by norm_num, by norm_num⟩

private theorem goldbach_block_23 (m : ℕ) (hmin : 738≤m) (hmax : m≤769) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q=2*m := by
  interval_cases m
  · exact ⟨5, 1471, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1471, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 1451, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1471, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1481, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1483, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1483, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1487, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1489, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1489, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1493, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1493, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1493, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1499, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1499, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1499, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 1489, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1499, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1499, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1511, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1511, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1511, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 1489, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1511, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1511, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1523, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1523, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1523, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨43, 1489, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1531, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1531, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1531, by norm_num, by norm_num, by norm_num⟩

private theorem goldbach_block_24 (m : ℕ) (hmin : 770≤m) (hmax : m≤801) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q=2*m := by
  interval_cases m
  · exact ⟨17, 1523, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1531, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1531, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1543, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1543, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1543, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1549, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1549, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1553, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1553, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1553, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1559, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1559, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1559, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 1549, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1567, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1567, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1571, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1571, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1571, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1567, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1579, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1579, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1583, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1583, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1583, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1579, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1583, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1583, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 1579, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1597, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1597, by norm_num, by norm_num, by norm_num⟩

private theorem goldbach_block_25 (m : ℕ) (hmin : 802≤m) (hmax : m≤833) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q=2*m := by
  interval_cases m
  · exact ⟨3, 1601, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1601, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1601, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1607, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1609, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1609, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1613, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1613, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1613, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1619, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1621, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1621, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1621, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1627, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1627, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1627, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 1619, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1627, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1637, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1637, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1637, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 1627, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1637, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1637, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 1621, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 1637, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 1637, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 1627, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1657, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1657, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1657, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1663, by norm_num, by norm_num, by norm_num⟩

private theorem goldbach_block_26 (m : ℕ) (hmin : 834≤m) (hmax : m≤865) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q=2*m := by
  interval_cases m
  · exact ⟨5, 1663, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1667, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1669, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1669, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1669, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1667, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1669, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1669, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 1667, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 1669, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 1669, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 1667, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 1669, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 1663, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1693, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1693, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1697, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1699, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1699, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1699, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1697, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1699, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1709, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1709, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1709, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 1699, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1709, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1709, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1721, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1723, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1723, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1723, by norm_num, by norm_num, by norm_num⟩

private theorem goldbach_block_27 (m : ℕ) (hmin : 866≤m) (hmax : m≤897) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q=2*m := by
  interval_cases m
  · exact ⟨11, 1721, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1723, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1733, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1733, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1733, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 1723, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1741, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1741, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1741, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1747, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1747, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1747, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1753, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1753, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1753, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1759, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1759, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1759, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨47, 1721, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1759, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1759, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 1733, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 1759, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 1759, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1777, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1777, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1777, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1783, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1783, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1787, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1789, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1789, by norm_num, by norm_num, by norm_num⟩

private theorem goldbach_block_28 (m : ℕ) (hmin : 898≤m) (hmax : m≤929) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q=2*m := by
  interval_cases m
  · exact ⟨7, 1789, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1787, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1789, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1789, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1801, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1801, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1801, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 1787, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1801, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1811, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1811, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1811, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 1801, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1811, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1811, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1823, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1823, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1823, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 1801, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1831, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1831, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1831, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 1823, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1831, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1831, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 1823, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 1831, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1847, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1847, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1847, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨67, 1789, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1847, by norm_num, by norm_num, by norm_num⟩

private theorem goldbach_block_29 (m : ℕ) (hmin : 930≤m) (hmax : m≤961) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q=2*m := by
  interval_cases m
  · exact ⟨13, 1847, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 1831, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1861, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1861, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1861, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1867, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1867, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1871, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1873, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1873, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1877, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1879, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1879, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1879, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1877, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1879, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1889, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1889, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1889, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 1879, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1889, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1889, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1901, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1901, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1901, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1907, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1907, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1907, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1913, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1913, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1913, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨43, 1879, by norm_num, by norm_num, by norm_num⟩

private theorem goldbach_block_30 (m : ℕ) (hmin : 962≤m) (hmax : m≤993) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q=2*m := by
  interval_cases m
  · exact ⟨11, 1913, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1913, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨61, 1867, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 1913, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 1913, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1931, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1933, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1933, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1933, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1931, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1933, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1933, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 1931, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 1933, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1949, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1951, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1951, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1951, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1949, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1951, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1951, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 1949, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 1951, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 1951, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 1949, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 1951, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1973, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1973, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1973, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1979, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1979, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1979, by norm_num, by norm_num, by norm_num⟩

private theorem goldbach_block_31 (m : ℕ) (hmin : 994≤m) (hmax : m≤1024) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q=2*m := by
  interval_cases m
  · exact ⟨37, 1951, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1987, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1987, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1987, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1993, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1993, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1997, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1999, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1999, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2003, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2003, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2003, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1999, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2011, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2011, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2011, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2017, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2017, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2017, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 2003, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 2017, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2027, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2029, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2029, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2029, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 2027, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 2029, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2039, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2039, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2039, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 2029, by norm_num, by norm_num, by norm_num⟩

private theorem goldbach_finite (m : ℕ) (hmin : 2≤m) (hmax : m≤1024) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q=2*m := by
  by_cases h0 : m ≤ 33
  · exact goldbach_block_0 m (by omega) h0
  by_cases h1 : m ≤ 65
  · exact goldbach_block_1 m (by omega) h1
  by_cases h2 : m ≤ 97
  · exact goldbach_block_2 m (by omega) h2
  by_cases h3 : m ≤ 129
  · exact goldbach_block_3 m (by omega) h3
  by_cases h4 : m ≤ 161
  · exact goldbach_block_4 m (by omega) h4
  by_cases h5 : m ≤ 193
  · exact goldbach_block_5 m (by omega) h5
  by_cases h6 : m ≤ 225
  · exact goldbach_block_6 m (by omega) h6
  by_cases h7 : m ≤ 257
  · exact goldbach_block_7 m (by omega) h7
  by_cases h8 : m ≤ 289
  · exact goldbach_block_8 m (by omega) h8
  by_cases h9 : m ≤ 321
  · exact goldbach_block_9 m (by omega) h9
  by_cases h10 : m ≤ 353
  · exact goldbach_block_10 m (by omega) h10
  by_cases h11 : m ≤ 385
  · exact goldbach_block_11 m (by omega) h11
  by_cases h12 : m ≤ 417
  · exact goldbach_block_12 m (by omega) h12
  by_cases h13 : m ≤ 449
  · exact goldbach_block_13 m (by omega) h13
  by_cases h14 : m ≤ 481
  · exact goldbach_block_14 m (by omega) h14
  by_cases h15 : m ≤ 513
  · exact goldbach_block_15 m (by omega) h15
  by_cases h16 : m ≤ 545
  · exact goldbach_block_16 m (by omega) h16
  by_cases h17 : m ≤ 577
  · exact goldbach_block_17 m (by omega) h17
  by_cases h18 : m ≤ 609
  · exact goldbach_block_18 m (by omega) h18
  by_cases h19 : m ≤ 641
  · exact goldbach_block_19 m (by omega) h19
  by_cases h20 : m ≤ 673
  · exact goldbach_block_20 m (by omega) h20
  by_cases h21 : m ≤ 705
  · exact goldbach_block_21 m (by omega) h21
  by_cases h22 : m ≤ 737
  · exact goldbach_block_22 m (by omega) h22
  by_cases h23 : m ≤ 769
  · exact goldbach_block_23 m (by omega) h23
  by_cases h24 : m ≤ 801
  · exact goldbach_block_24 m (by omega) h24
  by_cases h25 : m ≤ 833
  · exact goldbach_block_25 m (by omega) h25
  by_cases h26 : m ≤ 865
  · exact goldbach_block_26 m (by omega) h26
  by_cases h27 : m ≤ 897
  · exact goldbach_block_27 m (by omega) h27
  by_cases h28 : m ≤ 929
  · exact goldbach_block_28 m (by omega) h28
  by_cases h29 : m ≤ 961
  · exact goldbach_block_29 m (by omega) h29
  by_cases h30 : m ≤ 993
  · exact goldbach_block_30 m (by omega) h30
  exact goldbach_block_31 m (by omega) hmax

private theorem legendre_block_0 (m : ℕ) (hmin : 1≤m) (hmax : m≤32) : ∃ p : ℕ, Nat.Prime p ∧ m^2<p ∧ p<(m+1)^2 := by
  interval_cases m
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨53, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨67, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨83, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨101, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨127, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨149, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨173, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨197, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨227, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨257, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨293, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨331, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨367, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨401, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨443, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨487, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨541, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨577, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨631, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨677, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨733, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨787, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨853, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨907, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨967, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1031, by norm_num, by norm_num, by norm_num⟩

private theorem legendre_block_1 (m : ℕ) (hmin : 33≤m) (hmax : m≤64) : ∃ p : ℕ, Nat.Prime p ∧ m^2<p ∧ p<(m+1)^2 := by
  interval_cases m
  · exact ⟨1091, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1163, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1229, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1297, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1373, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1447, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1523, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1601, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1693, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1777, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1861, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1949, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2027, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2129, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2213, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2309, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2411, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2503, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2609, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2707, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2819, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2917, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3037, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3137, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3251, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3371, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3491, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3607, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3727, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3847, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3989, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4099, by norm_num, by norm_num, by norm_num⟩

private theorem legendre_block_2 (m : ℕ) (hmin : 65≤m) (hmax : m≤96) : ∃ p : ℕ, Nat.Prime p ∧ m^2<p ∧ p<(m+1)^2 := by
  interval_cases m
  · exact ⟨4229, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4357, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4493, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4637, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4783, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4903, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5051, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5189, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5333, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5477, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5639, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5779, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5939, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6089, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6247, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6421, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6563, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6733, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6899, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7057, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7229, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7411, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7573, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7753, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7927, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8101, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8287, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8467, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8663, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8837, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9029, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9221, by norm_num, by norm_num, by norm_num⟩

private theorem legendre_block_3 (m : ℕ) (hmin : 97≤m) (hmax : m≤128) : ∃ p : ℕ, Nat.Prime p ∧ m^2<p ∧ p<(m+1)^2 := by
  interval_cases m
  · exact ⟨9413, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9613, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9803, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10007, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10211, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10427, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10613, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10831, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11027, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11239, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11467, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11677, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11887, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨12101, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨12323, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨12547, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨12781, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13001, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13229, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13457, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13691, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13931, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14173, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14401, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14653, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14887, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15131, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15377, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15629, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15877, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨16139, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨16411, by norm_num, by norm_num, by norm_num⟩

private theorem legendre_block_4 (m : ℕ) (hmin : 129≤m) (hmax : m≤160) : ∃ p : ℕ, Nat.Prime p ∧ m^2<p ∧ p<(m+1)^2 := by
  interval_cases m
  · exact ⟨16649, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨16901, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17167, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17431, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17707, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17957, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨18229, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨18503, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨18773, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19051, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19333, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19603, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19889, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨20173, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨20477, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨20743, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨21031, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨21317, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨21611, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨21911, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨22229, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨22501, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨22807, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23117, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23417, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23719, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨24029, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨24337, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨24659, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨24967, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨25301, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨25601, by norm_num, by norm_num, by norm_num⟩

private theorem legendre_block_5 (m : ℕ) (hmin : 161≤m) (hmax : m≤192) : ∃ p : ℕ, Nat.Prime p ∧ m^2<p ∧ p<(m+1)^2 := by
  interval_cases m
  · exact ⟨25931, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨26249, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨26573, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨26903, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨27239, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨27581, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨27893, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨28229, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨28571, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨28901, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29243, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29587, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29947, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨30293, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨30631, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨30977, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31333, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31687, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨32051, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨32401, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨32771, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨33149, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨33493, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨33857, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨34231, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨34603, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨34981, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨35353, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨35729, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨36107, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨36493, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨36871, by norm_num, by norm_num, by norm_num⟩

private theorem legendre_block_6 (m : ℕ) (hmin : 193≤m) (hmax : m≤224) : ∃ p : ℕ, Nat.Prime p ∧ m^2<p ∧ p<(m+1)^2 := by
  interval_cases m
  · exact ⟨37253, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37643, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨38039, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨38431, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨38821, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨39209, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨39607, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨40009, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨40423, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨40813, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41213, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41617, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨42043, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨42437, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨42853, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨43271, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨43691, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨44101, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨44531, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨44953, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨45377, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨45817, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨46229, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨46663, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨47093, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨47527, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨47963, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨48407, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨48847, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨49297, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨49739, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨50177, by norm_num, by norm_num, by norm_num⟩

private theorem legendre_block_7 (m : ℕ) (hmin : 225≤m) (hmax : m≤256) : ∃ p : ℕ, Nat.Prime p ∧ m^2<p ∧ p<(m+1)^2 := by
  interval_cases m
  · exact ⟨50627, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨51109, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨51539, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨51991, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨52453, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨52901, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨53377, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨53831, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨54293, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨54767, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨55229, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨55697, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨56171, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨56659, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨57131, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨57601, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨58099, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨58567, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨59051, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨59539, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨60029, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨60521, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨61027, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨61507, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨62003, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨62501, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨63029, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨63521, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨64013, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨64553, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨65027, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨65537, by norm_num, by norm_num, by norm_num⟩

private theorem legendre_finite (m : ℕ) (hmin : 1≤m) (hmax : m≤256) : ∃ p : ℕ, Nat.Prime p ∧ m^2<p ∧ p<(m+1)^2 := by
  by_cases h0 : m ≤ 32
  · exact legendre_block_0 m (by omega) h0
  by_cases h1 : m ≤ 64
  · exact legendre_block_1 m (by omega) h1
  by_cases h2 : m ≤ 96
  · exact legendre_block_2 m (by omega) h2
  by_cases h3 : m ≤ 128
  · exact legendre_block_3 m (by omega) h3
  by_cases h4 : m ≤ 160
  · exact legendre_block_4 m (by omega) h4
  by_cases h5 : m ≤ 192
  · exact legendre_block_5 m (by omega) h5
  by_cases h6 : m ≤ 224
  · exact legendre_block_6 m (by omega) h6
  exact legendre_block_7 m (by omega) hmax

/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: CrowdSharp.Pareto.pareto_pred (c1 c2 : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ... inside `namespace CrowdSharp.Pareto` (standard axioms only)
   Submit Proof:     POST /api/pareto/submit (JSON `slug`: `par-b61-goldbach-legendre-explicit`) -/



namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Explicit Goldbach Even Bound vs. Legendre Square Bound Frontier (c₁, c₂) -/
noncomputable def pareto_pred (c1 c2 : ℝ) : Prop :=
  (∀ n : ℕ, 4 ≤ n → (n : ℝ) ≤ c1 → Even n → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n) ∧
  (∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ c2 → ∃ p : ℕ, Nat.Prime p ∧ n ^ 2 < p ∧ p < (n + 1) ^ 2)

theorem target_point : pareto_pred (2048) (256) := by
  constructor
  · intro n hn hb he
    have hn' : n ≤ 2048 := by exact_mod_cast hb
    rcases he with ⟨m, hm⟩
    have heq : n = 2*m := by omega
    rw [heq]
    exact goldbach_finite m (by omega) (by omega)
  · intro n hn hb
    exact legendre_finite n hn (by exact_mod_cast hb)

end CrowdSharp.Pareto

set_option pp.fullNames true in
#print axioms CrowdSharp.Pareto.target_point
