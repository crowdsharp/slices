import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.NumberTheory.ArithmeticFunction

open scoped BigOperators
open ArithmeticFunction

namespace TwinJacobsthal
noncomputable section

/-- Pointwise multiplication by a completely multiplicative scalar weight.
The zero value is supplied by the arithmetic function, not by the weight. -/
def arithmeticTwist (w : ℕ → ℝ) (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => w n * f n, by simp⟩

theorem arithmeticTwist_apply (w : ℕ → ℝ) (f : ArithmeticFunction ℝ) (n : ℕ) :
    arithmeticTwist w f n = w n * f n := rfl

theorem arithmeticTwist_const_one (f : ArithmeticFunction ℝ) :
    arithmeticTwist (fun _ => 1) f=f := by
  ext n; simp [arithmeticTwist_apply]

theorem arithmeticTwist_one (w : ℕ → ℝ) (h1 : w 1=1) :
    arithmeticTwist w 1=1 := by
  ext n
  by_cases hn : n=1
  · subst n; simp [arithmeticTwist_apply,h1]
  · simp [arithmeticTwist_apply,ArithmeticFunction.one_apply_ne hn]

theorem arithmeticTwist_mul (w : ℕ → ℝ)
    (hw : ∀ m n,w (m*n)=w m*w n) (f g : ArithmeticFunction ℝ) :
    arithmeticTwist w (f*g)=arithmeticTwist w f*arithmeticTwist w g := by
  ext n
  simp only [arithmeticTwist_apply,ArithmeticFunction.mul_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x hx
  have he := (Nat.mem_divisorsAntidiagonal.mp hx).1
  rw [← he,hw]
  ring

theorem arithmeticTwist_multiplicative (w : ℕ → ℝ) (h1 : w 1=1)
    (hw : ∀ m n,w (m*n)=w m*w n) {f : ArithmeticFunction ℝ}
    (hf : f.IsMultiplicative) : (arithmeticTwist w f).IsMultiplicative := by
  constructor
  · simp [arithmeticTwist_apply,h1,hf.map_one]
  · intro m n hmn
    simp only [arithmeticTwist_apply,hw,hf.map_mul_of_coprime hmn]
    ring

def sixCoprimeWeight (n : ℕ) : ℝ := if n.Coprime 6 then 1 else 0

theorem sixCoprimeWeight_one : sixCoprimeWeight 1=1 := by
  norm_num [sixCoprimeWeight]

theorem sixCoprimeWeight_mul (m n : ℕ) :
    sixCoprimeWeight (m*n)=sixCoprimeWeight m*sixCoprimeWeight n := by
  unfold sixCoprimeWeight
  by_cases hm : m.Coprime 6
  · by_cases hn : n.Coprime 6
    · rw [if_pos hm,if_pos hn,if_pos (Nat.coprime_mul_iff_left.mpr ⟨hm,hn⟩)]
      norm_num
    · rw [if_pos hm,if_neg hn,if_neg (fun h => hn (Nat.coprime_mul_iff_left.mp h).2)]
      norm_num
  · by_cases hn : n.Coprime 6
    · rw [if_neg hm,if_pos hn,if_neg (fun h => hm (Nat.coprime_mul_iff_left.mp h).1)]
      norm_num
    · rw [if_neg hm,if_neg hn,if_neg (fun h => hm (Nat.coprime_mul_iff_left.mp h).1)]
      norm_num

def restrictSix (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  arithmeticTwist sixCoprimeWeight f

theorem restrictSix_apply (f : ArithmeticFunction ℝ) (n : ℕ) :
    restrictSix f n = if n.Coprime 6 then f n else 0 := by
  simp [restrictSix,arithmeticTwist_apply,sixCoprimeWeight]

theorem restrictSix_mul (f g : ArithmeticFunction ℝ) :
    restrictSix (f*g)=restrictSix f*restrictSix g :=
  arithmeticTwist_mul _ sixCoprimeWeight_mul f g

theorem restrictSix_multiplicative {f : ArithmeticFunction ℝ} (hf : f.IsMultiplicative) :
    (restrictSix f).IsMultiplicative :=
  arithmeticTwist_multiplicative _ sixCoprimeWeight_one sixCoprimeWeight_mul hf

def reciprocalWeight (n : ℕ) : ℝ := (n : ℝ)⁻¹

theorem reciprocalWeight_one : reciprocalWeight 1=1 := by simp [reciprocalWeight]

theorem reciprocalWeight_mul (m n : ℕ) :
    reciprocalWeight (m*n)=reciprocalWeight m*reciprocalWeight n := by
  simp [reciprocalWeight,Nat.cast_mul,mul_inv_rev,mul_comm]

end
end TwinJacobsthal
