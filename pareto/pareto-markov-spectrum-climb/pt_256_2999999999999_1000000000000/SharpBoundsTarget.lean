import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Markov Spectrum Discrete Climb: Index k vs. Lagrange Constant L_k -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  1 ≤ x ∧ 2 < y ∧ ∃ (S : Finset (ℕ × ℕ × ℕ)), x ≤ (S.card : ℝ) ∧ ∀ t ∈ S, 1 ≤ t.1 ∧ t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 ∧ t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 = 3 * t.1 * t.2.1 * t.2.2 ∧ y ≤ Real.sqrt (9 - (4 : ℝ) / ((t.2.2 : ℝ) ^ 2))

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto

private def pair : ℕ → ℕ × ℕ
  | 0 => (1,1)
  | n+1 => ((pair n).2, 3*(pair n).2-(pair n).1)

private theorem invariant (n : ℕ) :
    1 ≤ (pair n).1 ∧ (pair n).1 ≤ (pair n).2 ∧
    1+(pair n).1^2+(pair n).2^2 = 3*(pair n).1*(pair n).2 := by
  induction n with
  | zero => norm_num [pair]
  | succ n ih =>
    obtain ⟨a,b,hpair⟩ : ∃ a b, pair n = (a,b) :=
      ⟨(pair n).1,(pair n).2,rfl⟩
    obtain ⟨ha,hab,he⟩ : 1 ≤ a ∧ a ≤ b ∧ 1+a^2+b^2 = 3*a*b := by
      simpa only [hpair] using ih
    simp only [pair,hpair]
    have h₀ : a ≤ 3*b := by omega
    have he' : (1:ℤ)+(a:ℤ)^2+(b:ℤ)^2 = 3*(a:ℤ)*(b:ℤ) := by
      exact_mod_cast he
    have hn : ((3*b-a:ℕ):ℤ) = 3*(b:ℤ)-(a:ℤ) := by
      rw [Int.ofNat_sub h₀]
      push_cast
      ring
    have hz : (1:ℤ)+(b:ℤ)^2+((3*b-a:ℕ):ℤ)^2 = 3*(b:ℤ)*((3*b-a:ℕ):ℤ) := by
      rw [hn]
      linear_combination he'
    exact ⟨by omega, by omega, by exact_mod_cast hz⟩

private theorem secondIncreasing : StrictMono (fun n => (pair n).2) := by
  apply strictMono_nat_of_lt_succ
  intro n
  have ha := (invariant n).1
  have hb := (invariant n).2.1
  change (pair n).2 < 3*(pair n).2-(pair n).1
  omega

private theorem secondLower (n : ℕ) : n+1 ≤ (pair n).2 := by
  induction n with
  | zero => norm_num [pair]
  | succ n ih => exact Nat.succ_le_of_lt (ih.trans_lt (secondIncreasing (Nat.lt_succ_self n)))

private def triple (n : ℕ) : ℕ × ℕ × ℕ := (1,(pair n).1,(pair n).2)

private theorem tripleInjective : Function.Injective triple := by
  intro i j h
  exact secondIncreasing.injective (congrArg (fun t : ℕ × ℕ × ℕ => t.2.2) h)

theorem target_point : pareto_pred (256) (2999999999999/1000000000000) := by
  let S := (Finset.Icc 10000000 10000255).image triple
  refine ⟨by norm_num, by norm_num, S, ?_, ?_⟩
  · dsimp [S]
    rw [Finset.card_image_of_injective _ tripleInjective, Nat.card_Icc]
    norm_num
  · intro t ht
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨ha,hab,he⟩ := invariant i
    refine ⟨le_rfl,ha,hab,by simpa [triple] using he, ?_⟩
    have hi' := (Finset.mem_Icc.mp hi).1
    have hib : 10000000 ≤ (pair i).2 := hi'.trans ((Nat.le_succ i).trans (secondLower i))
    have hcast : (10000000:ℝ) ≤ ((pair i).2:ℝ) := by exact_mod_cast hib
    have hden := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 10000000) hcast 2
    have hδ : (4:ℝ)/((pair i).2:ℝ)^2 ≤ 4/(10000000:ℝ)^2 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hden
    change _ ≤ Real.sqrt (9-(4:ℝ)/((pair i).2:ℝ)^2)
    apply (Real.le_sqrt (by norm_num) (by
      have : (4:ℝ)/10000000^2 ≤ 9 := by norm_num
      linarith only [hδ,this])).2
    have h : (2999999999999/1000000000000:ℝ)^2 + 4/10000000^2 ≤ 9 := by norm_num
    linarith only [hδ,h]

end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point
