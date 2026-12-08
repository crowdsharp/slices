import Mathlib.Data.Nat.Totient
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic
namespace SharpBounds

/-- Maximum 5-Odd-Prime Totient Index max_{3≤p₁<⋯<p₅} ∏_{i=1}^5 p_i / (p_i − 1) ≤ C (`max_{3 <= p_1 < p_2 < p_3 < p_4 < p_5 odd primes} prod_{i=1}^5 (p_i / (p_i - 1)) <= C  (1001 / 384 = 2.606771...)`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ S : Finset ℕ, S.card = 5 ∧ (∀ p ∈ S, 3 ≤ p ∧ Nat.Prime p) → (S.prod (fun p => (p : ℝ) / ((p : ℝ) - 1))) ≤ C

end SharpBounds

namespace SharpBounds
private noncomputable def ratio (p : ℕ) : ℝ := (p:ℝ)/((p:ℝ)-1)
private theorem ratio_nonneg (p:ℕ) : 0 ≤ ratio p := by
  cases p with
  | zero => simp [ratio]
  | succ p => simp [ratio]; positivity
private theorem ratio_anti {p q:ℕ} (hp : 2≤p) (hpq : p≤q) : ratio q ≤ ratio p := by
  have h : (2:ℝ)≤p := by exact_mod_cast hp
  have g : (p:ℝ)≤q := by exact_mod_cast hpq
  apply (div_le_div_iff₀ (by linarith : (0:ℝ)<q-1) (by linarith : (0:ℝ)<p-1)).mpr
  linarith
private theorem ratio_compare (S B : Finset ℕ) (m:ℕ) (hm:2≤m) (hc:S.card≤B.card)
    (hS:∀ p ∈ S, p ∉ B → m≤p) (hB:∀ p ∈ B, 2≤p ∧ p≤m) :
    S.prod ratio ≤ B.prod ratio := by
  have hm' : (2:ℝ)≤m := by exact_mod_cast hm
  have h1 : 1≤ratio m := (le_div_iff₀ (by linarith : 0<(m:ℝ)-1)).mpr (by linarith)
  have hd : (S \ B).prod ratio ≤ (B \ S).prod ratio := calc
    _ ≤ ∏ _p ∈ S \ B, ratio m := Finset.prod_le_prod₀ (fun p _ => ratio_nonneg p) (fun p h => ratio_anti hm (hS p (Finset.mem_sdiff.mp h).1 (Finset.mem_sdiff.mp h).2))
    _ ≤ ∏ _p ∈ B \ S, ratio m := by simp only [Finset.prod_const];exact pow_le_pow_right₀ h1 (Finset.card_sdiff_le_card_sdiff_iff.mpr hc)
    _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => ratio_nonneg m) (fun p h => ratio_anti (hB p (Finset.mem_sdiff.mp h).1).1 (hB p (Finset.mem_sdiff.mp h).1).2)
  calc
    _ = (S ∩ B).prod ratio * (S \ B).prod ratio := (S.prod_inter_mul_prod_sdiff B ratio).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hd (Finset.prod_nonneg fun p _ => ratio_nonneg p)
    _ = _ := by rw [Finset.inter_comm];exact B.prod_inter_mul_prod_sdiff S ratio
theorem target_bound : target_pred (1001/384) := by
  intro S h
  let B : Finset ℕ := {3,5,7,11,13}
  have c := ratio_compare S B 13 (by decide) (by rw [h.1];decide) (by
    intro p hp hb
    obtain ⟨hl,hp'⟩ := h.2 p hp
    by_contra! hu
    interval_cases p <;> norm_num [B,Nat.Prime] at *) (by decide)
  exact c.trans (by norm_num [B,ratio,Finset.prod_insert])
end SharpBounds
#print axioms SharpBounds.target_bound
