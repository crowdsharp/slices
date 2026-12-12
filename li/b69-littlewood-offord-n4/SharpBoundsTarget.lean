import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.NormNum
import Mathlib.Combinatorics.SetFamily.LYM
import Mathlib.Tactic.Linarith

open Classical

namespace SharpBounds

/-- Erdős–Littlewood–Offord bound at `n = 4`: for nonzero `a_i`, at most `C` sign vectors hit any `t` (`C = 6`). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ (a : Fin 4 → ℝ) (t : ℝ), (∀ i, a i ≠ 0) →
    (((Finset.univ : Finset (Fin 4 → Bool)).filter
      (fun e => (∑ i : Fin 4, (if e i then a i else -a i)) = t)).card : ℝ) ≤ C

end SharpBounds

namespace SharpBounds

theorem target_bound : target_pred (6) := by
  refine ⟨by norm_num,?_⟩
  intro a t ha
  classical
  let signed (v : Fin 4 → Bool) (i : Fin 4) := if v i then a i else -a i
  let enc (v : Fin 4 → Bool) : Finset (Fin 4) :=
    Finset.univ.filter (fun i => 0 < signed v i)
  let H := (Finset.univ : Finset (Fin 4 → Bool)).filter (fun v => (∑ i, signed v i) = t)
  have hvalue (v : Fin 4 → Bool) (i : Fin 4) :
      signed v i = if i∈enc v then |a i| else -|a i| := by
    have hz : signed v i ≠ 0 := by unfold signed; split <;> simp [ha i]
    have habs : |signed v i| = |a i| := by unfold signed; split <;> simp
    by_cases hp : 0 < signed v i
    · rw [if_pos (by simp [enc,hp]),← habs,abs_of_pos hp]
    · have hn : signed v i < 0 := lt_of_le_of_ne (le_of_not_gt hp) hz
      rw [if_neg (by simp [enc,hp]),← habs,abs_of_neg hn,neg_neg]
  have hinj : Function.Injective enc := by
    intro v w h
    funext i
    have he : signed v i = signed w i := by rw [hvalue v i,hvalue w i,h]
    cases hv : v i <;> cases hw : w i <;> simp [signed,hv,hw] at he ⊢ <;>
      exact (ha i) (by linarith only [he])
  let F := H.image enc
  have hanti : IsAntichain (· ⊆ ·) (F : Set (Finset (Fin 4))) := by
    intro S hS T hT hne hsub
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hS
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hT
    have hj : ∃ i, i∈enc w ∧ i∉enc v := by
      by_contra! h
      exact hne (le_antisymm hsub (fun i hi => h i hi))
    obtain ⟨j,hjT,hjS⟩ := hj
    have hp (i) : signed v i ≤ signed w i := by
      rw [hvalue v i,hvalue w i]
      by_cases hi : i∈enc v
      · simp [hi,hsub hi]
      · by_cases hi' : i ∈ enc w
        · simp only [if_neg hi,if_pos hi']
          have h := abs_nonneg (a i)
          linarith
        · simp [hi,hi']
    have hstrict : signed v j < signed w j := by
      rw [hvalue v j,hvalue w j,if_neg hjS,if_pos hjT]
      have h := abs_pos.mpr (ha j)
      linarith
    have hsum := Finset.sum_lt_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin 4))) => hp i)
      ⟨j,Finset.mem_univ j,hstrict⟩
    have h₁ : (∑ i, signed v i) = t := (Finset.mem_filter.mp hv).2
    have h₂ : (∑ i, signed w i) = t := (Finset.mem_filter.mp hw).2
    rw [h₁,h₂] at hsum
    exact lt_irrefl _ hsum
  have he : F.card = H.card := Finset.card_image_of_injective _ hinj
  have hc := hanti.sperner
  rw [he] at hc
  norm_num [Nat.choose] at hc
  exact_mod_cast hc

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
