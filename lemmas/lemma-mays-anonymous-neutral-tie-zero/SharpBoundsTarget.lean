import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Card
import Mathlib.Logic.Equiv.Basic
import Mathlib.Data.Int.Basic

open scoped Classical

namespace CrowdSharp.Lemmas

/-- May's Anonymity + Neutrality Tie Lemma (#{i : v_i = 1} = #{i : v_i = −1} ⟹ f(v) = 0) (`lemma-mays-anonymous-neutral-tie-zero`): Proves that whenever equal numbers of voters choose +1 and −1, there is a bijection σ ∈ Perm(Fin n) satisfying v(σ(i)) = −v(i) for all i, so Neutrality and Anonymity combine to give −f(v) = f(−v) = f(v ∘ σ) = f(v), hence f(v) = 0. -/
def lemma_mays_anonymous_neutral_tie_zero_spec : Prop :=
  ∀ (n : ℕ) (f : (Fin n → ℤ) → ℤ),
    (∀ (v : Fin n → ℤ) (σ : Equiv.Perm (Fin n)),
      (∀ i, v i ∈ ({-1, 0, 1} : Finset ℤ)) → f (v ∘ σ) = f v) →
    (∀ v : Fin n → ℤ, (∀ i, v i ∈ ({-1, 0, 1} : Finset ℤ)) → f (fun i => -(v i)) = -(f v)) →
    ∀ v : Fin n → ℤ, (∀ i, v i ∈ ({-1, 0, 1} : Finset ℤ)) →
      (Finset.univ.filter (fun i : Fin n => v i = 1)).card =
      (Finset.univ.filter (fun i : Fin n => v i = -1)).card →
      f v = 0

theorem target_lemma : lemma_mays_anonymous_neutral_tie_zero_spec := by
  classical
  intro n f anon neutral v valid tie
  have cards (c : ℤ) : (Finset.univ.filter (fun i => -(v i)=c)).card =
      (Finset.univ.filter (fun i => v i=c)).card := by
    by_cases h1 : c=1
    · subst c
      simpa only [show ∀ i,-v i=1 ↔ v i= -1 from fun i => by omega] using tie.symm
    by_cases hm : c = -1
    · subst c
      simpa only [show ∀ i,-v i= -1 ↔ v i=1 from fun i => by omega] using tie
    by_cases hz : c=0
    · subst c; simp
    have left : (Finset.univ.filter (fun i => -(v i)=c))=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      have hv := valid i
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      have := (Finset.mem_filter.mp hi).2
      omega
    have right : (Finset.univ.filter (fun i => v i=c))=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      have hv := valid i
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      have := (Finset.mem_filter.mp hi).2
      omega
    rw [left,right]
  let e (c : ℤ) : {i // -(v i)=c} ≃ {i // v i=c} := Fintype.equivOfCardEq (by simpa only [Fintype.card_subtype] using cards c)
  let σ : Equiv.Perm (Fin n) := Equiv.ofFiberEquiv (f:=fun i => -(v i)) (g:=v) e
  have he : v ∘ σ = fun i => -(v i) := funext (Equiv.ofFiberEquiv_map e)
  have ha := anon v σ valid
  rw [he,neutral v valid] at ha
  omega

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
