import LovaszVtHamiltonianDag.Specs
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.GroupAction.Quotient

namespace LovaszVtHamiltonianDag.PrimeOrderCirculantLovaszVtEliminator

open Specs

private def automorphisms {n : ℕ} (adj : Fin n → Fin n → Bool) : Subgroup (Equiv.Perm (Fin n)) where
  carrier := { e | ∀ u v, adj u v = adj (e u) (e v) }
  one_mem' := fun _ _ => rfl
  mul_mem' := by
    intro a b ha hb u v
    exact (hb u v).trans (ha (b u) (b v))
  inv_mem' := by
    intro e he u v
    simpa only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] using
      (he (e.symm u) (e.symm v)).symm

private theorem cycles_everywhere {n : ℕ} (e : Equiv.Perm (Fin n)) (hc : e.IsCycle)
    (ho : orderOf e = n) : e.IsCycleOn (↑(Finset.univ : Finset (Fin n))) := by
  have hs : e.support = Finset.univ := Finset.eq_univ_of_card e.support (by
    rw [← hc.orderOf, ho, Fintype.card_fin])
  have he : {x | e x ≠ x} = ↑(Finset.univ : Finset (Fin n)) := by
    rw [← hs]
    ext x
    exact Equiv.Perm.mem_support.symm
  exact he ▸ hc.isCycleOn

theorem prime_order_turner_vt_ok : PrimeOrderCirculantLovaszVtEliminatorSpec := by
  classical
  intro n adj hn hloop _ hreach htrans
  let A := automorphisms adj
  letI : Fact n.Prime := ⟨hn⟩
  let a₀ : Fin n := ⟨0, by have := hn.two_le; omega⟩
  let a₁ : Fin n := ⟨1, by have := hn.two_le; omega⟩
  obtain ⟨u, v, huv⟩ : ∃ u v, adj u v = true := by
    by_contra! h
    have ha : ∀ b : Fin n, Relation.ReflTransGen (fun a b => adj a b = true) a₀ b → a₀ = b := by
      intro b hb
      induction hb with
      | refl => rfl
      | tail _ hstep ih => exact (h _ _ hstep).elim
    have h01 := congrArg Fin.val (ha a₁ (hreach a₀ a₁))
    contradiction
  have hneq : u ≠ v := by rintro rfl; simp [hloop u] at huv
  have horbit : MulAction.orbit A u = Set.univ := by
    apply Set.eq_univ_of_forall
    intro v
    obtain ⟨p, hp, hp'⟩ := htrans u v
    exact ⟨⟨p, hp'⟩, hp⟩
  have hO : Fintype.card (MulAction.orbit A u) = n := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, horbit, Set.ncard_univ]
    exact Nat.card_fin n
  have hprod := MulAction.card_orbit_mul_card_stabilizer_eq_card_group A u
  have hdvd : n ∣ Fintype.card A := ⟨_, by simpa only [hO] using hprod.symm⟩
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card (G := A) n hdvd
  let e : Equiv.Perm (Fin n) := x.val
  have ho : orderOf e = n := (Subgroup.orderOf_coe x).trans hx
  have hc : e.IsCycle := Equiv.Perm.isCycle_of_prime_order' (by simpa only [ho] using hn) (by
    rw [Fintype.card_fin, ho]
    have := hn.two_le
    omega)
  obtain ⟨r, hr, hruv⟩ := (cycles_everywhere e hc ho).exists_pow_eq
    (Finset.mem_univ u) (Finset.mem_univ v)
  rw [Finset.card_univ, Fintype.card_fin] at hr
  have hr0 : 0 < r := by
    by_contra! h
    have hrz : r = 0 := by omega
    subst r
    exact hneq (by simpa using hruv)
  let y : A := x ^ r
  let f : Equiv.Perm (Fin n) := y.val
  have hef : f = e ^ r := rfl
  have hf : f.IsCycle := hef ▸ hc.isCycle_pow_pos_of_lt_prime_order (by simpa only [ho] using hn) r hr0 (by simpa only [ho] using hr)
  have hfo : orderOf f = n := by
    rw [hf.orderOf, hef, hc.support_pow_of_pos_of_lt_orderOf hr0 (by simpa only [ho] using hr), ← hc.orderOf]
    exact ho
  have hcyc := cycles_everywhere f hf hfo
  let p (i : Fin n) : Fin n := (f ^ i.val) u
  have hpi : Function.Injective p := by
    intro i j he
    apply Fin.ext
    have hi : i.val < (Finset.univ : Finset (Fin n)).card := by simp
    have hj : j.val < (Finset.univ : Finset (Fin n)).card := by simp
    exact hcyc.injOn_pow_apply (Finset.mem_univ u) hi hj he
  refine ⟨Equiv.ofBijective p ⟨hpi, Finite.surjective_of_injective hpi⟩, ?_⟩
  intro i j hij
  change adj ((f ^ i.val) u) ((f ^ j.val) u) = true
  have hfu : f u = v := by rwa [hef]
  rw [← hij, pow_succ, Equiv.Perm.mul_apply, hfu]
  exact ((y ^ i.val).property u v).symm.trans huv

#print axioms prime_order_turner_vt_ok

end LovaszVtHamiltonianDag.PrimeOrderCirculantLovaszVtEliminator
