import ChvatalToughnessDag.Specs
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Equiv.Fin.Rotate

namespace ChvatalToughnessDag.HamiltonianImpliesOneToughWitness

open Specs

theorem ham_implies_1tough_ok : HamiltonianImpliesOneToughWitnessSpec := by
  classical
  intro n adj hn _ _ hham k S comp hk hcover hcomp
  obtain ⟨cyc, hbij, hadj⟩ := hham
  haveI : NeZero n := ⟨by omega⟩
  let step := finRotate n
  have hstep (i : Fin n) : adj (cyc i) (cyc (step i)) = true := by
    apply hadj
    rw [show step i = i + 1 from finRotate_apply i]
    simp [Fin.add_def, Nat.mod_eq_of_lt (show 1 < n by omega)]
  have reach (i j : Fin n) : ∃ t : ℕ, ((step : Fin n → Fin n)^[t]) i = j := by
    refine ⟨(j - i).val, ?_⟩
    rw [← finCycle_eq_finRotate_iterate]
    simp [add_comm]
  have along (i : Fin n) (t : ℕ) (hout : ∀ j ≤ t, cyc (((step : Fin n → Fin n)^[j]) i) ∉ S) :
      comp (cyc (((step : Fin n → Fin n)^[t]) i)) = comp (cyc i) := by
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [Function.iterate_succ_apply']
      exact (hcomp _ _ (hout t (by omega))
        (by simpa only [Function.iterate_succ_apply'] using hout (t+1) le_rfl) (hstep _)).symm.trans
        (ih (fun j hj => hout j (by omega)))
  have hnonempty : S.Nonempty := by
    by_contra hfalse
    have hall (u : Fin n) : u ∉ S := fun hu => hfalse ⟨u, hu⟩
    obtain ⟨u, -, hu⟩ := hcover ⟨0, by omega⟩
    obtain ⟨v, -, hv⟩ := hcover ⟨1, by omega⟩
    obtain ⟨i, rfl⟩ := hbij.surjective u
    obtain ⟨j, rfl⟩ := hbij.surjective v
    obtain ⟨t, ht⟩ := reach i j
    have he := along i t (fun s _ => hall _)
    rw [ht, hu, hv] at he
    exact (by decide : (1 : ℕ) ≠ 0) (congrArg (fun x : Fin k => x.val) he)
  have rep (c : Fin k) : ∃ i : Fin n, cyc i ∉ S ∧ comp (cyc i) = c := by
    obtain ⟨u, hu, hcu⟩ := hcover c
    obtain ⟨i, rfl⟩ := hbij.surjective u
    exact ⟨i, hu, hcu⟩
  let start (c : Fin k) := Classical.choose (rep c)
  have start_ok (c : Fin k) : cyc (start c) ∉ S ∧ comp (cyc (start c)) = c :=
    Classical.choose_spec (rep c)
  have exists_hit (c : Fin k) : ∃ t, cyc (((step : Fin n → Fin n)^[t]) (start c)) ∈ S := by
    obtain ⟨u, hu⟩ := hnonempty
    obtain ⟨i, rfl⟩ := hbij.surjective u
    obtain ⟨t, ht⟩ := reach (start c) i
    exact ⟨t, ht.symm ▸ hu⟩
  let hit (c : Fin k) := Nat.find (exists_hit c)
  have hit_pos (c : Fin k) : 0 < hit c := by
    by_contra! he
    have bad := Nat.find_spec (exists_hit c)
    change cyc (((step : Fin n → Fin n)^[hit c]) (start c)) ∈ S at bad
    rw [Nat.eq_zero_of_le_zero he, Function.iterate_zero, id_eq] at bad
    exact (start_ok c).1 bad
  let pre (c : Fin k) := ((step : Fin n → Fin n)^[hit c - 1]) (start c)
  have hpre (c : Fin k) : comp (cyc (pre c)) = c := by
    refine (along (start c) (hit c - 1) ?_).trans (start_ok c).2
    intro j hj
    apply Nat.find_min (exists_hit c)
    change j < hit c
    have := hit_pos c
    omega
  have hhit (c : Fin k) : cyc (step (pre c)) ∈ S := by
    dsimp only [pre]
    have hev := Function.iterate_succ_apply' (step : Fin n → Fin n) (hit c - 1) (start c)
    rw [← hev, show (hit c - 1).succ = hit c by have := hit_pos c; omega]
    exact Nat.find_spec (exists_hit c)
  let f (c : Fin k) : ↥S := ⟨cyc (step (pre c)), hhit c⟩
  have hf : Function.Injective f := by
    intro c d he
    have hpre_eq : pre c = pre d := step.injective (hbij.injective (congrArg Subtype.val he))
    rw [← hpre c, ← hpre d, hpre_eq]
  have hsize := Fintype.card_le_of_injective f hf
  simp only [Fintype.card_fin, Fintype.card_coe] at hsize
  simpa only [one_mul] using (show (k : ℝ) ≤ S.card by exact_mod_cast hsize)

#print axioms ham_implies_1tough_ok

end ChvatalToughnessDag.HamiltonianImpliesOneToughWitness
