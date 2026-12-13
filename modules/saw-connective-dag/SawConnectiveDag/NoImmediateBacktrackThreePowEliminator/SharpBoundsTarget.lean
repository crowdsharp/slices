import SawConnectiveDag.Specs
import Mathlib.Data.Fintype.BigOperators

open scoped Classical

namespace SawConnectiveDag.NoImmediateBacktrackThreePowEliminator

open SawConnectiveDag.Specs

private theorem pos_succ {n : ℕ} (w : Fin n → Fin 4) (k : ℕ) (hk : k < n) :
    sawPos w (k+1) = sawPos w k + sawStep (w ⟨k,hk⟩) := by
  have he : (Finset.univ.filter (fun i : Fin n => i.val < k+1)) =
      insert (⟨k,hk⟩ : Fin n) (Finset.univ.filter (fun i : Fin n => i.val < k)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  have hnot : (⟨k,hk⟩ : Fin n) ∉ Finset.univ.filter (fun i : Fin n => i.val < k) := by simp
  apply Prod.ext <;> simp [sawPos, he, Finset.sum_insert hnot, add_comm]

private def opposite (i : Fin 4) : Fin 4 :=
  if i=0 then 1 else if i=1 then 0 else if i=2 then 3 else 2

private theorem opposite_step : ∀ i : Fin 4, sawStep (opposite i) = -sawStep i :=
  by decide +kernel

private noncomputable def walks (n : ℕ) : Finset (Fin n → Fin 4) :=
  Finset.univ.filter (fun w => Function.Injective (fun k : Fin (n+1) => sawPos w k.val))

private noncomputable def pack (a b : Fin 4) (h : b ≠ a) : Fin 3 :=
  (Fin.exists_succAbove_eq h).choose

private theorem pack_inj (a b c : Fin 4) (hb : b ≠ a) (hc : c ≠ a)
    (h : pack a b hb = pack a c hc) : b = c :=
  (Fin.exists_succAbove_eq hb).choose_spec.symm.trans
    ((congrArg a.succAbove h).trans (Fin.exists_succAbove_eq hc).choose_spec)

private theorem no_reverse (n : ℕ) (w : walks (n+1)) (i : Fin n) :
    w.val i.succ ≠ opposite (w.val i.castSucc) := by
  intro h
  have hinj := (Finset.mem_filter.1 w.2).2
  have hs : sawPos w.val (i.val+2) = sawPos w.val i.val := by
    rw [show i.val+2=i.val+1+1 by omega, pos_succ _ (i.val+1) (by omega),
      pos_succ _ i.val (by omega)]
    change sawPos w.val i.val + sawStep (w.val i.castSucc) + sawStep (w.val i.succ) =
      sawPos w.val i.val
    rw [h, opposite_step, add_assoc, add_neg_cancel, add_zero]
  have he := hinj (a₁ := ⟨i.val+2,by omega⟩) (a₂ := ⟨i.val,by omega⟩) hs
  have he' : i.val + 2 = i.val := congrArg Fin.val he
  omega

private theorem walks_upper (n : ℕ) : (walks (n+1)).card ≤ 4*3^n := by
  let e (w : walks (n+1)) : Fin 4 × (Fin n → Fin 3) :=
    (w.val 0, fun i => pack (opposite (w.val i.castSucc)) (w.val i.succ) (no_reverse n w i))
  have he : Function.Injective e := by
    intro u v h
    apply Subtype.ext
    funext i
    induction i using Fin.induction with
    | zero => exact congrArg Prod.fst h
    | succ i ih =>
      have hh := congrFun (congrArg Prod.snd h) i
      change pack (opposite (u.val i.castSucc)) (u.val i.succ) (no_reverse n u i) =
        pack (opposite (v.val i.castSucc)) (v.val i.succ) (no_reverse n v i) at hh
      have hpre : opposite (u.val i.castSucc) = opposite (v.val i.castSucc) := congrArg opposite ih
      exact pack_inj _ _ _ (no_reverse n u i)
        (fun ht => no_reverse n v i (ht.trans hpre))
        (by simpa only [hpre] using hh)
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective e he
theorem saw_no_backtrack_3pow_ok : SawConnectiveDag.Specs.NoImmediateBacktrackThreePowEliminatorSpec := by
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hsame : sawCount (m + 1) = (walks (m + 1)).card := by
    unfold sawCount walks
    congr 1
  change sawCount (m + 1) ≤ 4 * (3 ^ (m + 1 - 1))
  rw [hsame, Nat.add_sub_cancel]
  exact walks_upper m

end SawConnectiveDag.NoImmediateBacktrackThreePowEliminator
