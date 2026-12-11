/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_saw_nonbacktracking_4_times_3pow/ -/

import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Prod
import Mathlib.Data.Fintype.BigOperators

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Square-Lattice Self-Avoiding Walk Elementary Bracket (2ⁿ ≤ c_n(ℤ²) ≤ 4 · 3ⁿ⁻¹ for All n ≥ 1) (`lemma-saw-nonbacktracking-4-times-3pow`): Every North/East walk ({(1,0), (0,1)}ⁿ) is strictly x+y-monotone and hence self-avoiding (giving 2ⁿ ≤ c_n), while no self-avoiding walk can immediately reverse its previous step (giving c_n ≤ 4 · 3^{n−1}). -/
def sawStepL (d : Fin 4) : ℤ × ℤ :=
  match d.val with
  | 0 => (1, 0)
  | 1 => (-1, 0)
  | 2 => (0, 1)
  | _ => (0, -1)

def sawPosL {n : ℕ} (w : Fin n → Fin 4) (k : ℕ) : ℤ × ℤ :=
  (∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k), (sawStepL (w i)).1,
   ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k), (sawStepL (w i)).2)

def lemma_saw_nonbacktracking_4_times_3pow_spec : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    let cn := (Finset.univ.filter (fun w : Fin n → Fin 4 =>
      Function.Injective (fun k : Fin (n + 1) => sawPosL w k.val))).card
    2 ^ n ≤ cn ∧ cn ≤ 4 * (3 ^ (n - 1))

private theorem pos_succ {n : ℕ} (w : Fin n → Fin 4) (k : ℕ) (hk : k < n) :
    sawPosL w (k+1) = sawPosL w k + sawStepL (w ⟨k,hk⟩) := by
  have he : (Finset.univ.filter (fun i : Fin n => i.val < k+1)) =
      insert (⟨k,hk⟩ : Fin n) (Finset.univ.filter (fun i : Fin n => i.val < k)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  have hnot : (⟨k,hk⟩ : Fin n) ∉ Finset.univ.filter (fun i : Fin n => i.val < k) := by simp
  apply Prod.ext <;> simp [sawPosL, he, Finset.sum_insert hnot, add_comm]

private def positiveDir (i : Fin 2) : Fin 4 := if i = 0 then 0 else 2

private theorem positiveDir_inj : Function.Injective positiveDir := by
  unfold Function.Injective
  decide +kernel

private theorem positive_step : ∀ i, (sawStepL (positiveDir i)).1+(sawStepL (positiveDir i)).2=1 :=
  by decide +kernel

private def opposite (i : Fin 4) : Fin 4 :=
  if i=0 then 1 else if i=1 then 0 else if i=2 then 3 else 2

private theorem opposite_step : ∀ i : Fin 4, sawStepL (opposite i) = -sawStepL i :=
  by decide +kernel

private noncomputable def walks (n : ℕ) : Finset (Fin n → Fin 4) :=
  Finset.univ.filter (fun w => Function.Injective (fun k : Fin (n+1) => sawPosL w k.val))

private theorem walks_lower (n : ℕ) : 2^n ≤ (walks n).card := by
  let f (g : Fin n → Fin 2) (i : Fin n) := positiveDir (g i)
  have hg (g : Fin n → Fin 2) (k : ℕ) (hk : k ≤ n) :
      (sawPosL (f g) k).1 + (sawPosL (f g) k).2 = k := by
    induction k with
    | zero => simp [sawPosL]
    | succ k ih =>
      rw [pos_succ _ _ (by omega)]
      have hh := ih (by omega)
      have hs := positive_step (g ⟨k,by omega⟩)
      change (sawPosL (f g) k).1+(sawStepL (positiveDir (g ⟨k,_⟩))).1+
        ((sawPosL (f g) k).2+(sawStepL (positiveDir (g ⟨k,_⟩))).2) = (k+1:ℕ)
      omega
  have hs (g : Fin n → Fin 2) : f g ∈ walks n := by
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    intro u v h
    have he := congrArg (fun p : ℤ × ℤ => p.1+p.2) h
    rw [hg g u.val (by omega), hg g v.val (by omega)] at he
    exact Fin.ext (by exact_mod_cast he)
  let e (g : Fin n → Fin 2) : walks n := ⟨f g, hs g⟩
  have he : Function.Injective e := by
    intro g h hh
    funext i
    exact positiveDir_inj (congrFun (congrArg Subtype.val hh) i)
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective e he

private def pack (a b : Fin 4) (h : b ≠ a) : Fin 3 :=
  ⟨if b.val < a.val then b.val else b.val-1, by
    have hne : b.val ≠ a.val := fun e => h (Fin.ext e)
    have ha := a.isLt
    have hb := b.isLt
    split <;> omega⟩

private theorem pack_inj (a b c : Fin 4) (hb : b ≠ a) (hc : c ≠ a)
    (h : pack a b hb = pack a c hc) : b = c := by
  have hbn : b.val ≠ a.val := fun e => hb (Fin.ext e)
  have hcn : c.val ≠ a.val := fun e => hc (Fin.ext e)
  have he := congrArg Fin.val h
  simp only [pack] at he
  apply Fin.ext
  split_ifs at he <;> omega

private theorem no_reverse (n : ℕ) (w : walks (n+1)) (i : Fin n) :
    w.val i.succ ≠ opposite (w.val i.castSucc) := by
  intro h
  have hinj := (Finset.mem_filter.1 w.2).2
  have hs : sawPosL w.val (i.val+2) = sawPosL w.val i.val := by
    rw [show i.val+2=i.val+1+1 by omega, pos_succ _ (i.val+1) (by omega),
      pos_succ _ i.val (by omega)]
    change sawPosL w.val i.val + sawStepL (w.val i.castSucc) + sawStepL (w.val i.succ) =
      sawPosL w.val i.val
    rw [h, opposite_step, add_assoc, add_neg_cancel, add_zero]
  have he := hinj (a₁ := ⟨i.val+2,by omega⟩) (a₂ := ⟨i.val,by omega⟩) hs
  have he' := congrArg Fin.val he
  change i.val+2=i.val at he'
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

theorem target_lemma : lemma_saw_nonbacktracking_4_times_3pow_spec := by
  intro n hn
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  exact ⟨walks_lower _, walks_upper _⟩

#print axioms target_lemma

end CrowdSharp.Lemmas
