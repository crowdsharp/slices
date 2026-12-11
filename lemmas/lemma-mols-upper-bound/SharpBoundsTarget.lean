import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Logic.Equiv.Defs

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/lemma_mols_upper_bound/ -/



namespace CrowdSharp.Lemmas

/-- Universal MOLS Upper Bound: N(n) ≤ n - 1 -/
noncomputable def lemma_mols_upper_bound_spec : Prop :=
  ∀ (n k : ℕ) (L : Fin k → Fin n → Fin n → Fin n),
    2 ≤ n →
    (∀ t r, Function.Bijective (fun c : Fin n => L t r c)) →
    (∀ t c, Function.Bijective (fun r : Fin n => L t r c)) →
    (∀ t1 t2 : Fin k, t1 ≠ t2 →
      Function.Injective (fun p : Fin n × Fin n => (L t1 p.1 p.2, L t2 p.1 p.2))) →
    k ≤ n - 1

theorem target_lemma : lemma_mols_upper_bound_spec := by
  intro n k L hn hrow hcol hortho
  let o : Fin n := ⟨0,by omega⟩
  let r : Fin n := ⟨1,by omega⟩
  have hro : r ≠ o := by
    intro h
    have he := congrArg Fin.val h
    change 1=0 at he
    omega
  let E (t : Fin k) : Fin n ≃ Fin n := Equiv.ofBijective _ (hrow t o)
  let f (t : Fin k) := (E t).symm (L t r o)
  have hf (t : Fin k) : L t o (f t) = L t r o := (E t).apply_symm_apply _
  have hnz (t : Fin k) : f t ≠ o := by
    intro he
    have hh := hf t
    rw [he] at hh
    exact hro ((hcol t o).1 hh).symm
  have hfinj : Function.Injective f := by
    intro t s he
    by_contra hts
    have hh : (L t o (f t),L s o (f t)) = (L t r o,L s r o) := Prod.ext (hf t) (he.symm ▸ hf s)
    have hp : (o,f t) = (r,o) := hortho t s hts hh
    exact hro (congrArg Prod.fst hp).symm
  have hpos (t : Fin k) : 0 < (f t).val := by
    by_contra! he
    exact hnz t (Fin.ext (by change (f t).val=0; omega))
  let g (t : Fin k) : Fin (n-1) := ⟨(f t).val-1, by
    have := (f t).isLt
    omega⟩
  have hginj : Function.Injective g := by
    intro a b h
    have hx : (f a).val-1 = (f b).val-1 := congrArg Fin.val h
    exact hfinj (Fin.ext (by have := hpos a; have := hpos b; omega))
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective g hginj

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
