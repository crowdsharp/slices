import Mathlib.Data.Fintype.Fin

open scoped Classical

namespace CrowdSharp.Lemmas

/-- 1D Sperner Boundary-Opposite Odd Panchromatic Parity (#{c_k ≠ c_{k+1}} % 2 = 1) (`lemma-sperner-1d-odd-parity-identity`): Proves that every Boolean coloring of a subdivided 1-simplex with opposite endpoint colors has an odd (hence ≥ 1) number of panchromatic edges. -/
def lemma_sperner_1d_odd_parity_identity_spec : Prop :=
  ∀ (N : ℕ) (c : Fin (N + 2) → Bool),
    c 0 ≠ c (Fin.last (N + 1)) →
    ((Finset.univ.filter (fun k : Fin (N + 1) => c k.castSucc ≠ c k.succ)).card) % 2 = 1

private theorem edgeParity (k : ℕ) (c : Fin (k+1) → Bool) :
    (Finset.univ.filter (fun i : Fin k => c i.castSucc ≠ c i.succ)).card % 2 =
      if c 0 = c (Fin.last k) then 0 else 1 := by
  induction k with
  | zero => simp [show Fin.last 0 = 0 from rfl]
  | succ k ih =>
    rw [Fin.card_filter_univ_succ']
    let t : Fin (k+1) → Bool := fun i => c i.succ
    have h := ih t
    change ((if c 0 ≠ t 0 then 1 else 0) +
      (Finset.univ.filter (fun i : Fin k => t i.castSucc ≠ t i.succ)).card) % 2 =
        if c 0 = t (Fin.last k) then 0 else 1
    generalize he : (Finset.univ.filter (fun i : Fin k => t i.castSucc ≠ t i.succ)).card = a at h ⊢
    rw [Nat.add_mod]
    cases ha : c 0 <;> cases hb : t 0 <;> cases hc : t (Fin.last k) <;> simp_all

theorem target_lemma : lemma_sperner_1d_odd_parity_identity_spec := by
  intro N c h
  simpa [h] using edgeParity (N+1) c

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
