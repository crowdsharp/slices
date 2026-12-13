import SpernerFixedPointDag.Specs

open scoped Classical

namespace SpernerFixedPointDag.OneDimSpernerOddParityWitness

-- Adapted from the accepted CrowdSharp record #1709 by ChubbyChaCha.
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
theorem one_dim_sperner_parity_ok : SpernerFixedPointDag.Specs.OneDimSpernerOddParityWitnessSpec := by
  intro N c h
  simpa [h] using edgeParity (N + 1) c

end SpernerFixedPointDag.OneDimSpernerOddParityWitness
