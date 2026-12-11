import Mathlib.Data.Fintype.Fin
import Mathlib.Basic.Real.Basic

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — 1D Sperner Lemma Minimum Panchromatic Edge Count (≥ C) (`sperner-1d-min-panchromatic-edges`):
    Exact sharp lower bound C = 1 on panchromatic edges in 1D Sperner's Lemma. -/
def Sperner1dMinPanchromaticEdgesBound (C : ℝ) : Prop :=
  ∀ (N : ℕ) (c : Fin (N + 2) → Bool),
    c 0 ≠ c (Fin.last (N + 1)) →
    C ≤ (((Finset.univ.filter (fun k : Fin (N + 1) => c k.castSucc ≠ c k.succ)).card : ℕ) : ℝ)

end SharpBounds

namespace SharpBounds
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

theorem target_bound : Sperner1dMinPanchromaticEdgesBound (1) := by
  intro N c h
  have hr := edgeParity (N+1) c
  simp only [if_neg h] at hr
  exact_mod_cast (show 1 ≤ (Finset.univ.filter (fun i : Fin (N+1) => c i.castSucc ≠ c i.succ)).card by omega)
end SharpBounds

#print axioms SharpBounds.target_bound
