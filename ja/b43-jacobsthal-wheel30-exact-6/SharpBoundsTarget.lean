import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Tactic.NormNum
import Mathlib.Data.ZMod.Basic

namespace SharpBounds

/-- Exact Jacobsthal Function j(30) = max{b − a : Consecutive Coprimes to 30 = 2·3·5} ≤ C (`j(30) = max{b - a : 1 <= a < b <= 61, gcd(a,30)=gcd(b,30)=1, none between} <= C  (8 -> sharp 6)`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ a ∈ Finset.Icc 1 61, ∀ b ∈ Finset.Icc 1 61, a < b → Nat.Coprime a 30 → Nat.Coprime b 30 → (∀ m ∈ Finset.Icc (a + 1) (b - 1), ¬ Nat.Coprime m 30) → ((b - a : ℕ) : ℝ) ≤ C

end SharpBounds

namespace SharpBounds
private theorem verifiedBlock0 :
    ∀ r : Fin 30, ∃ d : Fin 6, Nat.Coprime ((r : ℕ) + ((d : ℕ)+1)) 30 := by
  decide +kernel

private theorem nearby (a : ℕ) :
    ∃ d : ℕ, 1 ≤ d ∧ d ≤ 6 ∧ Nat.Coprime (a+d) 30 := by
  have hm : a % 30 < 30 := Nat.mod_lt _ (by decide)
  have h : ∃ d : Fin 6, Nat.Coprime (a % 30+((d : ℕ)+1)) 30 := by
    exact verifiedBlock0 ⟨_,hm⟩
  obtain ⟨d,hd⟩ := h
  let delta := (d : ℕ)+1
  refine ⟨delta, by omega, by have := d.isLt; omega, ?_⟩
  have hm : (a+delta) % 30 = (a % 30+delta) % 30 := by
    have h₁ := Nat.add_mod a delta 30
    have h₂ := Nat.add_mod (a % 30) delta 30
    rw [Nat.mod_mod] at h₂
    exact h₁.trans h₂.symm
  exact (ZMod.coprime_mod_iff_coprime _ _).mp
    (hm ▸ (ZMod.coprime_mod_iff_coprime _ _).mpr hd)

theorem target_bound : target_pred (6 : ℝ) := by
  intro a _ b _ hab _ _ hno
  obtain ⟨d,hd,hd',hc⟩ := nearby a
  have hb : b-a ≤ 6 := by
    by_contra! hh
    exact hno (a+d) (Finset.mem_Icc.mpr ⟨by omega,by omega⟩) hc
  exact_mod_cast hb

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
