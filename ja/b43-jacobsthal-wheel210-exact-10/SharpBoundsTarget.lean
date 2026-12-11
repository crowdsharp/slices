import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Tactic.NormNum
import Mathlib.Data.ZMod.Basic

namespace SharpBounds

/-- Exact Jacobsthal Function j(210) = max{b − a : Consecutive Coprimes to 210 = 2·3·5·7} ≤ C (`j(210) = max{b - a : 1 <= a < b <= 421, gcd(a,210)=gcd(b,210)=1, none between} <= C  (14 -> sharp 10)`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ a ∈ Finset.Icc 1 421, ∀ b ∈ Finset.Icc 1 421, a < b → Nat.Coprime a 210 → Nat.Coprime b 210 → (∀ m ∈ Finset.Icc (a + 1) (b - 1), ¬ Nat.Coprime m 210) → ((b - a : ℕ) : ℝ) ≤ C

end SharpBounds

namespace SharpBounds
private theorem verifiedBlock0 :
    ∀ r : Fin 105, ∃ d : Fin 10, Nat.Coprime ((r : ℕ) + ((d : ℕ)+1)) 210 := by
  decide +kernel

private theorem verifiedBlock105 :
    ∀ r : Fin 105, ∃ d : Fin 10, Nat.Coprime ((105+(r : ℕ)) + ((d : ℕ)+1)) 210 := by
  decide +kernel

private theorem nearby (a : ℕ) :
    ∃ d : ℕ, 1 ≤ d ∧ d ≤ 10 ∧ Nat.Coprime (a+d) 210 := by
  have hm : a % 210 < 210 := Nat.mod_lt _ (by decide)
  have h : ∃ d : Fin 10, Nat.Coprime (a % 210+((d : ℕ)+1)) 210 := by
    by_cases ht : a % 210 < 105
    · exact verifiedBlock0 ⟨_,ht⟩
    · have h := verifiedBlock105 ⟨a % 210-105,by omega⟩
      have he : 105 + (a % 210-105) = a % 210 := by omega
      simpa only [he] using h
  obtain ⟨d,hd⟩ := h
  let delta := (d : ℕ)+1
  refine ⟨delta, by omega, by have := d.isLt; omega, ?_⟩
  have hm : (a+delta) % 210 = (a % 210+delta) % 210 := by
    have h₁ := Nat.add_mod a delta 210
    have h₂ := Nat.add_mod (a % 210) delta 210
    rw [Nat.mod_mod] at h₂
    exact h₁.trans h₂.symm
  exact (ZMod.coprime_mod_iff_coprime _ _).mp
    (hm ▸ (ZMod.coprime_mod_iff_coprime _ _).mpr hd)

theorem target_bound : target_pred (10 : ℝ) := by
  intro a _ b _ hab _ _ hno
  obtain ⟨d,hd,hd',hc⟩ := nearby a
  have hb : b-a ≤ 10 := by
    by_contra! hh
    exact hno (a+d) (Finset.mem_Icc.mpr ⟨by omega,by omega⟩) hc
  exact_mod_cast hb

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
