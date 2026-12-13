import BollobasEldridgePackDag.Specs

open scoped Classical

namespace BollobasEldridgePackDag.ThreeLeD1LeD2BollobasEldridgeGate


theorem d3_plus_bec_pack_gate_ok : BollobasEldridgePackDag.Specs.ThreeLeD1LeD2BollobasEldridgeGateSpec := by
  intro spencer aigner symmetry high
  have ordered (n d₁ d₂ : ℕ) (hn : 1 ≤ n) (hord : d₁ ≤ d₂)
      (hprod : (d₁ + 1) * (d₂ + 1) ≤ n + 1)
      (G₁ G₂ : SimpleGraph (Fin n)) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
      (h₁ : ∀ v, G₁.degree v ≤ d₁) (h₂ : ∀ v, G₂.degree v ≤ d₂) :
      ∃ σ : Equiv.Perm (Fin n), ∀ u v, G₁.Adj u v → ¬ G₂.Adj (σ u) (σ v) := by
    by_cases h : 2 * d₁ * d₂ < n
    · exact spencer n d₁ d₂ hn h G₁ G₂ h₁ h₂
    have hd₁ : 2 ≤ d₁ := by
      by_contra! hd
      have hcases : d₁ = 0 ∨ d₁ = 1 := by omega
      rcases hcases with rfl | rfl
      · simp at h
        omega
      · simp only [Nat.reduceAdd, mul_one, Nat.mul_add, Nat.reduceMul] at h hprod
        omega
    by_cases hd : d₁ = 2
    · subst d₁
      exact aigner n d₂ hn hprod G₁ G₂ h₁ h₂
    · exact high n d₁ d₂ (by omega) hord (le_of_not_gt h) hprod G₁ G₂ h₁ h₂
  intro n d₁ d₂ hn hprod G₁ G₂ _ _ h₁ h₂
  by_cases h : d₁ ≤ d₂
  · exact ordered n d₁ d₂ hn h hprod G₁ G₂ h₁ h₂
  · have hprod' : (d₂ + 1) * (d₁ + 1) ≤ n + 1 := by simpa only [Nat.mul_comm] using hprod
    obtain ⟨σ, hσ⟩ := ordered n d₂ d₁ hn (by omega) hprod' G₂ G₁ h₂ h₁
    exact ⟨σ.symm, (symmetry n G₂ G₁ σ).1 hσ⟩

end BollobasEldridgePackDag.ThreeLeD1LeD2BollobasEldridgeGate
