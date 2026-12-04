import Goldbach.V61MidpointPacked

namespace Goldbach

/-- A finite midpoint certificate with a uniform integral bound on the imbalance. -/
def BoundedMidpoint (n maxGap : ℕ) : Prop :=
  ∃ a b : ℕ, a ≤ b ∧ 1 < a ∧ 1 < b ∧ GoodPair n a b ∧
    (a * b).Coprime 6 ∧ AlmostPrime 2 a ∧ AlmostPrime 2 b ∧
    bigOmega (a * b) ≤ 4 ∧ b - a ≤ maxGap ∧
    ((b - a : ℕ) : ℝ) < (n : ℝ) ^ ((23 : ℝ) / 25)

theorem BoundedMidpoint.mono {n lower upper : ℕ}
    (h : BoundedMidpoint n lower) (hgap : lower ≤ upper) :
    BoundedMidpoint n upper := by
  obtain ⟨a, b, horder, ha, hb, hgood, hrough, haP₂, hbP₂, hcount, hab, hpow⟩ := h
  exact ⟨a, b, horder, ha, hb, hgood, hrough, haP₂, hbP₂, hcount, hab.trans hgap, hpow⟩

theorem midpoint_of_covered {modulus maxD start count q n : ℕ}
    (covered : MidpointPacked.Covered modulus maxD start count)
    (hq : 0 < q) (h6 : 6 ∣ modulus)
    (hprimes : ∀ p : ℕ, p.Prime → p < q → p ∣ modulus)
    (he : Even n) (hlo : 2 * start ≤ n) (hhi : n < 2 * (start + count))
    (hcube : n < q ^ 3) : BoundedMidpoint n (2 * maxD) := by
  obtain ⟨half, hhalf⟩ := he
  rw [show n = 2 * half by omega] at hlo hhi hcube ⊢
  obtain ⟨d, hd, hcert⟩ := covered (half := half) (by omega) (by omega)
  exact midpoint_of_certificate hcert hd hq hcube h6 hprimes

end Goldbach
