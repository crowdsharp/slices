import FermatLastTheoremDag.Specs

open scoped Classical

namespace FermatLastTheoremDag.ReductionGate


theorem reduction_gate_ok : FermatLastTheoremDag.Specs.ReductionGateSpec := by
  intro quartic cubic modular n a b c hn ha hb hc he
  have pow_pos {x k : ℕ} (hx : 0 < x) : 0 < x ^ k := Nat.pow_pos_iff.mpr (Or.inl hx)
  have lift (d k : ℕ) (hk : n = d * k) :
      (a ^ k) ^ d + (b ^ k) ^ d = (c ^ k) ^ d := by
    simpa only [← pow_mul, Nat.mul_comm k d, ← hk] using he
  rcases quartic.1 n hn with hd | ⟨p, hp, hp₃, hd⟩
  · obtain ⟨k, hk⟩ := hd
    apply quartic.2 (a ^ k) (b ^ k) ((c ^ k) ^ 2)
      (pow_pos ha) (pow_pos hb) (pow_pos (pow_pos hc))
    rw [← pow_mul (c ^ k) 2 2]
    exact lift 4 k hk
  · obtain ⟨k, hk⟩ := hd
    by_cases hpc : p = 3
    · subst p
      exact cubic (a ^ k) (b ^ k) (c ^ k) (pow_pos ha) (pow_pos hb) (pow_pos hc) (lift 3 k hk)
    · have hp₄ : p ≠ 4 := fun h => by subst p; exact (by decide : ¬ Nat.Prime 4) hp
      exact modular p (a ^ k) (b ^ k) (c ^ k) hp (by omega)
        (pow_pos ha) (pow_pos hb) (pow_pos hc) (lift p k hk)

end FermatLastTheoremDag.ReductionGate
