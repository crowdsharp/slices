import PolignacKtuplesDag.Specs

open scoped Classical

namespace PolignacKtuplesDag.TwinAndCousinMod6WheelEliminator


theorem twin_cousin_mod6_polignac_ok : PolignacKtuplesDag.Specs.TwinAndCousinMod6WheelEliminatorSpec := by
  intro p hp
  have noDiv (n d : ℕ) (hn : n.Prime) (hd : 2 ≤ d) (hdn : d < n) :
      n % d ≠ 0 := by
    intro hmod
    rcases (Nat.dvd_prime hn).mp (Nat.dvd_of_mod_eq_zero hmod) with h | h
    · omega
    · omega
  have residue :
      p % 6 = 0 ∨ p % 6 = 1 ∨ p % 6 = 2 ∨ p % 6 = 3 ∨ p % 6 = 4 ∨ p % 6 = 5 := by omega
  constructor
  · intro h
    have hp2 := noDiv p 2 h.1 (by omega) (by omega)
    have hp3 := noDiv p 3 h.1 (by omega) (by omega)
    have hq3 := noDiv (p + 2) 3 (by simpa using h.2.1) (by omega) (by omega)
    rw [← Nat.mod_mod_of_dvd p (by decide : 2 ∣ 6)] at hp2
    rw [← Nat.mod_mod_of_dvd p (by decide : 3 ∣ 6)] at hp3
    rw [Nat.add_mod, ← Nat.mod_mod_of_dvd p (by decide : 3 ∣ 6)] at hq3
    rcases residue with hr | hr | hr | hr | hr | hr
    · exact (hp2 (by rw [hr])).elim
    · exact (hq3 (by rw [hr])).elim
    · exact (hp2 (by rw [hr])).elim
    · exact (hp3 (by rw [hr])).elim
    · exact (hp2 (by rw [hr])).elim
    · exact hr
  · intro h
    have hp2 := noDiv p 2 h.1 (by omega) (by omega)
    have hp3 := noDiv p 3 h.1 (by omega) (by omega)
    have hq3 := noDiv (p + 4) 3 (by simpa using h.2.1) (by omega) (by omega)
    rw [← Nat.mod_mod_of_dvd p (by decide : 2 ∣ 6)] at hp2
    rw [← Nat.mod_mod_of_dvd p (by decide : 3 ∣ 6)] at hp3
    rw [Nat.add_mod, ← Nat.mod_mod_of_dvd p (by decide : 3 ∣ 6)] at hq3
    rcases residue with hr | hr | hr | hr | hr | hr
    · exact (hp2 (by rw [hr])).elim
    · exact hr
    · exact (hp2 (by rw [hr])).elim
    · exact (hp3 (by rw [hr])).elim
    · exact (hp2 (by rw [hr])).elim
    · exact (hq3 (by rw [hr])).elim

end PolignacKtuplesDag.TwinAndCousinMod6WheelEliminator
