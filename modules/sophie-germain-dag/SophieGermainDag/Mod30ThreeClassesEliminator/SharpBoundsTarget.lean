import SophieGermainDag.Specs
import Mathlib.Data.Fintype.Fin

open scoped Classical

namespace SophieGermainDag.Mod30ThreeClassesEliminator


theorem mod30_sophie_germain_ok : SophieGermainDag.Specs.Mod30ThreeClassesEliminatorSpec := by

  rintro p hp ⟨pPrime,qPrime⟩
  have excl {n d : ℕ} (h : n.Prime) (hd : 1 < d) (hn : d < n) : n % d ≠ 0 := by
    intro he
    rcases (Nat.dvd_prime h).mp (Nat.dvd_of_mod_eq_zero he) with h | h <;> omega
  have h2 : p % 2 ≠ 0 := excl pPrime (by decide) (by omega)
  have h3 : p % 3 ≠ 0 := excl pPrime (by decide) (by omega)
  have h5 : p % 5 ≠ 0 := excl pPrime (by decide) (by omega)
  have hq3 : (2*p+1) % 3 ≠ 0 := excl qPrime (by decide) (by omega)
  have hq5 : (2*p+1) % 5 ≠ 0 := excl qPrime (by decide) (by omega)
  have finiteResidues : ∀ r : Fin 30, r.val % 2 ≠ 0 → r.val % 3 ≠ 0 → r.val % 5 ≠ 0 →
      (2*r.val+1) % 3 ≠ 0 → (2*r.val+1) % 5 ≠ 0 → r.val ∈ ({11,23,29} : Finset ℕ) := by
    decide +kernel
  exact finiteResidues ⟨p%30,Nat.mod_lt p (by decide)⟩
    (by change (p%30)%2 ≠ 0; omega)
    (by change (p%30)%3 ≠ 0; omega)
    (by change (p%30)%5 ≠ 0; omega)
    (by change (2*(p%30)+1)%3 ≠ 0; omega)
    (by change (2*(p%30)+1)%5 ≠ 0; omega)


end SophieGermainDag.Mod30ThreeClassesEliminator
