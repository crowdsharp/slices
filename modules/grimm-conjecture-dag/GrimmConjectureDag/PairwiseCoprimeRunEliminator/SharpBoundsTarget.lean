import GrimmConjectureDag.Specs
import Mathlib.Data.Nat.Prime.Basic

open scoped Classical

namespace GrimmConjectureDag.PairwiseCoprimeRunEliminator


theorem pairwise_coprime_grimm_ok : GrimmConjectureDag.Specs.PairwiseCoprimeRunEliminatorSpec := by
  intro n k hn _ _ hCop
  let p (i : Fin k) := (n + i.val + 1).minFac
  have hP (i : Fin k) : (p i).Prime := Nat.minFac_prime (by omega)
  have hD (i : Fin k) : p i ∣ n + i.val + 1 := Nat.minFac_dvd _
  refine ⟨p, ?_, fun i => ⟨hP i, hD i⟩⟩
  intro i j hij
  by_contra hn
  have h := Nat.dvd_gcd (hD i) (hij.symm ▸ hD j)
  have hc : Nat.gcd (n + i.val + 1) (n + j.val + 1) = 1 := hCop i j hn
  rw [hc] at h
  exact (hP i).ne_one (Nat.dvd_one.mp h)

end GrimmConjectureDag.PairwiseCoprimeRunEliminator
