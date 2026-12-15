import ShortApPrimesDag.Specs
import Mathlib.Data.Nat.GCD.Basic

open scoped Classical

namespace ShortApPrimesDag.CanonicalResidueModQAdapter


theorem canon_residue_mod_q_ok : ShortApPrimesDag.Specs.CanonicalResidueModQAdapterSpec := by
  intro q a p _
  have h : Nat.gcd a q = Nat.gcd (a % q) q := (Nat.gcd_comm a q).trans (Nat.gcd_rec q a)
  exact ⟨by rw [h], by rw [Nat.mod_mod]⟩

end ShortApPrimesDag.CanonicalResidueModQAdapter
