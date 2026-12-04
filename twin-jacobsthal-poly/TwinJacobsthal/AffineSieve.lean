import TwinJacobsthal.Finiteness
import TwinJacobsthal.Condensation
import Mathlib.Data.Int.ModEq

namespace TwinJacobsthal

/-- Translating the interval and all forbidden classes preserves coverage. -/
theorem residueHit_translate (ps : List ℕ) (u v : ℕ → ℤ) (x c : ℤ) :
    ResidueHit ps (fun p => u p + c) (fun p => v p + c) (x + c) ↔
      ResidueHit ps u v x := by
  unfold ResidueHit
  simp only [Int.emod_add_cancel_right]

/-- An invertible affine change of variable maps each residue class to one class. -/
theorem affine_residue_iff {d p : ℕ} (hdp : Nat.Coprime d p) (c x u : ℤ) :
    (c + d * x) % p = u % p ↔
      x % p = (Nat.gcdA d p * (u - c)) % p := by
  have hi : Int.ModEq (p : ℤ) ((d : ℤ) * Nat.gcdA d p) 1 := by
    simpa only [hdp.gcd_eq_one, Nat.cast_one] using Int.gcd_a_modEq d p
  change Int.ModEq (p : ℤ) (c + d * x) u ↔ _
  constructor
  · intro hx
    have hs : Int.ModEq (p : ℤ) (Nat.gcdA d p * ((d : ℤ) * x))
        (Nat.gcdA d p * (u - c)) := by
      simpa only [add_sub_cancel_left] using (hx.sub_right c).mul_left (Nat.gcdA d p)
    have hl : Int.ModEq (p : ℤ) (Nat.gcdA d p * ((d : ℤ) * x)) x := by
      simpa only [one_mul, mul_one, mul_assoc, mul_comm, mul_left_comm] using hi.mul_right x
    exact hl.symm.trans hs
  · intro hx
    have hx' : Int.ModEq (p : ℤ) x (Nat.gcdA d p * (u - c)) := hx
    have hs : Int.ModEq (p : ℤ) ((d : ℤ) * x) (u - c) :=
      (hx'.mul_left d).trans (by
        simpa only [one_mul, mul_assoc] using hi.mul_right (u - c))
    simpa only [add_sub_cancel] using hs.add_left c

theorem residueHit_affine (ps : List ℕ) (u v : ℕ → ℤ) (d : ℕ) (c x : ℤ)
    (hdp : ∀ p ∈ ps, Nat.Coprime d p) :
    ResidueHit ps u v (c + d * x) ↔
      ResidueHit ps (fun p => Nat.gcdA d p * (u p - c))
        (fun p => Nat.gcdA d p * (v p - c)) x := by
  unfold ResidueHit
  constructor
  · rintro ⟨p, hp, hu | hv⟩
    · exact ⟨p, hp, Or.inl ((affine_residue_iff (hdp p hp) c x (u p)).mp hu)⟩
    · exact ⟨p, hp, Or.inr ((affine_residue_iff (hdp p hp) c x (v p)).mp hv)⟩
  · rintro ⟨p, hp, hu | hv⟩
    · exact ⟨p, hp, Or.inl ((affine_residue_iff (hdp p hp) c x (u p)).mpr hu)⟩
    · exact ⟨p, hp, Or.inr ((affine_residue_iff (hdp p hp) c x (v p)).mpr hv)⟩

/-- Uniform survivor bound for all assignments and all integer translates. -/
def ResidueBound (ps : List ℕ) (L : ℕ) : Prop :=
  ∀ u v : ℕ → ℤ, ParityCompatible ps u v →
    IntervalBound (fun x => ¬ ResidueHit ps u v x) L

/-- Passing between zero-based coverings and arbitrary translates costs no length. -/
theorem residueBound_iff_not_coverable (ps : List ℕ) (L : ℕ) :
    ResidueBound ps L ↔ ¬ Coverable ps L := by
  classical
  constructor
  · intro hb hc
    obtain ⟨u, v, he, hc⟩ := hc
    obtain ⟨q, hq, hqL, hgood⟩ := hb u v he 0
    exact hgood (by simpa using hc q hq hqL)
  · intro hn u v he a
    by_contra hfail
    have hc : ∀ q : ℕ, 1 ≤ q → q ≤ L → ResidueHit ps u v (a + q) := by
      intro q hq hqL
      by_contra hg
      exact hfail ⟨q, hq, hqL, hg⟩
    apply hn
    refine ⟨fun p => u p - a, fun p => v p - a, ?_, ?_⟩
    · intro h2
      exact (show Int.ModEq 2 (u 2) (v 2) from he h2).sub_right a
    · intro q hq hqL
      obtain ⟨p, hp, hu | hv⟩ := hc q hq hqL
      · refine ⟨p, hp, Or.inl ?_⟩
        simpa only [add_sub_cancel_left] using
          (show Int.ModEq (p : ℤ) (a + q) (u p) from hu).sub_right a
      · refine ⟨p, hp, Or.inr ?_⟩
        simpa only [add_sub_cancel_left] using
          (show Int.ModEq (p : ℤ) (a + q) (v p) from hv).sub_right a

theorem residueBound_of_pairedBound {ps : List ℕ} (hp : PrimeSupport ps)
    {L : ℕ} (hb : PairedBound ps.prod L) : ResidueBound ps L :=
  (residueBound_iff_not_coverable ps L).mpr
    ((pairedBound_iff_not_coverable hp hb.1).mp hb)

theorem pairedBound_of_residueBound {ps : List ℕ} (hp : PrimeSupport ps)
    {L : ℕ} (hL : 0 < L) (hb : ResidueBound ps L) : PairedBound ps.prod L :=
  (pairedBound_iff_not_coverable hp hL).mpr ((residueBound_iff_not_coverable ps L).mp hb)

end TwinJacobsthal
