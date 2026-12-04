import TwinJacobsthal.CoverOrigin
import TwinJacobsthal.BalancedCovering

namespace TwinJacobsthal

/-- Cover an explicit finite list of positions with one labelled pair per modulus. -/
def NatCoversOn (ps xs : List ℕ) : Prop :=
  ∃ U V : ℕ → ℕ, (2 ∈ ps → U 2 % 2 = V 2 % 2) ∧
    ∀ x ∈ xs, ∃ p ∈ ps, x % p = U p % p ∨ x % p = V p % p

/-- Positions left after choosing the two canonical residues u and v. -/
def uncovered (p u v : ℕ) (xs : List ℕ) : List ℕ :=
  xs.filter (fun x => x % p != u && x % p != v)

theorem mem_uncovered (p u v x : ℕ) (xs : List ℕ) :
    x ∈ uncovered p u v xs ↔ x ∈ xs ∧ x % p ≠ u ∧ x % p ≠ v := by
  simp [uncovered, and_assoc]

theorem natCoversOn_nil (xs : List ℕ) : NatCoversOn [] xs ↔ xs = [] := by
  constructor
  · rintro ⟨U, V, _, hc⟩
    cases xs with
    | nil => rfl
    | cons x xs => obtain ⟨p, hp, _⟩ := hc x (by simp); simp at hp
  · rintro rfl
    exact ⟨fun _ => 0, fun _ => 0, by simp, by simp⟩

/-- Exhaustive branching on the first modulus, including its parity restriction. -/
theorem natCoversOn_cons {p : ℕ} {ps xs : List ℕ} (hp : 0 < p) (hnot : p ∉ ps) :
    NatCoversOn (p :: ps) xs ↔
      ∃ u < p, ∃ v < p, (p = 2 → u = v) ∧ NatCoversOn ps (uncovered p u v xs) := by
  constructor
  · rintro ⟨U, V, he, hc⟩
    refine ⟨U p % p, Nat.mod_lt _ hp, V p % p, Nat.mod_lt _ hp, ?_, U, V, ?_, ?_⟩
    · intro hp2; subst p; exact he (by simp)
    · intro h2; exact he (List.mem_cons_of_mem _ h2)
    · intro x hx
      obtain ⟨hxs, hxu, hxv⟩ := (mem_uncovered _ _ _ _ _).mp hx
      obtain ⟨q, hq, hh⟩ := hc x hxs
      rcases List.mem_cons.mp hq with rfl | hq
      · exact (hh.elim hxu hxv).elim
      · exact ⟨q, hq, hh⟩
  · rintro ⟨u, hu, v, hv, he, U, V, hpar, hc⟩
    let A (q : ℕ) := if q = p then u else U q
    let B (q : ℕ) := if q = p then v else V q
    have htail (q : ℕ) (hq : q ∈ ps) : q ≠ p := by intro heq; subst q; exact hnot hq
    refine ⟨A, B, ?_, ?_⟩
    · intro h2
      by_cases hp2 : p = 2
      · subst p; simp [A, B, he rfl]
      · have h2ps : 2 ∈ ps := by simpa [Ne.symm hp2] using h2
        simpa [A, B, Ne.symm hp2] using hpar h2ps
    · intro x hx
      by_cases hxu : x % p = u
      · exact ⟨p, by simp, Or.inl (by simpa [A, Nat.mod_eq_of_lt hu] using hxu)⟩
      by_cases hxv : x % p = v
      · exact ⟨p, by simp, Or.inr (by simpa [B, Nat.mod_eq_of_lt hv] using hxv)⟩
      obtain ⟨q, hq, hh⟩ := hc x ((mem_uncovered _ _ _ _ _).mpr ⟨hx, hxu, hxv⟩)
      exact ⟨q, List.mem_cons_of_mem p hq, by simpa [A, B, htail q hq] using hh⟩

/-- A transparent exhaustive covering search. Every branch is checked in Lean. -/
def coverSearch : List ℕ → List ℕ → Bool
  | [], xs => xs.isEmpty
  | p :: ps, xs => (List.range p).any fun u => (List.range p).any fun v =>
      decide (p ≠ 2 ∨ u = v) && coverSearch ps (uncovered p u v xs)

/-- Soundness and completeness for distinct positive moduli. -/
theorem coverSearch_correct {ps : List ℕ} (hn : ps.Nodup)
    (hp : ∀ p ∈ ps, 0 < p) (xs : List ℕ) :
    coverSearch ps xs = true ↔ NatCoversOn ps xs := by
  induction ps generalizing xs with
  | nil => simp [coverSearch, natCoversOn_nil]
  | cons p ps ih =>
    have hpn := List.nodup_cons.mp hn
    have hpos := hp p (by simp)
    rw [natCoversOn_cons hpos hpn.1]
    simp only [coverSearch, List.any_eq_true, List.mem_range, Bool.and_eq_true,
      decide_eq_true_eq, ih hpn.2 (fun q hq => hp q (List.mem_cons_of_mem p hq))]
    constructor
    · rintro ⟨u, hu, v, hv, he, hc⟩
      exact ⟨u, hu, v, hv, by tauto, hc⟩
    · rintro ⟨u, hu, v, hv, he, hc⟩
      exact ⟨u, hu, v, hv, by tauto, hc⟩

/-- Bridge from natural residues to the manuscript's integer-residue definition. -/
theorem natCoversOn_range_iff {ps : List ℕ} (hps : PrimeSupport ps) (M : ℕ) :
    NatCoversOn ps (List.range M) ↔ ZeroBasedCoverable ps M := by
  constructor
  · rintro ⟨U, V, he, hc⟩
    refine ⟨fun p => U p, fun p => V p, ?_, ?_⟩
    · intro h2; dsimp; exact_mod_cast he h2
    · intro x hx
      obtain ⟨p, hp, hu | hv⟩ := hc x (List.mem_range.mpr hx)
      · exact ⟨p, hp, Or.inl (by dsimp; exact_mod_cast hu)⟩
      · exact ⟨p, hp, Or.inr (by dsimp; exact_mod_cast hv)⟩
  · rintro ⟨u, v, he, hc⟩
    let U (p : ℕ) := (u p % p).toNat
    let V (p : ℕ) := (v p % p).toNat
    have hU (p : ℕ) (hp : p ∈ ps) : (U p : ℤ) % p = u p % p := by
      rw [show (U p : ℤ) = u p % p from residue_toNat _ (hps.2 p hp).pos]
      exact Int.emod_emod _ _
    have hV (p : ℕ) (hp : p ∈ ps) : (V p : ℤ) % p = v p % p := by
      rw [show (V p : ℤ) = v p % p from residue_toNat _ (hps.2 p hp).pos]
      exact Int.emod_emod _ _
    refine ⟨U, V, ?_, ?_⟩
    · intro h2
      exact_mod_cast (hU 2 h2).trans ((he h2).trans (hV 2 h2).symm)
    · intro x hx
      obtain ⟨p, hp, hu | hv⟩ := hc x (List.mem_range.mp hx)
      · exact ⟨p, hp, Or.inl (by exact_mod_cast hu.trans (hU p hp).symm)⟩
      · exact ⟨p, hp, Or.inr (by exact_mod_cast hv.trans (hV p hp).symm)⟩

theorem coverSearch_range_correct {ps : List ℕ} (hps : PrimeSupport ps) (M : ℕ) :
    coverSearch ps (List.range M) = true ↔ Coverable ps M :=
  (coverSearch_correct hps.1 (fun p hp => (hps.2 p hp).pos) _).trans
    ((natCoversOn_range_iff hps M).trans (zeroBasedCoverable_iff ps M))

/-- A rejected exhaustive search is a universal paired upper bound. -/
theorem pairedBound_of_coverSearch_false {ps : List ℕ} (hps : PrimeSupport ps)
    {L : ℕ} (hL : 0 < L) (hc : coverSearch ps (List.range L) = false) :
    PairedBound ps.prod L := by
  apply (pairedBound_iff_not_coverable hps hL).mpr
  intro hh
  have := (coverSearch_range_correct hps L).mpr hh
  simp [hc] at this

/-- Adjacent accepted/rejected lengths certify the exact attained maximum. -/
theorem maxCover_eq_of_coverSearch {ps : List ℕ} (hps : PrimeSupport ps) {M : ℕ}
    (hyes : coverSearch ps (List.range M) = true)
    (hno : coverSearch ps (List.range (M + 1)) = false) : maxCover ps = M := by
  have hlo := coverable_le_maxCover hps ((coverSearch_range_correct hps M).mp hyes)
  have hhi := (pairedExact_maxCover_add_one hps).2 _
    (pairedBound_of_coverSearch_false hps (by omega) hno)
  omega

end TwinJacobsthal
