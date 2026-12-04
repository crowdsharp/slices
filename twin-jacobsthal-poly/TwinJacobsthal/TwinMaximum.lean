import TwinJacobsthal.TwinChords

/-! The attained twin-specific covering maximum and its exact relation to the
twin Jacobsthal function. The two residues have fixed inverse-three spacing. -/
namespace TwinJacobsthal

/-- CRT realizes every collection of coupled chords by one common translation. -/
theorem twinCoverable_iff_obstruction {ps : List ℕ} (hps : PrimeSupport ps)
    (h2 : 2 ∉ ps) (h3 : 3 ∉ ps) (M : ℕ) :
    TwinCoverable ps M ↔
      ∃ a : ℤ, ∀ q : ℕ, 1 ≤ q → q ≤ M → ¬ CondensedTwinGood ps.prod (a + q) := by
  constructor
  · rintro ⟨c, hc⟩
    let u (p : ℕ) : ℤ := c p + Nat.gcdA 6 p
    obtain ⟨a, b, hab, ha, hb⟩ := paired_crt_lift_all hps u u (fun _ => rfl)
    have hphase (p : ℕ) (hp : p ∈ ps) :
        Int.ModEq (p : ℤ) (-Nat.gcdA 6 p - a) (c p) := by
      have hh := (show Int.ModEq (p : ℤ) (-a) (c p + Nat.gcdA 6 p) from ha p hp).sub_right
        (Nat.gcdA 6 p)
      convert hh using 1 <;> ring
    refine ⟨a, ?_⟩
    intro q hq hqM
    apply (translated_twin_roots hps h2 h3 a q).mpr
    obtain ⟨p, hp, hu | hv⟩ := hc q hq hqM
    · exact ⟨p, hp, Or.inl (hu.trans (hphase p hp).symm)⟩
    · exact ⟨p, hp, Or.inr (hv.trans ((hphase p hp).add_right (Nat.gcdA 3 p)).symm)⟩
  · rintro ⟨a, ha⟩
    refine ⟨fun p => -Nat.gcdA 6 p - a, ?_⟩
    intro q hq hqM
    exact (translated_twin_roots hps h2 h3 a q).mp (ha q hq hqM)

/-- Exact duality between universal twin bounds and coupled coverings. -/
theorem condensedTwinBound_iff_not_twinCoverable {ps : List ℕ} (hps : PrimeSupport ps)
    (h2 : 2 ∉ ps) (h3 : 3 ∉ ps) (L : ℕ) :
    IntervalBound (CondensedTwinGood ps.prod) L ↔ ¬ TwinCoverable ps L := by
  rw [twinCoverable_iff_obstruction hps h2 h3]
  unfold IntervalBound
  classical
  aesop

theorem twinCoverable_zero (ps : List ℕ) : TwinCoverable ps 0 := by
  refine ⟨fun _ => 0, ?_⟩
  intro q hq hq0
  omega

theorem TwinCoverable.mono {ps : List ℕ} {M K : ℕ} (h : TwinCoverable ps M)
    (hKM : K ≤ M) : TwinCoverable ps K := by
  obtain ⟨c, hc⟩ := h
  exact ⟨c, fun q hq hqK => hc q hq (hqK.trans hKM)⟩

/-- A coupled covering is a special case of a two-residue covering. -/
theorem TwinCoverable.toCoverable {ps : List ℕ} (h2 : 2 ∉ ps) {M : ℕ}
    (h : TwinCoverable ps M) : Coverable ps M := by
  obtain ⟨c, hc⟩ := h
  exact ⟨c, fun p => c p + Nat.gcdA 3 p, fun hp => (h2 hp).elim, hc⟩

theorem TwinCoverable.lt_period {ps : List ℕ} (hps : PrimeSupport ps)
    (h2 : 2 ∉ ps) {M : ℕ} (h : TwinCoverable ps M) : M < ps.prod :=
  (h.toCoverable h2).lt_period hps

/-- An attained maximum for the twin-specific coupled residue family. -/
noncomputable def maxTwinCover (ps : List ℕ) : ℕ :=
  @Nat.findGreatest (TwinCoverable ps) (Classical.decPred _) ps.prod

theorem maxTwinCover_coverable {ps : List ℕ} : TwinCoverable ps (maxTwinCover ps) := by
  classical
  exact Nat.findGreatest_spec (Nat.zero_le _) (twinCoverable_zero ps)

theorem twinCoverable_le_maxTwinCover {ps : List ℕ} (hps : PrimeSupport ps)
    (h2 : 2 ∉ ps) {M : ℕ} (hc : TwinCoverable ps M) : M ≤ maxTwinCover ps := by
  classical
  exact Nat.le_findGreatest (Nat.le_of_lt (hc.lt_period hps h2)) hc

/-- The condensed twin interval length is exactly one beyond the maximum. -/
theorem condensedTwinExact_maxTwinCover_add_one {ps : List ℕ} (hps : PrimeSupport ps)
    (h2 : 2 ∉ ps) (h3 : 3 ∉ ps) :
    IntervalExact (CondensedTwinGood ps.prod) (maxTwinCover ps + 1) := by
  have hb : IntervalBound (CondensedTwinGood ps.prod) (maxTwinCover ps + 1) := by
    apply (condensedTwinBound_iff_not_twinCoverable hps h2 h3 _).mpr
    intro hc
    have := twinCoverable_le_maxTwinCover hps h2 hc
    omega
  refine ⟨hb, ?_⟩
  intro L hL
  by_contra hn
  have hc : TwinCoverable ps L := maxTwinCover_coverable.mono (by omega)
  exact (condensedTwinBound_iff_not_twinCoverable hps h2 h3 L).mp hL hc

theorem condensedTwinLength_eq_maxTwinCover_add_one {ps : List ℕ} (hps : PrimeSupport ps)
    (h2 : 2 ∉ ps) (h3 : 3 ∉ ps) :
    condensedTwinLength ps.prod = maxTwinCover ps + 1 :=
  intervalExact_unique (intervalLength_exact (condensedTwin_exists hps h2 h3))
    (condensedTwinExact_maxTwinCover_add_one hps h2 h3)

/-- Proposition 2.1(3), with the actual attained coupled-covering maximum. -/
theorem twinJacobsthal_six_maxTwinCover {ps : List ℕ} (hps : PrimeSupport ps)
    (h2 : 2 ∉ ps) (h3 : 3 ∉ ps) :
    twinJacobsthal (6 * ps.prod) = 6 * (maxTwinCover ps + 1) := by
  rw [twinJacobsthal_six hps h2 h3, condensedTwinLength_eq_maxTwinCover_add_one hps h2 h3]

theorem maxTwinCover_le_maxCover {ps : List ℕ} (hps : PrimeSupport ps)
    (h2 : 2 ∉ ps) : maxTwinCover ps ≤ maxCover ps :=
  coverable_le_maxCover hps (maxTwinCover_coverable.toCoverable h2)

end TwinJacobsthal
