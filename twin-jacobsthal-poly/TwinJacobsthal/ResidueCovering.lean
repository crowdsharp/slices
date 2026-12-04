import TwinJacobsthal.CRT
import TwinJacobsthal.PrimeSupport
import TwinJacobsthal.Periodicity

/-! Proposition 2.1(1): residue coverings and paired obstructions.
Residues are represented by two labelled classes, which may coincide.
The prime 2 is restricted to one class. -/
namespace TwinJacobsthal

/-- At most two forbidden classes at each listed prime. -/
def ResidueHit (ps : List ℕ) (u v : ℕ → ℤ) (x : ℤ) : Prop :=
  ∃ p ∈ ps, x % p = u p % p ∨ x % p = v p % p

/-- One class at 2; elsewhere the two labelled classes may be arbitrary. -/
def ParityCompatible (ps : List ℕ) (u v : ℕ → ℤ) : Prop :=
  2 ∈ ps → u 2 % 2 = v 2 % 2

/-- The positions 1,...,M have an admissible residue covering. -/
def Coverable (ps : List ℕ) (M : ℕ) : Prop :=
  ∃ u v : ℕ → ℤ, ParityCompatible ps u v ∧
    ∀ q : ℕ, 1 ≤ q → q ≤ M → ResidueHit ps u v q

/-- A paired progression with no good entry at the first M positions. -/
def PairedObstruction (m M : ℕ) : Prop :=
  ∃ a b : ℤ, a % 2 = b % 2 ∧
    ∀ q : ℕ, 1 ≤ q → q ≤ M → ¬ PairGood m (a + q) (b + q)

theorem PrimeSupport.pairwise_coprime {ps : List ℕ} (h : PrimeSupport ps) :
    ps.Pairwise Nat.Coprime := by
  apply h.1.pairwise_of_forall_ne
  intro p hp q hq hpq
  exact (Nat.coprime_primes (h.2 p hp) (h.2 q hq)).mpr hpq

theorem PrimeSupport.with_two {ps : List ℕ} (h : PrimeSupport ps) (h2 : 2 ∉ ps) :
    PrimeSupport (2 :: ps) := by
  refine ⟨List.nodup_cons.mpr ⟨h2, h.1⟩, ?_⟩
  intro p hp
  rcases List.mem_cons.mp hp with rfl | hp
  · exact Nat.prime_two
  · exact h.2 p hp

/-- Coprimality to a product of primes is exactly avoidance of each prime. -/
theorem gcd_primeProduct_eq_one_iff {ps : List ℕ} (h : PrimeSupport ps) (x : ℤ) :
    Int.gcd x ps.prod = 1 ↔ ∀ p ∈ ps, ¬ (p : ℤ) ∣ x := by
  change Nat.Coprime x.natAbs ps.prod ↔ _
  rw [Nat.coprime_list_prod_right_iff]
  apply forall_congr'
  intro p
  apply forall_congr'
  intro hp
  rw [Nat.coprime_comm, (h.2 p hp).coprime_iff_not_dvd, Int.natCast_dvd]

/-- The forbidden translation class is the negative of the starting value. -/
theorem add_dvd_iff_neg_residue (p : ℕ) (a x : ℤ) :
    (p : ℤ) ∣ a + x ↔ x % p = (-a) % p := by
  rw [Int.dvd_iff_emod_eq_zero]
  have heq := (Int.emod_add_cancel_left (m := x) (k := -a) (i := a) (n := (p : ℤ)))
  simpa only [add_neg_cancel, Int.zero_emod] using heq

/-- Every bad paired position is hit by one of the two forbidden classes. -/
theorem not_pairGood_iff_residueHit {ps : List ℕ} (h : PrimeSupport ps)
    (a b x : ℤ) :
    ¬ PairGood ps.prod (a + x) (b + x) ↔
      ResidueHit ps (fun _ => -a) (fun _ => -b) x := by
  classical
  simp only [PairGood, gcd_primeProduct_eq_one_iff h, ResidueHit]
  simp only [add_dvd_iff_neg_residue]
  constructor
  · intro hn
    by_contra he
    apply hn
    constructor
    · intro p hp hx
      exact he ⟨p, hp, Or.inl hx⟩
    · intro p hp hx
      exact he ⟨p, hp, Or.inr hx⟩
  · rintro ⟨p, hp, hx | hx⟩ ⟨ha, hb⟩
    · exact ha p hp hx
    · exact hb p hp hx

/-- CRT lifting of arbitrary integer residue representatives, including an
extra parity constraint when 2 is absent from the modulus. -/
theorem paired_crt_lift_all {ps : List ℕ} (h : PrimeSupport ps)
    (u v : ℕ → ℤ) (hp : ParityCompatible ps u v) :
    ∃ a b : ℤ, a % 2 = b % 2 ∧
      (∀ p ∈ ps, (-a) % p = u p % p) ∧
      (∀ p ∈ ps, (-b) % p = v p % p) := by
  have lift (qs : List ℕ) (hq : PrimeSupport qs) (h2 : 2 ∈ qs)
      (u v : ℕ → ℤ) (he : u 2 % 2 = v 2 % 2) :
      ∃ a b : ℤ, a % 2 = b % 2 ∧
        (∀ p ∈ qs, (-a) % p = u p % p) ∧
        (∀ p ∈ qs, (-b) % p = v p % p) := by
    let U (p : ℕ) := (u p % p).toNat
    let V (p : ℕ) := (v p % p).toNat
    have hU (p : ℕ) (hp : p ∈ qs) : (U p : ℤ) % p = u p % p := by
      rw [show (U p : ℤ) = u p % p from residue_toNat _ (hq.2 p hp).pos]
      exact Int.emod_emod _ _
    have hV (p : ℕ) (hp : p ∈ qs) : (V p : ℤ) % p = v p % p := by
      rw [show (V p : ℤ) = v p % p from residue_toNat _ (hq.2 p hp).pos]
      exact Int.emod_emod _ _
    have hUV : U 2 % 2 = V 2 % 2 := by
      exact_mod_cast (hU 2 h2).trans (he.trans (hV 2 h2).symm)
    obtain ⟨a, b, hab, ha, hb⟩ := paired_crt_lift qs hq.pairwise_coprime h2 U V hUV
    exact ⟨a, b, hab, fun p hp => (ha p hp).trans (hU p hp),
      fun p hp => (hb p hp).trans (hV p hp)⟩
  by_cases h2 : 2 ∈ ps
  · exact lift ps h h2 u v (hp h2)
  · let U (p : ℕ) : ℤ := if p = 2 then 0 else u p
    let V (p : ℕ) : ℤ := if p = 2 then 0 else v p
    obtain ⟨a, b, hab, ha, hb⟩ := lift (2 :: ps) (h.with_two h2)
      (by simp) U V (by simp [U, V])
    refine ⟨a, b, hab, ?_, ?_⟩
    · intro p hp
      have hn : p ≠ 2 := by intro he; subst p; exact h2 hp
      simpa [U, hn] using ha p (List.mem_cons_of_mem 2 hp)
    · intro p hp
      have hn : p ≠ 2 := by intro he; subst p; exact h2 hp
      simpa [V, hn] using hb p (List.mem_cons_of_mem 2 hp)

/-- Exact CRT equivalence, for every finite interval length (including zero). -/
theorem coverable_iff_pairedObstruction {ps : List ℕ} (h : PrimeSupport ps) (M : ℕ) :
    Coverable ps M ↔ PairedObstruction ps.prod M := by
  constructor
  · rintro ⟨u, v, hp, hc⟩
    obtain ⟨a, b, hab, ha, hb⟩ := paired_crt_lift_all h u v hp
    refine ⟨a, b, hab, ?_⟩
    intro q hq hqM
    apply (not_pairGood_iff_residueHit h a b q).mpr
    obtain ⟨p, hp, hu | hv⟩ := hc q hq hqM
    · exact ⟨p, hp, Or.inl (hu.trans (ha p hp).symm)⟩
    · exact ⟨p, hp, Or.inr (hv.trans (hb p hp).symm)⟩
  · rintro ⟨a, b, hab, hc⟩
    refine ⟨fun _ => -a, fun _ => -b, ?_, ?_⟩
    · intro _; dsimp; omega
    · intro q hq hqM
      exact (not_pairGood_iff_residueHit h a b q).mp (hc q hq hqM)

/-- A positive universal bound is precisely a length which cannot be covered. -/
theorem pairedBound_iff_not_coverable {ps : List ℕ} (h : PrimeSupport ps)
    {L : ℕ} (hL : 0 < L) : PairedBound ps.prod L ↔ ¬ Coverable ps L := by
  rw [coverable_iff_pairedObstruction h]
  unfold PairedBound PairedObstruction
  classical
  aesop

end TwinJacobsthal
