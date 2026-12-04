import TwinJacobsthal.GoldbachPrimePairs
import Mathlib.Data.List.Prime

namespace TwinJacobsthal

def noncollidingFactors (P N : ℕ) : Finset ℕ :=
  P.primeFactors \ (N/2).primeFactors

/-- A lower bound on support primes outside an already blocked list. -/
def ResidualLower (N : ℕ) (blocked : List ℕ) (b : ℕ) : Prop :=
  ∀ P : ℕ, Squarefree P → goldbachCount P N = 0 →
    b ≤ (noncollidingFactors P N \ blocked.toFinset).card

/-- The actual quotient-factor count used in the definition of J(k). -/
def GoldbachLower (N b : ℕ) : Prop :=
  ∀ P : ℕ, Squarefree P → goldbachCount P N = 0 →
    b ≤ (P / Nat.gcd P (N/2)).primeFactors.card

def factoredRowCheck (N h : ℕ) (qs blocked : List ℕ) : Bool :=
  decide (1 ≤ h) && decide (h ≤ N/2) && decide (Nat.Coprime (h*(N-h)) 6) &&
    (qs.prod == h*(N-h)) && qs.all (fun p => decide (¬ p ∣ N/2 ∧ p ∉ blocked))

/-- A factored interior pair forces an unblocked noncolliding support prime. -/
theorem factoredRow_hit {N h P : ℕ} {qs blocked : List ℕ}
    (hqs : ∀ p ∈ qs, Nat.Prime p)
    (hcheck : factoredRowCheck N h qs blocked = true)
    (hP : Squarefree P) (hzero : goldbachCount P N = 0) :
    ∃ p ∈ qs, p ∈ noncollidingFactors P N \ blocked.toFinset := by
  have hc : 1 ≤ h ∧ h ≤ N/2 ∧ Nat.Coprime (h*(N-h)) 6 ∧
      qs.prod = h*(N-h) ∧ ∀ p ∈ qs, ¬ p ∣ N/2 ∧ p ∉ blocked := by
    simpa [factoredRowCheck, List.all_eq_true, and_assoc] using hcheck
  have hcop : ¬ Nat.Coprime (h*(N-h)) P := by
    intro hp
    have hpos := (goldbachCount_pos_iff P N).mpr
      ⟨h, hc.1, hc.2.1, Nat.coprime_mul_iff_right.mpr ⟨hc.2.2.1, hp⟩⟩
    omega
  obtain ⟨p, hp, hprod, hdP⟩ := Nat.Prime.not_coprime_iff_dvd.mp hcop
  have hmem : p ∈ qs := mem_list_primes_of_dvd_prod hp.prime
    (fun q hq => (hqs q hq).prime) (by rwa [hc.2.2.2.1])
  have hgood := hc.2.2.2.2 p hmem
  refine ⟨p, hmem, ?_⟩
  simp only [noncollidingFactors, Finset.mem_sdiff, List.mem_toFinset]
  exact ⟨⟨(Nat.mem_primeFactors_of_ne_zero hP.ne_zero).mpr ⟨hp, hdP⟩,
    fun hm => hgood.1 ((Nat.mem_primeFactors_of_ne_zero (by omega)).mp hm).2⟩, hgood.2⟩

theorem residualLower_zero (N : ℕ) (blocked : List ℕ) : ResidualLower N blocked 0 :=
  fun _ _ _ => Nat.zero_le _

theorem ResidualLower.mono {N a b : ℕ} {blocked : List ℕ}
    (h : ResidualLower N blocked b) (hab : a ≤ b) : ResidualLower N blocked a :=
  fun P hP hz => hab.trans (h P hP hz)

theorem residualLower_leaf {N h : ℕ} {qs blocked : List ℕ}
    (hqs : ∀ p ∈ qs, Nat.Prime p)
    (hcheck : factoredRowCheck N h qs blocked = true) : ResidualLower N blocked 1 := by
  intro P hP hz
  obtain ⟨p, _, hp⟩ := factoredRow_hit hqs hcheck hP hz
  exact Finset.card_pos.mpr ⟨p, hp⟩

/-- Exhaustive branching on the prime factors of one uncovered pair. -/
theorem residualLower_step {N h b : ℕ} {qs blocked : List ℕ}
    (hqs : ∀ p ∈ qs, Nat.Prime p)
    (hcheck : factoredRowCheck N h qs blocked = true)
    (hnext : ∀ p ∈ qs, ResidualLower N (p :: blocked) b) :
    ResidualLower N blocked (b+1) := by
  intro P hP hz
  obtain ⟨p, hpq, hp⟩ := factoredRow_hit hqs hcheck hP hz
  have hn := hnext p hpq P hP hz
  rw [List.toFinset_cons, Finset.sdiff_insert] at hn
  have hc := Finset.card_erase_add_one hp
  omega

/-- Canonical pairs force distinct support primes within the supplied block. -/
theorem forced_pairs_card {N P : ℕ} (hs blocked : List ℕ)
    (heven : N % 2 = 0) (hN : 2 ≤ N) (hP : Squarefree P)
    (hnd : hs.Nodup) (hpairs : ∀ h ∈ hs, CanonicalPrimePair N h)
    (hblock : ∀ h ∈ hs, h ∈ blocked ∧ N-h ∈ blocked)
    (hzero : goldbachCount P N = 0) :
    hs.length ≤ (noncollidingFactors P N ∩ blocked.toFinset).card := by
  classical
  have hit (h : hs.toFinset) := canonicalPrimePair_hit heven
    (hpairs h (List.mem_toFinset.mp h.property)) hzero
  choose p hprime hdP hnoncoll hside using hit
  let f : hs.toFinset → {p // p ∈ noncollidingFactors P N ∩ blocked.toFinset} := fun h =>
    ⟨p h, Finset.mem_inter.mpr
      ⟨Finset.mem_sdiff.mpr
        ⟨(Nat.mem_primeFactors_of_ne_zero hP.ne_zero).mpr ⟨hprime h, hdP h⟩,
         fun hm => hnoncoll h ((Nat.mem_primeFactors_of_ne_zero (by omega)).mp hm).2⟩,
       List.mem_toFinset.mpr (by
         rcases hside h with hl | hr
         · rw [hl]; exact (hblock h (List.mem_toFinset.mp h.property)).1
         · rw [hr]; exact (hblock h (List.mem_toFinset.mp h.property)).2)⟩⟩
  have hinj : Function.Injective f := by
    intro a b hab
    have heq : p a = p b := congrArg Subtype.val hab
    have ha := (hpairs a (List.mem_toFinset.mp a.property)).2.1
    have hb := (hpairs b (List.mem_toFinset.mp b.property)).2.1
    apply Subtype.ext
    rcases hside a with hla | hra <;> rcases hside b with hlb | hrb <;> omega
  have hc := Finset.card_le_card_of_injective hinj
  simpa only [List.toFinset_card_of_nodup hnd] using hc

theorem goldbachLower_of_forced_residual {N b lower : ℕ} (hs blocked : List ℕ)
    (heven : N % 2 = 0) (hN : 2 ≤ N)
    (hnd : hs.Nodup) (hpairs : ∀ h ∈ hs, CanonicalPrimePair N h)
    (hblock : ∀ h ∈ hs, h ∈ blocked ∧ N-h ∈ blocked)
    (hres : ResidualLower N blocked b) (hlower : lower ≤ hs.length+b) :
    GoldbachLower N lower := by
  intro P hP hz
  have hf := forced_pairs_card hs blocked heven hN hP hnd hpairs hblock hz
  have hr := hres P hP hz
  have hc := Finset.card_inter_add_card_sdiff (noncollidingFactors P N) blocked.toFinset
  rw [Nat.primeFactors_div_gcd hP (by omega)]
  change lower ≤ (noncollidingFactors P N).card
  omega

theorem GoldbachLower.not_admissible {N b k : ℕ} (h : GoldbachLower N b)
    (hk : k < b) : ¬ GoldbachAdmissible k N := by
  rintro ⟨_, _, P, hP, _, hkP, hz⟩
  have := h P hP hz
  omega

end TwinJacobsthal
