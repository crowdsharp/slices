import TwinJacobsthal.AffineSieve

/-! Exact factor-two and factor-three condensation. The base support is odd,
and the inserted prime is absent. For a prime at least five only the general
upper bound is asserted; exact stretching uses the special primes 2 and 3. -/
namespace TwinJacobsthal

theorem PrimeSupport.cons_prime {ps : List ℕ} (h : PrimeSupport ps)
    {d : ℕ} (hd : d.Prime) (hnot : d ∉ ps) : PrimeSupport (d :: ps) := by
  refine ⟨List.nodup_cons.mpr ⟨hnot, h.1⟩, ?_⟩
  intro p hp
  rcases List.mem_cons.mp hp with rfl | hp
  · exact hd
  · exact h.2 p hp

/-- Sifting on any surviving class modulo d stretches the old upper bound by d. -/
theorem pairedBound_insert_prime {ps : List ℕ} (hps : PrimeSupport ps)
    (hodd : 2 ∉ ps) {d L : ℕ} (hd : d.Prime) (hnot : d ∉ ps)
    (hb : PairedBound ps.prod L) : PairedBound (d :: ps).prod (d * L) := by
  apply pairedBound_of_residueBound (hps.cons_prime hd hnot) (Nat.mul_pos hd.pos hb.1)
  intro u v he a
  obtain ⟨c, hcd, hcu, hcv⟩ := exists_avoiding_residue hd (u d) (v d) (by
    intro hd2; subst d; exact he (by simp))
  have hdp : ∀ p ∈ ps, Nat.Coprime d p := by
    intro p hp
    exact (Nat.coprime_primes hd (hps.2 p hp)).mpr (by
      intro h; apply hnot; simpa [← h] using hp)
  let U (p : ℕ) := Nat.gcdA d p * (u p - c)
  let V (p : ℕ) := Nat.gcdA d p * (v p - c)
  have hcond : IntervalBound (fun x => ¬ ResidueHit ps U V x) L :=
    residueBound_of_pairedBound hps hb U V (fun hh => (hodd hh).elim)
  obtain ⟨q, hq, hqL, k, hk, hgood⟩ := intervalBound_stretch hd.pos (c : ℤ) hcond a
  refine ⟨q, hq, hqL, ?_⟩
  intro hbad
  rw [hk] at hbad
  obtain ⟨p, hp, hu | hv⟩ := hbad
  · rcases List.mem_cons.mp hp with rfl | hp
    · have hcmod : (c : ℤ) % p = c := by exact_mod_cast Nat.mod_eq_of_lt hcd
      rw [Int.add_mul_emod_self_left, hcmod] at hu
      exact hcu hu
    · apply hgood
      exact (residueHit_affine ps u v d c k hdp).mp ⟨p, hp, Or.inl hu⟩
  · rcases List.mem_cons.mp hp with rfl | hp
    · have hcmod : (c : ℤ) % p = c := by exact_mod_cast Nat.mod_eq_of_lt hcd
      rw [Int.add_mul_emod_self_left, hcmod] at hv
      exact hcv hv
    · apply hgood
      exact (residueHit_affine ps u v d c k hdp).mp ⟨p, hp, Or.inr hv⟩

/-- A covered run of M positions expands to d*M+d-1 positions for d=2 or 3. -/
theorem Coverable.expand_two_or_three {ps : List ℕ} {M d : ℕ}
    (hc : Coverable ps M) (hodd : 2 ∉ ps) (hnot : d ∉ ps) (hd : d = 2 ∨ d = 3) :
    Coverable (d :: ps) (d * M + d - 1) := by
  obtain ⟨u, v, _, hc⟩ := hc
  let U (p : ℕ) : ℤ := if p = d then 1 else d * u p
  let V (p : ℕ) : ℤ := if p = d then (d - 1 : ℕ) else d * v p
  have hdpos : 0 < d := by rcases hd with rfl | rfl <;> decide
  have hd1 : 1 < d := by rcases hd with rfl | rfl <;> decide
  refine ⟨U, V, ?_, ?_⟩
  · intro h2
    have hd2 : d = 2 := by
      rcases List.mem_cons.mp h2 with hh | hh
      · exact hh.symm
      · exact (hodd hh).elim
    simp [U, V, hd2]
  · intro q hq hqM
    by_cases hzero : q % d = 0
    · let k := q / d
      have heq : d * k = q := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hzero)
      have hk : 1 ≤ k := by nlinarith
      have hkM : k ≤ M := by
        have : d * M + d - 1 < d * (M + 1) := by
          rw [Nat.mul_add, Nat.mul_one]
          omega
        nlinarith
      obtain ⟨p, hp, hu | hv⟩ := hc k hk hkM
      · have hpd : p ≠ d := by intro hh; subst p; exact hnot hp
        refine ⟨p, List.mem_cons_of_mem d hp, Or.inl ?_⟩
        have heq' : (q : ℤ) = (d : ℤ) * k := by exact_mod_cast heq.symm
        rw [heq']
        simpa only [U, if_neg hpd] using
          (show Int.ModEq (p : ℤ) (k : ℤ) (u p) from hu).mul_left d
      · have hpd : p ≠ d := by intro hh; subst p; exact hnot hp
        refine ⟨p, List.mem_cons_of_mem d hp, Or.inr ?_⟩
        have heq' : (q : ℤ) = (d : ℤ) * k := by exact_mod_cast heq.symm
        rw [heq']
        simpa only [V, if_neg hpd] using
          (show Int.ModEq (p : ℤ) (k : ℤ) (v p) from hv).mul_left d
    · have hclass : q % d = 1 ∨ q % d = d - 1 := by
        have := Nat.mod_lt q hdpos
        rcases hd with rfl | rfl <;> omega
      refine ⟨d, by simp, ?_⟩
      rcases hclass with hu | hv
      · left
        simp only [U, if_pos rfl]
        exact_mod_cast hu.trans (Nat.mod_eq_of_lt hd1).symm
      · right
        simp only [V, if_pos rfl]
        exact_mod_cast hv.trans (Nat.mod_eq_of_lt (by omega : d - 1 < d)).symm

/-- The exact maximal-run condensation for an inserted 2 or 3. -/
theorem maxCover_insert_two_or_three {ps : List ℕ} (hps : PrimeSupport ps)
    (hodd : 2 ∉ ps) {d : ℕ} (hnot : d ∉ ps) (hd : d = 2 ∨ d = 3) :
    maxCover (d :: ps) + 1 = d * (maxCover ps + 1) := by
  have hdp : d.Prime := by rcases hd with rfl | rfl <;> decide
  have hnew := hps.cons_prime hdp hnot
  have hb := pairedBound_insert_prime hps hodd hdp hnot (pairedExact_maxCover_add_one hps).1
  have hupper := (pairedExact_maxCover_add_one hnew).2 _ hb
  have hlower := coverable_le_maxCover hnew
    (Coverable.expand_two_or_three (ps := ps) maxCover_coverable hodd hnot hd)
  have hdpos := hdp.pos
  rw [Nat.mul_add, Nat.mul_one] at hupper ⊢
  omega

/-- j₂(dQ)=d*j₂(Q), for the exact condensation primes d=2 or 3. -/
theorem pairedJacobsthal_insert_two_or_three {ps : List ℕ} (hps : PrimeSupport ps)
    (hodd : 2 ∉ ps) {d : ℕ} (hnot : d ∉ ps) (hd : d = 2 ∨ d = 3) :
    pairedJacobsthal (d * ps.prod) = d * pairedJacobsthal ps.prod := by
  have hdp : d.Prime := by rcases hd with rfl | rfl <;> decide
  rw [← List.prod_cons, pairedJacobsthal_eq_maxCover_add_one (hps.cons_prime hdp hnot),
    pairedJacobsthal_eq_maxCover_add_one hps]
  exact maxCover_insert_two_or_three hps hodd hnot hd

/-- Proposition 2.1(2), valid also for the empty odd-prime support. -/
theorem pairedJacobsthal_twice_odd {ps : List ℕ} (hps : PrimeSupport ps) (hodd : 2 ∉ ps) :
    pairedJacobsthal (2 * ps.prod) = 2 * (maxCover ps + 1) := by
  rw [pairedJacobsthal_insert_two_or_three hps hodd hodd (Or.inl rfl),
    pairedJacobsthal_eq_maxCover_add_one hps]

/-- Proposition 2.1(3), modulo-three condensation. -/
theorem pairedJacobsthal_three {ps : List ℕ} (hps : PrimeSupport ps)
    (h2 : 2 ∉ ps) (h3 : 3 ∉ ps) :
    pairedJacobsthal (3 * ps.prod) = 3 * (maxCover ps + 1) := by
  rw [pairedJacobsthal_insert_two_or_three hps h2 h3 (Or.inr rfl),
    pairedJacobsthal_eq_maxCover_add_one hps]

/-- Proposition 2.1(3), modulo-six condensation. -/
theorem pairedJacobsthal_six {ps : List ℕ} (hps : PrimeSupport ps)
    (h2 : 2 ∉ ps) (h3 : 3 ∉ ps) :
    pairedJacobsthal (6 * ps.prod) = 6 * (maxCover ps + 1) := by
  have h3ps := hps.cons_prime Nat.prime_three h3
  have h2ps : 2 ∉ 3 :: ps := by simp [h2]
  have htwice := pairedJacobsthal_insert_two_or_three h3ps h2ps h2ps (Or.inl rfl)
  simp only [List.prod_cons] at htwice
  have hthree := pairedJacobsthal_three hps h2 h3
  rw [show 6 * ps.prod = 2 * (3 * ps.prod) by omega, htwice, hthree]
  omega

end TwinJacobsthal
