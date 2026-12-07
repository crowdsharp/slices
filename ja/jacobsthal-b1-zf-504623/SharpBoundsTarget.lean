import Mathlib

namespace SharpBounds

/-- Airtight Mathlib-bound spec: explicit zero-free `B = 171` regime-1 Jacobsthal threshold `U_ZF1`
    (Batch 1 V2.50: `504,623`): for all primorials `P_r` (`1 ≤ r ≤ 171`), every block of length
    `⌊U_ZF1⌋` contains an integer coprime to `P_r`. -/
def JacobsthalB1Zf504623Bound (UZF1 : ℝ) : Prop :=
  0 < UZF1 ∧
  ∀ r : ℕ, 1 ≤ r → r ≤ 171 →
    let primorial : ℕ := ∏ i ∈ Finset.range r, Nat.nth Nat.Prime i
    ∀ a : ℕ, ∃ k : ℕ, 1 ≤ k ∧ (k : ℝ) ≤ UZF1 ∧ Nat.Coprime (a + k) primorial

end SharpBounds








namespace JacobsthalFormal

/-- Actual coprime integers in an arbitrary integer interval `(a,b]`. -/
def survivors (m : ℕ) (a b : ℤ) : Finset ℤ :=
  (Finset.Ioc a b).filter fun z => Nat.Coprime z.natAbs m

def intervalCount (m : ℕ) (a b : ℤ) : ℕ := (survivors m a b).card

/-- Multiplication by a positive integer coprime to `D` bijects the smaller
    interval with the `D`-coprime multiples in the original interval. -/
theorem multiples_image (p D : ℕ) (hp : 0 < p) (hcop : Nat.Coprime p D) (a b : ℤ) :
    (survivors D (a / p) (b / p)).image (fun k : ℤ => k * p) =
      (survivors D a b).filter (fun z => (p : ℤ) ∣ z) := by
  have hpz : (0 : ℤ) < p := by exact_mod_cast hp
  ext z
  simp only [Finset.mem_image, survivors, Finset.mem_filter, Finset.mem_Ioc]
  constructor
  · rintro ⟨k, ⟨⟨ha, hb⟩, hk⟩, rfl⟩
    refine ⟨⟨⟨(Int.ediv_lt_iff_lt_mul hpz).mp ha,
      (Int.le_ediv_iff_mul_le hpz).mp hb⟩, ?_⟩, dvd_mul_left _ _⟩
    simpa only [Int.natAbs_mul, Int.natAbs_natCast] using (Nat.coprime_mul_iff_left.mpr ⟨hk, hcop⟩)
  · rintro ⟨⟨⟨ha, hb⟩, hz⟩, hd⟩
    obtain ⟨k, rfl⟩ := hd
    refine ⟨k, ⟨⟨?_, ?_⟩, ?_⟩, mul_comm _ _⟩
    · apply (Int.ediv_lt_iff_lt_mul hpz).mpr
      simpa only [mul_comm] using ha
    · apply (Int.le_ediv_iff_mul_le hpz).mpr
      simpa only [mul_comm] using hb
    · simp only [Int.natAbs_mul, Int.natAbs_natCast, Nat.coprime_mul_iff_left] at hz
      exact hz.2

/-- Full deletion identity, not a finite-input test. It holds for negative,
    zero and positive endpoints and also for empty intervals. -/
theorem prime_deletion_identity (p D : ℕ) (hp : Nat.Prime p)
    (hcop : Nat.Coprime p D) (a b : ℤ) :
    intervalCount (p * D) a b + intervalCount D (a / p) (b / p) =
      intervalCount D a b := by
  have hmul := multiples_image p D hp.pos hcop a b
  have hcard : ((survivors D a b).filter (fun z => (p : ℤ) ∣ z)).card =
      intervalCount D (a / p) (b / p) := by
    rw [← hmul, Finset.card_image_of_injective]
    · rfl
    · intro x y hxy
      exact mul_right_cancel₀ (by exact_mod_cast hp.ne_zero) hxy
  have hother : (survivors D a b).filter (fun z => ¬ (p : ℤ) ∣ z) =
      survivors (p * D) a b := by
    ext z
    simp only [survivors, Finset.mem_filter, Finset.mem_Ioc,
      Nat.coprime_mul_iff_right, Int.natCast_dvd]
    have he : Nat.Coprime z.natAbs p ↔ ¬ p ∣ z.natAbs :=
      Nat.coprime_comm.trans hp.coprime_iff_not_dvd
    rw [he]
    tauto
  have h := Finset.card_filter_add_card_filter_not
    (s := survivors D a b) (fun z => (p : ℤ) ∣ z)
  rw [hcard, hother] at h
  simpa only [intervalCount, Nat.add_comm] using h

/-- The subtraction formulation in Lemma 2.2(4) of the paper. -/
theorem prime_deletion_sub (p D : ℕ) (hp : Nat.Prime p)
    (hcop : Nat.Coprime p D) (a b : ℤ) :
    intervalCount (p * D) a b = intervalCount D a b -
      intervalCount D (a / p) (b / p) := by
  have h := prime_deletion_identity p D hp hcop a b
  omega

end JacobsthalFormal

namespace JacobsthalLean

/-- Euclidean-floor integer coprimality check `gcd(|x|, m) == 1`. -/
def intCoprime (x : Int) (m : Nat) : Bool :=
  Nat.gcd x.natAbs m == 1

/-- Exact count of integers in `(a, a + n]` coprime to `Q`:
    `C_Q(a, n) = |{ m in (a, a + n] : gcd(m, Q) = 1 }|`. -/
def coprimeCountAux (Q : Nat) (a : Int) (k acc : Nat) : Nat :=
  match k with
  | 0 => acc
  | k' + 1 =>
    let m : Int := a + Int.ofNat (k' + 1)
    let hit := if intCoprime m Q then 1 else 0
    coprimeCountAux Q a k' (acc + hit)

def coprimeCount (Q : Nat) (a : Int) (n : Nat) : Nat :=
  coprimeCountAux Q a n 0

/-- `IsJacobsthalBound m G` holds iff every block `(A, A + G]` of `G` consecutive
    integers contains at least one integer coprime to `m`, so `j(m) <= G`. -/
def IsJacobsthalBound (m G : Nat) : Prop :=
  1 <= G ∧ ∀ A : Int, 1 <= coprimeCount m A G


end JacobsthalLean



namespace JacobsthalLean

theorem coprimeCountAux_acc (Q : Nat) (a : Int) (n acc : Nat) :
    coprimeCountAux Q a n acc = coprimeCountAux Q a n 0 + acc := by
  induction n generalizing acc with
  | zero => simp [coprimeCountAux]
  | succ n ih =>
    simp only [coprimeCountAux]
    rw [ih, ih (0 + (if intCoprime (a + Int.ofNat (n + 1)) Q then 1 else 0))]
    omega

theorem coprimeCount_zero (Q : Nat) (a : Int) : coprimeCount Q a 0 = 0 := rfl

theorem coprimeCount_succ (Q : Nat) (a : Int) (n : Nat) :
    coprimeCount Q a (n + 1) = coprimeCount Q a n +
      (if intCoprime (a + Int.ofNat (n + 1)) Q then 1 else 0) := by
  simp only [coprimeCount, coprimeCountAux]
  simpa only [Nat.zero_add] using coprimeCountAux_acc Q a n (if intCoprime (a + Int.ofNat (n + 1)) Q then 1 else 0)

theorem coprimeCount_le_length (Q : Nat) (a : Int) (n : Nat) :
    coprimeCount Q a n ≤ n := by
  induction n with
  | zero => simp [coprimeCount_zero]
  | succ n ih =>
    rw [coprimeCount_succ]
    split <;> omega

theorem coprimeCount_length_mono (Q : Nat) (a : Int) {m n : Nat} (h : m ≤ n) :
    coprimeCount Q a m ≤ coprimeCount Q a n := by
  induction n with
  | zero =>
    have hm : m = 0 := by omega
    subst m
    exact Nat.le_refl _
  | succ n ih =>
    by_cases heq : m = n + 1
    · subst m; exact Nat.le_refl _
    · have hm : m ≤ n := by omega
      have hh := ih hm
      rw [coprimeCount_succ]
      omega

theorem intCoprime_of_dvd {D Q : Nat} (h : D ∣ Q) {a : Int}
    (ha : intCoprime a Q = true) : intCoprime a D = true := by
  simp only [intCoprime, beq_iff_eq] at *
  have hd := Nat.gcd_dvd_gcd_of_dvd_right a.natAbs h
  rw [ha] at hd
  exact Nat.eq_one_of_dvd_one hd

theorem coprimeCount_divisor_mono {D Q : Nat} (h : D ∣ Q) (a : Int) (n : Nat) :
    coprimeCount Q a n ≤ coprimeCount D a n := by
  induction n with
  | zero => simp [coprimeCount_zero]
  | succ n ih =>
    rw [coprimeCount_succ, coprimeCount_succ]
    cases hc : intCoprime (a + Int.ofNat (n + 1)) Q with
    | false => simp only [hc, Bool.false_eq_true, ite_false, Nat.add_zero]; omega
    | true =>
      have hd := intCoprime_of_dvd h hc
      simp only [hc, hd, ite_true]
      omega

theorem IsJacobsthalBound.length_mono {m G G' : Nat}
    (h : IsJacobsthalBound m G) (hG : G ≤ G') : IsJacobsthalBound m G' := by
  constructor
  · have hp := h.1
    omega
  · intro a
    exact Nat.le_trans (h.2 a) (coprimeCount_length_mono m a hG)

theorem IsJacobsthalBound.of_dvd {D Q G : Nat}
    (h : D ∣ Q) (hQ : IsJacobsthalBound Q G) : IsJacobsthalBound D G := by
  exact ⟨hQ.1, fun a => Nat.le_trans (hQ.2 a) (coprimeCount_divisor_mono h a G)⟩

/-- Splitting a window into consecutive pieces preserves the exact count. -/
theorem coprimeCount_add (Q : Nat) (a : Int) (n k : Nat) :
    coprimeCount Q a (n + k) = coprimeCount Q a n + coprimeCount Q (a + Int.ofNat n) k := by
  induction k with
  | zero => simp [coprimeCount_zero]
  | succ k ih =>
    rw [show n + (k + 1) = (n + k) + 1 by omega, coprimeCount_succ, ih,
      coprimeCount_succ]
    have hi : a + Int.ofNat (n + k + 1) = (a + Int.ofNat n) + Int.ofNat (k + 1) := by simp only [Int.ofNat_eq_coe]; omega
    rw [hi]
    omega

/-- An exact count is positive precisely when the interval contains a witness. -/
theorem coprimeCount_pos_iff (Q : Nat) (a : Int) (n : Nat) :
    0 < coprimeCount Q a n ↔
      ∃ r : Nat, 1 ≤ r ∧ r ≤ n ∧ intCoprime (a + Int.ofNat r) Q = true := by
  induction n with
  | zero =>
    constructor
    · intro h; simp [coprimeCount_zero] at h
    · rintro ⟨r, h1, h0, _⟩; omega
  | succ n ih =>
    rw [coprimeCount_succ]
    constructor
    · intro hp
      by_cases hc : intCoprime (a + Int.ofNat (n + 1)) Q = true
      · exact ⟨n + 1, by omega, by omega, hc⟩
      · simp only [hc, ite_false, Nat.add_zero] at hp
        obtain ⟨r, hr, hn, hg⟩ := ih.mp hp
        exact ⟨r, hr, by omega, hg⟩
    · rintro ⟨r, hr, hn, hg⟩
      by_cases he : r = n + 1
      · subst r
        simp only [hg, ite_true]
        omega
      · have hn' : r ≤ n := by omega
        have hp := ih.mpr ⟨r, hr, hn', hg⟩
        omega

/-- This reformulation connects the implementation to an actual coprime witness,
    universally over all integer starting points, including negative ones. -/
theorem isJacobsthalBound_iff (Q G : Nat) :
    IsJacobsthalBound Q G ↔ 1 ≤ G ∧ ∀ a : Int,
      ∃ r : Nat, 1 ≤ r ∧ r ≤ G ∧ Nat.gcd (a + Int.ofNat r).natAbs Q = 1 := by
  constructor
  · intro h
    refine ⟨h.1, fun a => ?_⟩
    have hw := (coprimeCount_pos_iff Q a G).mp (h.2 a)
    simpa only [intCoprime, beq_iff_eq] using hw
  · intro h
    refine ⟨h.1, fun a => ?_⟩
    apply (coprimeCount_pos_iff Q a G).mpr
    simpa only [intCoprime, beq_iff_eq] using h.2 a

end JacobsthalLean





namespace JacobsthalFormal

open JacobsthalLean

theorem intervalCount_succ (Q : ℕ) (a : ℤ) (n : ℕ) :
    intervalCount Q a (a + (n + 1 : ℕ)) = intervalCount Q a (a + n) +
      if intCoprime (a + (n + 1 : ℕ)) Q then 1 else 0 := by
  have hi : Finset.Ioc a (a + (n + 1 : ℕ)) =
      insert (a + (n + 1 : ℕ)) (Finset.Ioc a (a + n)) := by
    ext z
    simp only [Finset.mem_Ioc, Finset.mem_insert]
    omega
  have hn : a + (n + 1 : ℕ) ∉ (Finset.Ioc a (a + n)).filter
      (fun z : ℤ => Nat.Coprime z.natAbs Q) := by
    simp only [Finset.mem_filter, Finset.mem_Ioc]
    omega
  unfold intervalCount survivors
  rw [hi, Finset.filter_insert]
  by_cases hc : Nat.Coprime (a + (n + 1 : ℕ)).natAbs Q
  · rw [if_pos hc, Finset.card_insert_of_notMem hn]
    have hb : intCoprime (a + (n + 1 : ℕ)) Q = true := by
      simpa only [intCoprime, beq_iff_eq] using hc
    rw [hb]
    simp only [ite_true]
  · rw [if_neg hc]
    have hb : intCoprime (a + (n + 1 : ℕ)) Q = false := by
      simpa [intCoprime, Nat.Coprime] using hc
    rw [hb]
    simp

/-- The finite-set mathematics and executable recursive count are equal on every input. -/
theorem coprimeCount_eq_intervalCount (Q : ℕ) (a : ℤ) (n : ℕ) :
    coprimeCount Q a n = intervalCount Q a (a + n) := by
  induction n with
  | zero => simp [coprimeCount_zero, intervalCount, survivors]
  | succ n ih =>
    rw [coprimeCount_succ, intervalCount_succ, ih]
    rfl

/-- The paper's complete local deletion identity for the *executable* counter,
    valid for every integer starting point and every natural window length. -/
theorem coprimeCount_prime_deletion (p D : ℕ) (hp : Nat.Prime p)
    (hcop : Nat.Coprime p D) (a : ℤ) (n : ℕ) :
    coprimeCount (p * D) a n = coprimeCount D a n -
      coprimeCount D (a / p) (((a + n) / p - a / p).toNat) := by
  have hpz : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hle : a / (p : ℤ) ≤ (a + n) / p := Int.ediv_le_ediv hpz (by omega)
  have hd : 0 ≤ (a + n) / (p : ℤ) - a / p := by omega
  have he : a / (p : ℤ) + (((a + n) / p - a / p).toNat : ℤ) = (a + n) / p := by
    rw [Int.toNat_of_nonneg hd]
    omega
  rw [coprimeCount_eq_intervalCount, coprimeCount_eq_intervalCount,
    coprimeCount_eq_intervalCount, he]
  exact prime_deletion_sub p D hp hcop a (a + n)

/-- Exactly the squarefree-divisor formulation used in the paper. -/
theorem coprimeCount_delete_divisor (Q p : ℕ) (hp : Nat.Prime p)
    (hs : Squarefree Q) (hd : p ∣ Q) (a : ℤ) (n : ℕ) :
    coprimeCount Q a n = coprimeCount (Q / p) a n -
      coprimeCount (Q / p) (a / p) (((a + n) / p - a / p).toNat) := by
  have he : p * (Q / p) = Q := Nat.mul_div_cancel' hd
  have hs' : Squarefree (p * (Q / p)) := by rwa [he]
  have hc : Nat.Coprime p (Q / p) := Nat.coprime_of_squarefree_mul hs'
  simpa only [he] using coprimeCount_prime_deletion p (Q / p) hp hc a n




end JacobsthalFormal



namespace JacobsthalFormal
open JacobsthalLean

/-- Exact floor-count bounds for every start, including negative starts. -/
theorem floor_length_bounds (p : ℕ) (hp : 0 < p) (a : ℤ) (n : ℕ) :
    n / p ≤ (((a + n) / p - a / p).toNat) ∧
    (((a + n) / p - a / p).toNat) ≤ (n + p - 1) / p := by
  have hpz : (0 : ℤ) < p := by exact_mod_cast hp
  have hr0 := Int.emod_nonneg a hpz.ne'
  have hrp := Int.emod_lt_of_pos a hpz
  have he : (a + n) / (p : ℤ) - a / p = (a % p + n) / p := by
    have ha := Int.emod_add_mul_ediv a p
    have hrewrite : a + n = (a % p + n) + (p : ℤ) * (a / p) := by omega
    rw [hrewrite, Int.add_mul_ediv_left _ _ hpz.ne']
    omega
  rw [he]
  have hlo : (n : ℤ) / p ≤ (a % p + n) / p := Int.ediv_le_ediv hpz (by omega)
  have hhi : (a % p + n) / p ≤ ((n : ℤ) + p - 1) / p :=
    Int.ediv_le_ediv hpz (by omega)
  have hc : ((n + p - 1 : ℕ) : ℤ) = (n : ℤ) + p - 1 := by omega
  rw [← hc] at hhi
  have he1 : ((n / p : ℕ) : ℤ) = (n : ℤ) / p := Int.natCast_ediv n p
  have he2 : (((n + p - 1) / p : ℕ) : ℤ) = ((n + p - 1 : ℕ) : ℤ) / p :=
    Int.natCast_ediv (n + p - 1) p
  rw [← he1] at hlo
  rw [← he2] at hhi
  constructor
  · simpa only [Int.toNat_natCast] using Int.toNat_le_toNat hlo
  · simpa only [Int.toNat_natCast] using Int.toNat_le_toNat hhi

/-- Semantic lower bound: all integer translates, not just sampled residues. -/
def Lower (Q n v : ℕ) : Prop := ∀ a : ℤ, v ≤ coprimeCount Q a n

def Upper (Q n v : ℕ) : Prop := ∀ a : ℤ, coprimeCount Q a n ≤ v

/-- Lower prime-deletion rule used by the certificate DAG. -/
theorem lower_delete (p D n l u : ℕ) (hp : Nat.Prime p) (hc : Nat.Coprime p D)
    (hl : Lower D n l) (hu : Upper D ((n + p - 1) / p) u) :
    Lower (p * D) n (l - u) := by
  intro a
  rw [coprimeCount_prime_deletion p D hp hc a n]
  have hm := (floor_length_bounds p hp.pos a n).2
  have hrem := Nat.le_trans (coprimeCount_length_mono D (a / p) hm) (hu (a / p))
  have hbase := hl a
  omega

/-- Upper prime-deletion rule used by the certificate DAG. -/
theorem upper_delete (p D n u l : ℕ) (hp : Nat.Prime p) (hc : Nat.Coprime p D)
    (hu : Upper D n u) (hl : Lower D (n / p) l) :
    Upper (p * D) n (u - l) := by
  intro a
  rw [coprimeCount_prime_deletion p D hp hc a n]
  have hm := (floor_length_bounds p hp.pos a n).1
  have hrem := Nat.le_trans (hl (a / p)) (coprimeCount_length_mono D (a / p) hm)
  have hbase := hu a
  omega

theorem lower_trivial (Q n : ℕ) : Lower Q n 0 := fun _ => Nat.zero_le _

theorem upper_trivial (Q n : ℕ) : Upper Q n n := fun a => coprimeCount_le_length Q a n

theorem lower_length_mono {Q m n v : ℕ} (hmn : m ≤ n) (h : Lower Q m v) :
    Lower Q n v := fun a => Nat.le_trans (h a) (coprimeCount_length_mono Q a hmn)

theorem upper_length_mono {Q m n v : ℕ} (hmn : m ≤ n) (h : Upper Q n v) :
    Upper Q m v := fun a => Nat.le_trans (coprimeCount_length_mono Q a hmn) (h a)

theorem lower_divisor_mono {D Q n v : ℕ} (hd : D ∣ Q) (h : Lower Q n v) :
    Lower D n v := fun a => Nat.le_trans (h a) (coprimeCount_divisor_mono hd a n)

theorem upper_divisor_mono {D Q n v : ℕ} (hd : D ∣ Q) (h : Upper D n v) :
    Upper Q n v := fun a => Nat.le_trans (coprimeCount_divisor_mono hd a n) (h a)

theorem lower_weaken {Q n v w : ℕ} (hw : w ≤ v) (h : Lower Q n v) :
    Lower Q n w := fun a => Nat.le_trans hw (h a)

theorem upper_weaken {Q n v w : ℕ} (hw : v ≤ w) (h : Upper Q n v) :
    Upper Q n w := fun a => Nat.le_trans (h a) hw

/-- A semantic envelope proof really implies a Jacobsthal bound. -/
theorem jacobsthal_of_lower {Q n : ℕ} (h : Lower Q n 1) : IsJacobsthalBound Q n := by
  refine ⟨?_, h⟩
  exact Nat.le_trans (h 0) (coprimeCount_le_length Q 0 n)




end JacobsthalFormal



namespace JacobsthalFormal
open JacobsthalLean

theorem intCoprime_congr (Q : ℕ) {a b : ℤ} (h : (Q : ℤ) ∣ a - b) :
    intCoprime a Q = intCoprime b Q := by
  have hd (a b : ℤ) (hab : (Q : ℤ) ∣ a - b) :
      Nat.gcd a.natAbs Q ∣ Nat.gcd b.natAbs Q := by
    apply Nat.dvd_gcd _ (Nat.gcd_dvd_right _ _)
    apply Int.natCast_dvd.mp
    have ha : (Nat.gcd a.natAbs Q : ℤ) ∣ a :=
      Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
    have hQ : (Nat.gcd a.natAbs Q : ℤ) ∣ (Q : ℤ) := by
      exact_mod_cast Nat.gcd_dvd_right a.natAbs Q
    have hh := dvd_trans hQ hab
    simpa using dvd_sub ha hh
  have he := Nat.dvd_antisymm (hd a b h) (hd b a (by simpa using dvd_neg.mpr h))
  simp only [intCoprime, he]

theorem intCoprime_add_modulus (Q : ℕ) (a : ℤ) :
    intCoprime (a + Q) Q = intCoprime a Q := by
  apply intCoprime_congr
  simp

theorem coprimeCount_periodic (Q : ℕ) (a : ℤ) (n : ℕ) :
    coprimeCount Q (a + Q) n = coprimeCount Q a n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [coprimeCount_succ, coprimeCount_succ, ih]
    have he : intCoprime (a + Q + Int.ofNat (n + 1)) Q =
        intCoprime (a + Int.ofNat (n + 1)) Q := intCoprime_congr Q (by simp)
    simp only [he]

theorem coprimeCount_congr (Q : ℕ) {a b : ℤ} (h : (Q : ℤ) ∣ a - b) (n : ℕ) :
    coprimeCount Q a n = coprimeCount Q b n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [coprimeCount_succ, coprimeCount_succ, ih,
      intCoprime_congr Q (a := a + Int.ofNat (n + 1)) (b := b + Int.ofNat (n + 1))
        (by simpa using h)]

theorem coprimeCount_mod_start (Q : ℕ) (a : ℤ) (n : ℕ) :
    coprimeCount Q a n = coprimeCount Q (a % Q) n := by
  apply coprimeCount_congr
  refine ⟨a / Q, ?_⟩
  have h := Int.emod_add_mul_ediv a Q
  omega

/-- Only the finite set of starts `0,...,Q-1` is needed, including for negative translates. -/
theorem lower_iff_residues {Q n v : ℕ} (hQ : 0 < Q) :
    Lower Q n v ↔ ∀ a : ℕ, a < Q → v ≤ coprimeCount Q a n := by
  constructor
  · intro h a _; exact h a
  · intro h a
    rw [coprimeCount_mod_start]
    have hp : (0 : ℤ) < Q := by exact_mod_cast hQ
    have hlo := Int.emod_nonneg a hp.ne'
    have hhi := Int.emod_lt_of_pos a hp
    have hh := h (a % Q).toNat (by omega)
    simpa only [Int.toNat_of_nonneg hlo] using hh

theorem upper_iff_residues {Q n v : ℕ} (hQ : 0 < Q) :
    Upper Q n v ↔ ∀ a : ℕ, a < Q → coprimeCount Q a n ≤ v := by
  constructor
  · intro h a _; exact h a
  · intro h a
    rw [coprimeCount_mod_start]
    have hp : (0 : ℤ) < Q := by exact_mod_cast hQ
    have hlo := Int.emod_nonneg a hp.ne'
    have hhi := Int.emod_lt_of_pos a hp
    have hh := h (a % Q).toNat (by omega)
    simpa only [Int.toNat_of_nonneg hlo] using hh

theorem coprimeCount_full_period_shift (Q : ℕ) (a : ℤ) :
    coprimeCount Q (a + 1) Q = coprimeCount Q a Q := by
  have h := coprimeCount_add Q a 1 Q
  have he : intCoprime (a + Int.ofNat (Q + 1)) Q = intCoprime (a + 1) Q := by
    apply intCoprime_congr
    simp
  rw [Nat.add_comm 1 Q, coprimeCount_succ] at h
  simp only [coprimeCount_succ, coprimeCount_zero, Nat.zero_add,
    Int.ofNat_eq_coe, Nat.cast_one] at h
  simp only [Int.ofNat_eq_coe] at he
  simp only [he] at h
  omega

theorem coprimeCount_full_period (Q : ℕ) (a : ℤ) :
    coprimeCount Q a Q = coprimeCount Q 0 Q := by
  by_cases hQ : Q = 0
  · subst Q; rfl
  have hn (b : ℕ) : coprimeCount Q b Q = coprimeCount Q 0 Q := by
    induction b with
    | zero => rfl
    | succ b ih =>
      simpa only [Nat.cast_add, Nat.cast_one] using (coprimeCount_full_period_shift Q b).trans ih
  rw [coprimeCount_mod_start]
  have hlo := Int.emod_nonneg a (show (Q : ℤ) ≠ 0 by exact_mod_cast hQ)
  simpa only [Int.toNat_of_nonneg hlo] using hn (a % Q).toNat

theorem coprimeCount_full_periods (Q : ℕ) (a : ℤ) (k : ℕ) :
    coprimeCount Q a (k * Q) = k * coprimeCount Q 0 Q := by
  induction k with
  | zero => simp [coprimeCount_zero]
  | succ k ih =>
    rw [Nat.succ_mul, coprimeCount_add, ih,
      coprimeCount_full_period Q (a + Int.ofNat (k * Q)), Nat.succ_mul]

/-- Exact whole-period/remainder formula, with no bound on the window length. -/
theorem coprimeCount_div_mod (Q : ℕ) (a : ℤ) (n : ℕ) :
    coprimeCount Q a n = (n / Q) * coprimeCount Q 0 Q + coprimeCount Q a (n % Q) := by
  have hn : n = (n / Q) * Q + n % Q := by
    simpa only [Nat.mul_comm] using (Nat.div_add_mod n Q).symm
  conv_lhs => rw [hn, coprimeCount_add, coprimeCount_full_periods]
  have he : coprimeCount Q (a + Int.ofNat (n / Q * Q)) (n % Q) =
      coprimeCount Q a (n % Q) := by
    apply coprimeCount_congr
    refine ⟨(n / Q : ℕ), ?_⟩
    simp [mul_comm]
  rw [he]

theorem lower_period_extension {Q n v : ℕ} (h : Lower Q (n % Q) v) :
    Lower Q n ((n / Q) * coprimeCount Q 0 Q + v) := by
  intro a
  rw [coprimeCount_div_mod Q a n]
  exact Nat.add_le_add_left (h a) _

theorem upper_period_extension {Q n v : ℕ} (h : Upper Q (n % Q) v) :
    Upper Q n ((n / Q) * coprimeCount Q 0 Q + v) := by
  intro a
  rw [coprimeCount_div_mod Q a n]
  exact Nat.add_le_add_left (h a) _

end JacobsthalFormal




namespace JacobsthalFormal
open JacobsthalLean
open scoped BigOperators

theorem coprimeCount_range (Q n : ℕ) :
    coprimeCount Q (-1) n = ∑ k ∈ Finset.range n, if Nat.Coprime Q k then 1 else 0 := by
  induction n with
  | zero => simp [coprimeCount_zero]
  | succ n ih =>
    rw [coprimeCount_succ, Finset.sum_range_succ, ih]
    have he : (-1 : ℤ) + Int.ofNat (n + 1) = n := by
      simp only [Int.ofNat_eq_coe]
      omega
    simp only [he, intCoprime, Int.natAbs_natCast, beq_iff_eq, Nat.gcd_comm n Q]

/-- The computed count in one full period is exactly Euler's totient. -/
theorem coprimeCount_period_totient (Q : ℕ) (a : ℤ) :
    coprimeCount Q a Q = Nat.totient Q := by
  rw [coprimeCount_full_period Q a, ← coprimeCount_full_period Q (-1), coprimeCount_range]
  rw [Nat.totient_eq_card_coprime]
  simp only [Finset.card_eq_sum_ones, Finset.sum_filter]

/-- The whole-period formula in Lemma 2.2, now with the actual mathematical totient. -/
theorem coprimeCount_div_mod_totient (Q : ℕ) (a : ℤ) (n : ℕ) :
    coprimeCount Q a n = (n / Q) * Nat.totient Q + coprimeCount Q a (n % Q) := by
  rw [coprimeCount_div_mod Q a n, coprimeCount_period_totient]

theorem exists_jacobsthalBound {m : ℕ} (hm : 0 < m) :
    ∃ G, IsJacobsthalBound m G := by
  refine ⟨m, hm, fun a => ?_⟩
  rw [coprimeCount_period_totient]
  exact Nat.totient_pos.mpr hm

/-- The actual least positive universal coprime-window length (zero only at modulus zero). -/
noncomputable def jacobsthal (m : ℕ) : ℕ := by
  classical
  exact if hm : 0 < m then Nat.find (exists_jacobsthalBound hm) else 0

theorem jacobsthal_spec {m : ℕ} (hm : 0 < m) : IsJacobsthalBound m (jacobsthal m) := by
  classical
  rw [jacobsthal, dif_pos hm]
  exact Nat.find_spec (exists_jacobsthalBound hm)

/-- Every certified predicate bound is equivalent to a bound on the least-value function. -/
theorem jacobsthal_le_iff {m G : ℕ} (hm : 0 < m) :
    jacobsthal m ≤ G ↔ IsJacobsthalBound m G := by
  classical
  constructor
  · intro h
    exact (jacobsthal_spec hm).length_mono h
  · intro h
    rw [jacobsthal, dif_pos hm]
    exact Nat.find_min' (exists_jacobsthalBound hm) h

end JacobsthalFormal



namespace JacobsthalFormal
open JacobsthalLean

theorem intCoprime_mul_of_coprime (c Q : ℕ) (hc : Nat.Coprime c Q) (t : ℤ) :
    intCoprime ((c : ℤ) * t) Q = intCoprime t Q := by
  apply Bool.eq_iff_iff.mpr
  simp only [intCoprime, beq_iff_eq]
  change Nat.Coprime (((c : ℤ) * t).natAbs) Q ↔ Nat.Coprime t.natAbs Q
  rw [Int.natAbs_mul, Int.natAbs_natCast, Nat.coprime_mul_iff_left]
  exact and_iff_right hc

theorem intCoprime_even (Q : ℕ) (t : ℤ) : intCoprime (2 * t) (2 * Q) = false := by
  simp only [intCoprime, Int.natAbs_mul]
  change ((2 * t.natAbs).gcd (2 * Q) == 1) = false
  rw [Nat.gcd_mul_left]
  simp

/-- Multiplication by the inverse of 2 phases the odd positions into consecutive residues. -/
theorem intCoprime_odd (Q : ℕ) (hQ : Odd Q) (t : ℤ) :
    intCoprime (2 * t - 1) (2 * Q) = intCoprime (t + (Q / 2 : ℕ)) Q := by
  have hodd : Nat.Coprime (2 * t - 1).natAbs 2 := by
    rw [Nat.coprime_comm, Nat.prime_two.coprime_iff_not_dvd]
    intro h
    obtain ⟨k, hk⟩ := Int.natCast_dvd.mpr h
    omega
  have hmod : intCoprime (2 * t - 1) Q = intCoprime (2 * (t + (Q / 2 : ℕ))) Q := by
    apply intCoprime_congr
    obtain ⟨k, hk⟩ := hQ
    have he : Q / 2 = k := by omega
    refine ⟨-1, ?_⟩
    push_cast
    omega
  calc
    intCoprime (2 * t - 1) (2 * Q) = intCoprime (2 * t - 1) Q := by
      apply Bool.eq_iff_iff.mpr
      simp only [intCoprime, beq_iff_eq]
      change Nat.Coprime (2 * t - 1).natAbs (2 * Q) ↔ Nat.Coprime (2 * t - 1).natAbs Q
      rw [Nat.coprime_mul_iff_right]
      exact and_iff_right hodd
    _ = intCoprime (2 * (t + (Q / 2 : ℕ))) Q := hmod
    _ = intCoprime (t + (Q / 2 : ℕ)) Q := intCoprime_mul_of_coprime 2 Q hQ.coprime_two_left _

theorem coprimeCount_parity_even (Q : ℕ) (hQ : Odd Q) (a : ℤ) (n : ℕ) :
    coprimeCount (2 * Q) (2 * a) (2 * n) = coprimeCount Q (a + (Q / 2 : ℕ)) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega,
      coprimeCount_succ, coprimeCount_succ, ih, coprimeCount_succ]
    have he : intCoprime (2 * a + Int.ofNat (2 * n + 1 + 1)) (2 * Q) = false := by
      convert intCoprime_even Q (a + (n + 1 : ℕ)) using 1 <;>
        simp only [Int.ofNat_eq_coe, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat] <;>
        congr 1 <;> ring
    have ho : intCoprime (2 * a + Int.ofNat (2 * n + 1)) (2 * Q) =
        intCoprime (a + (Q / 2 : ℕ) + Int.ofNat (n + 1)) Q := by
      convert intCoprime_odd Q hQ (a + (n + 1 : ℕ)) using 1 <;>
        simp only [Int.ofNat_eq_coe, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat] <;>
        congr 1 <;> ring
    simp only [he, ho, Bool.false_eq_true, ite_false, Nat.add_zero]

theorem coprimeCount_parity_odd (Q : ℕ) (hQ : Odd Q) (a : ℤ) (n : ℕ) :
    coprimeCount (2 * Q) (2 * a - 1) (2 * n) = coprimeCount Q (a + (Q / 2 : ℕ)) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega,
      coprimeCount_succ, coprimeCount_succ, ih, coprimeCount_succ]
    have he : intCoprime (2 * a - 1 + Int.ofNat (2 * n + 1)) (2 * Q) = false := by
      convert intCoprime_even Q (a + (n : ℕ)) using 1 <;>
        simp only [Int.ofNat_eq_coe, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat] <;>
        congr 1 <;> ring
    have ho : intCoprime (2 * a - 1 + Int.ofNat (2 * n + 1 + 1)) (2 * Q) =
        intCoprime (a + (Q / 2 : ℕ) + Int.ofNat (n + 1)) Q := by
      convert intCoprime_odd Q hQ (a + (n + 1 : ℕ)) using 1 <;>
        simp only [Int.ofNat_eq_coe, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat] <;>
        congr 1 <;> ring
    simp only [he, ho, Bool.false_eq_true, ite_false, Nat.add_zero]

/-- The exact count identity for every integer start, including negative starts. -/
theorem coprimeCount_parity (Q : ℕ) (hQ : Odd Q) (A : ℤ) (n : ℕ) :
    coprimeCount (2 * Q) A (2 * n) = coprimeCount Q ((A + 1) / 2 + (Q / 2 : ℕ)) n := by
  have hA : A = 2 * ((A + 1) / 2) ∨ A = 2 * ((A + 1) / 2) - 1 := by omega
  rcases hA with h | h
  · conv_lhs => rw [h]
    exact coprimeCount_parity_even Q hQ _ n
  · conv_lhs => rw [h]
    exact coprimeCount_parity_odd Q hQ _ n

/-- Lemma 2.1 in an envelope form that avoids separately choosing a minimum. -/
theorem lower_parity_iff (Q : ℕ) (hQ : Odd Q) (n v : ℕ) :
    Lower (2 * Q) (2 * n) v ↔ Lower Q n v := by
  constructor
  · intro h b
    have hb := h (2 * (b - (Q / 2 : ℕ)))
    rw [coprimeCount_parity_even Q hQ] at hb
    simpa using hb
  · intro h A
    rw [coprimeCount_parity Q hQ]
    exact h _

theorem upper_parity_iff (Q : ℕ) (hQ : Odd Q) (n v : ℕ) :
    Upper (2 * Q) (2 * n) v ↔ Upper Q n v := by
  constructor
  · intro h b
    have hb := h (2 * (b - (Q / 2 : ℕ)))
    rw [coprimeCount_parity_even Q hQ] at hb
    simpa using hb
  · intro h A
    rw [coprimeCount_parity Q hQ]
    exact h _

theorem jacobsthal_of_odd_lower {Q n : ℕ} (hQ : Odd Q) (h : Lower Q n 1) :
    IsJacobsthalBound (2 * Q) (2 * n) :=
  jacobsthal_of_lower ((lower_parity_iff Q hQ n 1).mpr h)

end JacobsthalFormal




namespace JacobsthalFormal
open JacobsthalLean
open scoped BigOperators

/-- Delete any finite set of distinct primes, bounding every loss using the same base modulus.
    This is the mathematical tail-deletion rule; no sampled starts are assumed. -/
theorem lower_delete_finset (Q n l : ℕ) (S : Finset ℕ) (u : ℕ → ℕ)
    (hp : ∀ p ∈ S, Nat.Prime p) (hc : ∀ p ∈ S, Nat.Coprime p Q)
    (hl : Lower Q n l) (hu : ∀ p ∈ S, Upper Q ((n + p - 1) / p) (u p)) :
    Lower (Q * ∏ p ∈ S, p) n (l - ∑ p ∈ S, u p) := by
  induction S using Finset.induction_on with
  | empty => simpa using hl
  | @insert p S hnot ih =>
    have hpp := hp p (Finset.mem_insert_self _ _)
    have hpc := hc p (Finset.mem_insert_self _ _)
    have hpi : ∀ q ∈ S, Nat.Prime q := fun q hq => hp q (Finset.mem_insert_of_mem hq)
    have hci : ∀ q ∈ S, Nat.Coprime q Q := fun q hq => hc q (Finset.mem_insert_of_mem hq)
    have hui := fun q (hq : q ∈ S) => hu q (Finset.mem_insert_of_mem hq)
    have hi := ih hpi hci hui
    have hcp : Nat.Coprime p (Q * ∏ q ∈ S, q) := by
      apply Nat.coprime_mul_iff_right.mpr
      refine ⟨hpc, Nat.coprime_prod_right_iff.mpr ?_⟩
      intro q hq
      exact (Nat.coprime_primes hpp (hpi q hq)).mpr (by intro he; subst q; exact hnot hq)
    have hup : Upper (Q * ∏ q ∈ S, q) ((n + p - 1) / p) (u p) :=
      upper_divisor_mono (dvd_mul_right Q _) (hu p (Finset.mem_insert_self _ _))
    have hnew := lower_delete p (Q * ∏ q ∈ S, q) n (l - ∑ q ∈ S, u q) (u p)
      hpp hcp hi hup
    simpa [Finset.prod_insert hnot, Finset.sum_insert hnot, Nat.sub_sub,
      Nat.add_comm, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hnew

/-- A positive remaining lower count certifies an actual bound after tail deletion. -/
theorem jacobsthal_of_tail {Q n l : ℕ} (S : Finset ℕ) (u : ℕ → ℕ)
    (hp : ∀ p ∈ S, Nat.Prime p) (hc : ∀ p ∈ S, Nat.Coprime p Q)
    (hodd : Odd (Q * ∏ p ∈ S, p))
    (hl : Lower Q n l) (hu : ∀ p ∈ S, Upper Q ((n + p - 1) / p) (u p))
    (hbudget : (∑ p ∈ S, u p) + 1 ≤ l) :
    IsJacobsthalBound (2 * (Q * ∏ p ∈ S, p)) (2 * n) := by
  apply jacobsthal_of_odd_lower hodd
  exact lower_weaken (by omega) (lower_delete_finset Q n l S u hp hc hl hu)

/-- The same certificate applies to every divisor of the enlarged squarefree modulus. -/
theorem jacobsthal_divisor_of_tail {m Q n l : ℕ} (S : Finset ℕ) (u : ℕ → ℕ)
    (hp : ∀ p ∈ S, Nat.Prime p) (hc : ∀ p ∈ S, Nat.Coprime p Q)
    (hodd : Odd (Q * ∏ p ∈ S, p))
    (hl : Lower Q n l) (hu : ∀ p ∈ S, Upper Q ((n + p - 1) / p) (u p))
    (hbudget : (∑ p ∈ S, u p) + 1 ≤ l)
    (hd : m ∣ 2 * (Q * ∏ p ∈ S, p)) : IsJacobsthalBound m (2 * n) :=
  (jacobsthal_of_tail S u hp hc hodd hl hu hbudget).of_dvd hd

/-- Coprimality transfers through a cover of the prime divisors, including prime powers. -/
theorem intCoprime_of_prime_cover {m M : ℕ}
    (hcover : ∀ p, Nat.Prime p → p ∣ m → p ∣ M) {a : ℤ}
    (h : intCoprime a M = true) : intCoprime a m = true := by
  simp only [intCoprime, beq_iff_eq] at *
  apply Nat.coprime_of_dvd'
  intro p hp hpa hpm
  have hd := Nat.dvd_gcd hpa (hcover p hp hpm)
  simpa only [h] using hd

theorem jacobsthal_of_prime_cover {m M G : ℕ}
    (hcover : ∀ p, Nat.Prime p → p ∣ m → p ∣ M)
    (h : IsJacobsthalBound M G) : IsJacobsthalBound m G := by
  refine ⟨h.1, fun a => ?_⟩
  obtain ⟨r, hr, hG, hw⟩ := (coprimeCount_pos_iff M a G).mp (h.2 a)
  exact (coprimeCount_pos_iff m a G).mpr ⟨r, hr, hG, intCoprime_of_prime_cover hcover hw⟩

/-- Prime exponents in the target modulus are irrelevant to the certified tail bound. -/
theorem jacobsthal_prime_cover_of_tail {m Q n l : ℕ} (S : Finset ℕ) (u : ℕ → ℕ)
    (hp : ∀ p ∈ S, Nat.Prime p) (hc : ∀ p ∈ S, Nat.Coprime p Q)
    (hodd : Odd (Q * ∏ p ∈ S, p))
    (hl : Lower Q n l) (hu : ∀ p ∈ S, Upper Q ((n + p - 1) / p) (u p))
    (hbudget : (∑ p ∈ S, u p) + 1 ≤ l)
    (hcover : ∀ p, Nat.Prime p → p ∣ m → p ∣ 2 * (Q * ∏ q ∈ S, q)) :
    IsJacobsthalBound m (2 * n) :=
  jacobsthal_of_prime_cover hcover (jacobsthal_of_tail S u hp hc hodd hl hu hbudget)

end JacobsthalFormal




namespace JacobsthalFormal
open JacobsthalLean

theorem jacobsthal_pos {m : ℕ} (hm : 0 < m) : 0 < jacobsthal m :=
  (jacobsthal_spec hm).1

theorem jacobsthal_le_modulus {m : ℕ} (hm : 0 < m) : jacobsthal m ≤ m := by
  apply (jacobsthal_le_iff hm).mpr
  refine ⟨hm, fun a => ?_⟩
  rw [coprimeCount_period_totient]
  exact Nat.totient_pos.mpr hm

theorem jacobsthal_dvd_mono {m M : ℕ} (hm : 0 < m) (hM : 0 < M)
    (hd : m ∣ M) : jacobsthal m ≤ jacobsthal M :=
  (jacobsthal_le_iff hm).mpr ((jacobsthal_spec hM).of_dvd hd)

theorem jacobsthal_prime_cover_mono {m M : ℕ} (hm : 0 < m) (hM : 0 < M)
    (hcover : ∀ p, Nat.Prime p → p ∣ m → p ∣ M) : jacobsthal m ≤ jacobsthal M :=
  (jacobsthal_le_iff hm).mpr (jacobsthal_of_prime_cover hcover (jacobsthal_spec hM))

/-- The least-value function depends only on the set of prime divisors. -/
theorem jacobsthal_eq_of_prime_divisors {m M : ℕ} (hm : 0 < m) (hM : 0 < M)
    (hsame : ∀ p, Nat.Prime p → (p ∣ m ↔ p ∣ M)) : jacobsthal m = jacobsthal M := by
  apply Nat.le_antisymm
  · exact jacobsthal_prime_cover_mono hm hM (fun p hp => (hsame p hp).mp)
  · exact jacobsthal_prime_cover_mono hM hm (fun p hp => (hsame p hp).mpr)

/-- Replacing a positive modulus by any positive power leaves its Jacobsthal value unchanged. -/
theorem jacobsthal_pow {m k : ℕ} (hm : 0 < m) (hk : 0 < k) :
    jacobsthal (m ^ k) = jacobsthal m := by
  apply jacobsthal_eq_of_prime_divisors (pow_pos hm k) hm
  intro p hp
  exact ⟨hp.dvd_of_dvd_pow, fun hd => dvd_trans hd (dvd_pow_self m (Nat.ne_of_gt hk))⟩

end JacobsthalFormal





namespace JacobsthalFormal
open JacobsthalLean
open scoped BigOperators

/-- The prime sequence is zero-indexed: primeAt 0 = 2. -/
noncomputable def primeAt (i : ℕ) : ℕ := Nat.nth Nat.Prime i

theorem primeAt_prime (i : ℕ) : Nat.Prime (primeAt i) :=
  Nat.nth_mem_of_infinite Nat.infinite_setOf_prime i

theorem primeAt_strictMono : StrictMono primeAt :=
  Nat.nth_strictMono Nat.infinite_setOf_prime

theorem primeAt_count (i : ℕ) : Nat.count Nat.Prime (primeAt i) = i :=
  Nat.count_nth_of_infinite Nat.infinite_setOf_prime i

theorem primeAt_of_prime {p : ℕ} (hp : Nat.Prime p) :
    primeAt (Nat.count Nat.Prime p) = p := Nat.nth_count hp

theorem primeAt_zero : primeAt 0 = 2 := by
  have h := primeAt_of_prime Nat.prime_two
  have hc : Nat.count Nat.Prime 2 = 0 := by decide +kernel
  simpa only [hc] using h

noncomputable def prefixPrimes (x : ℕ) : Finset ℕ := (Finset.range x).image primeAt
noncomputable def oddPrefixPrimes (x : ℕ) : Finset ℕ := (prefixPrimes x).erase 2
noncomputable def oddPrimorial (x : ℕ) : ℕ := ∏ p ∈ oddPrefixPrimes x, p
noncomputable def primorial (x : ℕ) : ℕ := ∏ p ∈ prefixPrimes x, p

theorem mem_prefixPrimes {x p : ℕ} :
    p ∈ prefixPrimes x ↔ Nat.Prime p ∧ Nat.count Nat.Prime p < x := by
  constructor
  · intro hp
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
    exact ⟨primeAt_prime i, by simpa [primeAt_count] using Finset.mem_range.mp hi⟩
  · rintro ⟨hp, hc⟩
    exact Finset.mem_image.mpr ⟨Nat.count Nat.Prime p, Finset.mem_range.mpr hc, primeAt_of_prime hp⟩

theorem mem_oddPrefixPrimes {x p : ℕ} :
    p ∈ oddPrefixPrimes x ↔ p ≠ 2 ∧ Nat.Prime p ∧ Nat.count Nat.Prime p < x := by
  simp only [oddPrefixPrimes, Finset.mem_erase, mem_prefixPrimes]

theorem oddPrimorial_pos (x : ℕ) : 0 < oddPrimorial x := by
  apply Finset.prod_pos
  intro p hp
  exact (mem_oddPrefixPrimes.mp hp).2.1.pos

theorem oddPrimorial_odd (x : ℕ) : Odd (oddPrimorial x) := by
  apply Finset.prod_induction
  · intro a b ha hb
    exact ha.mul hb
  · exact odd_one
  · intro p hp
    have h := mem_oddPrefixPrimes.mp hp
    exact h.2.1.odd_of_ne_two h.1

theorem prime_dvd_oddPrimorial {x p : ℕ} (hp : Nat.Prime p) :
    p ∣ oddPrimorial x ↔ p ∈ oddPrefixPrimes x := by
  rw [oddPrimorial, hp.prime.dvd_finsetProd_iff]
  constructor
  · rintro ⟨q, hq, hpq⟩
    have he : p = q := (Nat.dvd_prime (mem_oddPrefixPrimes.mp hq).2.1).mp hpq |>.resolve_left hp.ne_one
    simpa only [he] using hq
  · intro h
    exact ⟨p, h, dvd_rfl⟩

theorem primorial_parity {x : ℕ} (hx : 0 < x) : primorial x = 2 * oddPrimorial x := by
  have h2 : 2 ∈ prefixPrimes x := by
    apply Finset.mem_image.mpr
    exact ⟨0, Finset.mem_range.mpr hx, primeAt_zero⟩
  exact (Finset.mul_prod_erase (prefixPrimes x) id h2).symm

theorem prefixPrimes_card (x : ℕ) : (prefixPrimes x).card = x := by
  rw [prefixPrimes, Finset.card_image_of_injective _ primeAt_strictMono.injective,
    Finset.card_range]

theorem prefixPrimes_succ (x : ℕ) :
    prefixPrimes (x + 1) = insert (primeAt x) (prefixPrimes x) := by
  simp only [prefixPrimes, Finset.range_add_one, Finset.image_insert]

theorem primeAt_not_mem_prefix (x : ℕ) : primeAt x ∉ prefixPrimes x := by
  simp only [mem_prefixPrimes, primeAt_count, lt_self_iff_false, and_false, not_false_eq_true]

theorem primeAt_ne_two {x : ℕ} (hx : 0 < x) : primeAt x ≠ 2 := by
  have hl := primeAt_strictMono hx
  rw [primeAt_zero] at hl
  omega

theorem oddPrimorial_one : oddPrimorial 1 = 1 := by
  simp [oddPrimorial, oddPrefixPrimes, prefixPrimes, primeAt_zero]

theorem oddPrimorial_succ {x : ℕ} (hx : 0 < x) :
    oddPrimorial (x + 1) = primeAt x * oddPrimorial x := by
  have hnot : primeAt x ∉ (prefixPrimes x).erase 2 := by
    intro h
    exact primeAt_not_mem_prefix x (Finset.mem_of_mem_erase h)
  simp only [oddPrimorial, oddPrefixPrimes, prefixPrimes_succ,
    Finset.erase_insert_of_ne (primeAt_ne_two hx), Finset.prod_insert hnot]

theorem primeAt_coprime_oddPrimorial (x : ℕ) : Nat.Coprime (primeAt x) (oddPrimorial x) := by
  apply (primeAt_prime x).coprime_iff_not_dvd.mpr
  intro hd
  have hm := (prime_dvd_oddPrimorial (primeAt_prime x)).mp hd
  have hc := (mem_oddPrefixPrimes.mp hm).2.2
  rw [primeAt_count] at hc
  omega

theorem oddPrimorial_dvd {x y : ℕ} (hxy : x ≤ y) : oddPrimorial x ∣ oddPrimorial y := by
  apply Finset.prod_dvd_prod_of_subset
  intro p hp
  have h := mem_oddPrefixPrimes.mp hp
  exact mem_oddPrefixPrimes.mpr ⟨h.1, h.2.1, h.2.2.trans_le hxy⟩

end JacobsthalFormal



namespace JacobsthalFormal

def checkPrimeGap (p q : ℕ) : Bool :=
  (List.range (q - p - 1)).all (fun k => !(decide (Nat.Prime (p + 1 + k))))

/-- A checked gap with prime endpoints identifies the actual next indexed prime. -/
theorem primeAt_next_gap {i p q : ℕ} (hprev : primeAt i = p)
    (hq : Nat.Prime q) (hpq : p < q) (hg : checkPrimeGap p q = true) :
    primeAt (i + 1) = q := by
  have hp : Nat.Prime p := hprev ▸ primeAt_prime i
  have hc : Nat.count Nat.Prime p = i := by rw [← hprev, primeAt_count]
  have hz : Nat.count (fun k => Nat.Prime (p + 1 + k)) (q - p - 1) = 0 := by
    apply Nat.count_iff_forall_not.mpr
    intro k hk
    have h := List.all_eq_true.mp hg k (List.mem_range.mpr hk)
    intro hpk
    simp [hpk] at h
  have hcount : Nat.count Nat.Prime q = i + 1 := by
    rw [show q = (p + 1) + (q - p - 1) by omega, Nat.count_add, hz,
      Nat.count_succ, if_pos hp, hc, Nat.add_zero]
  have h := primeAt_of_prime hq
  rwa [hcount] at h

end JacobsthalFormal






namespace JacobsthalH188
open JacobsthalFormal

private theorem primeAt_next_gap_of_between {i p q : ℕ} (hprev : primeAt i = p)
    (hq : Nat.Prime q) (hpq : p < q)
    (h : ∀ n : ℕ, p < n → n < q → ¬ Nat.Prime n) : primeAt (i + 1) = q := by
  apply primeAt_next_gap hprev hq hpq
  apply List.all_eq_true.mpr
  intro k hk
  have hkr := List.mem_range.mp hk
  have hn := h (p + 1 + k) (by omega) (by omega)
  simp [hn]

theorem prime_0 : primeAt 0 = 2 := primeAt_zero

theorem prime_1 : primeAt 1 = 3 :=
  primeAt_next_gap_of_between prime_0 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_2 : primeAt 2 = 5 :=
  primeAt_next_gap_of_between prime_1 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_3 : primeAt 3 = 7 :=
  primeAt_next_gap_of_between prime_2 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_4 : primeAt 4 = 11 :=
  primeAt_next_gap_of_between prime_3 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_5 : primeAt 5 = 13 :=
  primeAt_next_gap_of_between prime_4 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_6 : primeAt 6 = 17 :=
  primeAt_next_gap_of_between prime_5 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_7 : primeAt 7 = 19 :=
  primeAt_next_gap_of_between prime_6 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_8 : primeAt 8 = 23 :=
  primeAt_next_gap_of_between prime_7 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_9 : primeAt 9 = 29 :=
  primeAt_next_gap_of_between prime_8 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_10 : primeAt 10 = 31 :=
  primeAt_next_gap_of_between prime_9 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_11 : primeAt 11 = 37 :=
  primeAt_next_gap_of_between prime_10 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_12 : primeAt 12 = 41 :=
  primeAt_next_gap_of_between prime_11 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_13 : primeAt 13 = 43 :=
  primeAt_next_gap_of_between prime_12 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_14 : primeAt 14 = 47 :=
  primeAt_next_gap_of_between prime_13 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_15 : primeAt 15 = 53 :=
  primeAt_next_gap_of_between prime_14 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_16 : primeAt 16 = 59 :=
  primeAt_next_gap_of_between prime_15 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_17 : primeAt 17 = 61 :=
  primeAt_next_gap_of_between prime_16 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_18 : primeAt 18 = 67 :=
  primeAt_next_gap_of_between prime_17 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_19 : primeAt 19 = 71 :=
  primeAt_next_gap_of_between prime_18 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_20 : primeAt 20 = 73 :=
  primeAt_next_gap_of_between prime_19 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_21 : primeAt 21 = 79 :=
  primeAt_next_gap_of_between prime_20 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_22 : primeAt 22 = 83 :=
  primeAt_next_gap_of_between prime_21 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_23 : primeAt 23 = 89 :=
  primeAt_next_gap_of_between prime_22 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_24 : primeAt 24 = 97 :=
  primeAt_next_gap_of_between prime_23 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_25 : primeAt 25 = 101 :=
  primeAt_next_gap_of_between prime_24 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_26 : primeAt 26 = 103 :=
  primeAt_next_gap_of_between prime_25 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_27 : primeAt 27 = 107 :=
  primeAt_next_gap_of_between prime_26 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_28 : primeAt 28 = 109 :=
  primeAt_next_gap_of_between prime_27 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_29 : primeAt 29 = 113 :=
  primeAt_next_gap_of_between prime_28 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_30 : primeAt 30 = 127 :=
  primeAt_next_gap_of_between prime_29 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_31 : primeAt 31 = 131 :=
  primeAt_next_gap_of_between prime_30 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_32 : primeAt 32 = 137 :=
  primeAt_next_gap_of_between prime_31 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_33 : primeAt 33 = 139 :=
  primeAt_next_gap_of_between prime_32 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_34 : primeAt 34 = 149 :=
  primeAt_next_gap_of_between prime_33 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_35 : primeAt 35 = 151 :=
  primeAt_next_gap_of_between prime_34 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_36 : primeAt 36 = 157 :=
  primeAt_next_gap_of_between prime_35 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_37 : primeAt 37 = 163 :=
  primeAt_next_gap_of_between prime_36 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_38 : primeAt 38 = 167 :=
  primeAt_next_gap_of_between prime_37 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_39 : primeAt 39 = 173 :=
  primeAt_next_gap_of_between prime_38 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_40 : primeAt 40 = 179 :=
  primeAt_next_gap_of_between prime_39 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_41 : primeAt 41 = 181 :=
  primeAt_next_gap_of_between prime_40 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_42 : primeAt 42 = 191 :=
  primeAt_next_gap_of_between prime_41 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_43 : primeAt 43 = 193 :=
  primeAt_next_gap_of_between prime_42 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_44 : primeAt 44 = 197 :=
  primeAt_next_gap_of_between prime_43 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_45 : primeAt 45 = 199 :=
  primeAt_next_gap_of_between prime_44 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_46 : primeAt 46 = 211 :=
  primeAt_next_gap_of_between prime_45 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_47 : primeAt 47 = 223 :=
  primeAt_next_gap_of_between prime_46 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_48 : primeAt 48 = 227 :=
  primeAt_next_gap_of_between prime_47 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_49 : primeAt 49 = 229 :=
  primeAt_next_gap_of_between prime_48 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_50 : primeAt 50 = 233 :=
  primeAt_next_gap_of_between prime_49 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_51 : primeAt 51 = 239 :=
  primeAt_next_gap_of_between prime_50 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_52 : primeAt 52 = 241 :=
  primeAt_next_gap_of_between prime_51 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_53 : primeAt 53 = 251 :=
  primeAt_next_gap_of_between prime_52 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_54 : primeAt 54 = 257 :=
  primeAt_next_gap_of_between prime_53 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_55 : primeAt 55 = 263 :=
  primeAt_next_gap_of_between prime_54 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_56 : primeAt 56 = 269 :=
  primeAt_next_gap_of_between prime_55 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_57 : primeAt 57 = 271 :=
  primeAt_next_gap_of_between prime_56 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_58 : primeAt 58 = 277 :=
  primeAt_next_gap_of_between prime_57 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_59 : primeAt 59 = 281 :=
  primeAt_next_gap_of_between prime_58 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_60 : primeAt 60 = 283 :=
  primeAt_next_gap_of_between prime_59 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_61 : primeAt 61 = 293 :=
  primeAt_next_gap_of_between prime_60 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_62 : primeAt 62 = 307 :=
  primeAt_next_gap_of_between prime_61 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_63 : primeAt 63 = 311 :=
  primeAt_next_gap_of_between prime_62 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_64 : primeAt 64 = 313 :=
  primeAt_next_gap_of_between prime_63 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_65 : primeAt 65 = 317 :=
  primeAt_next_gap_of_between prime_64 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_66 : primeAt 66 = 331 :=
  primeAt_next_gap_of_between prime_65 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_67 : primeAt 67 = 337 :=
  primeAt_next_gap_of_between prime_66 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_68 : primeAt 68 = 347 :=
  primeAt_next_gap_of_between prime_67 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_69 : primeAt 69 = 349 :=
  primeAt_next_gap_of_between prime_68 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_70 : primeAt 70 = 353 :=
  primeAt_next_gap_of_between prime_69 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_71 : primeAt 71 = 359 :=
  primeAt_next_gap_of_between prime_70 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_72 : primeAt 72 = 367 :=
  primeAt_next_gap_of_between prime_71 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_73 : primeAt 73 = 373 :=
  primeAt_next_gap_of_between prime_72 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_74 : primeAt 74 = 379 :=
  primeAt_next_gap_of_between prime_73 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_75 : primeAt 75 = 383 :=
  primeAt_next_gap_of_between prime_74 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_76 : primeAt 76 = 389 :=
  primeAt_next_gap_of_between prime_75 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_77 : primeAt 77 = 397 :=
  primeAt_next_gap_of_between prime_76 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_78 : primeAt 78 = 401 :=
  primeAt_next_gap_of_between prime_77 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_79 : primeAt 79 = 409 :=
  primeAt_next_gap_of_between prime_78 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_80 : primeAt 80 = 419 :=
  primeAt_next_gap_of_between prime_79 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_81 : primeAt 81 = 421 :=
  primeAt_next_gap_of_between prime_80 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_82 : primeAt 82 = 431 :=
  primeAt_next_gap_of_between prime_81 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_83 : primeAt 83 = 433 :=
  primeAt_next_gap_of_between prime_82 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_84 : primeAt 84 = 439 :=
  primeAt_next_gap_of_between prime_83 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_85 : primeAt 85 = 443 :=
  primeAt_next_gap_of_between prime_84 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_86 : primeAt 86 = 449 :=
  primeAt_next_gap_of_between prime_85 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_87 : primeAt 87 = 457 :=
  primeAt_next_gap_of_between prime_86 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_88 : primeAt 88 = 461 :=
  primeAt_next_gap_of_between prime_87 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_89 : primeAt 89 = 463 :=
  primeAt_next_gap_of_between prime_88 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_90 : primeAt 90 = 467 :=
  primeAt_next_gap_of_between prime_89 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_91 : primeAt 91 = 479 :=
  primeAt_next_gap_of_between prime_90 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_92 : primeAt 92 = 487 :=
  primeAt_next_gap_of_between prime_91 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_93 : primeAt 93 = 491 :=
  primeAt_next_gap_of_between prime_92 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_94 : primeAt 94 = 499 :=
  primeAt_next_gap_of_between prime_93 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_95 : primeAt 95 = 503 :=
  primeAt_next_gap_of_between prime_94 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_96 : primeAt 96 = 509 :=
  primeAt_next_gap_of_between prime_95 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_97 : primeAt 97 = 521 :=
  primeAt_next_gap_of_between prime_96 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_98 : primeAt 98 = 523 :=
  primeAt_next_gap_of_between prime_97 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_99 : primeAt 99 = 541 :=
  primeAt_next_gap_of_between prime_98 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_100 : primeAt 100 = 547 :=
  primeAt_next_gap_of_between prime_99 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_101 : primeAt 101 = 557 :=
  primeAt_next_gap_of_between prime_100 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_102 : primeAt 102 = 563 :=
  primeAt_next_gap_of_between prime_101 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_103 : primeAt 103 = 569 :=
  primeAt_next_gap_of_between prime_102 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_104 : primeAt 104 = 571 :=
  primeAt_next_gap_of_between prime_103 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_105 : primeAt 105 = 577 :=
  primeAt_next_gap_of_between prime_104 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_106 : primeAt 106 = 587 :=
  primeAt_next_gap_of_between prime_105 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_107 : primeAt 107 = 593 :=
  primeAt_next_gap_of_between prime_106 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_108 : primeAt 108 = 599 :=
  primeAt_next_gap_of_between prime_107 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_109 : primeAt 109 = 601 :=
  primeAt_next_gap_of_between prime_108 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_110 : primeAt 110 = 607 :=
  primeAt_next_gap_of_between prime_109 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_111 : primeAt 111 = 613 :=
  primeAt_next_gap_of_between prime_110 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_112 : primeAt 112 = 617 :=
  primeAt_next_gap_of_between prime_111 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_113 : primeAt 113 = 619 :=
  primeAt_next_gap_of_between prime_112 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_114 : primeAt 114 = 631 :=
  primeAt_next_gap_of_between prime_113 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_115 : primeAt 115 = 641 :=
  primeAt_next_gap_of_between prime_114 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_116 : primeAt 116 = 643 :=
  primeAt_next_gap_of_between prime_115 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_117 : primeAt 117 = 647 :=
  primeAt_next_gap_of_between prime_116 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_118 : primeAt 118 = 653 :=
  primeAt_next_gap_of_between prime_117 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_119 : primeAt 119 = 659 :=
  primeAt_next_gap_of_between prime_118 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_120 : primeAt 120 = 661 :=
  primeAt_next_gap_of_between prime_119 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_121 : primeAt 121 = 673 :=
  primeAt_next_gap_of_between prime_120 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_122 : primeAt 122 = 677 :=
  primeAt_next_gap_of_between prime_121 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_123 : primeAt 123 = 683 :=
  primeAt_next_gap_of_between prime_122 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_124 : primeAt 124 = 691 :=
  primeAt_next_gap_of_between prime_123 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_125 : primeAt 125 = 701 :=
  primeAt_next_gap_of_between prime_124 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_126 : primeAt 126 = 709 :=
  primeAt_next_gap_of_between prime_125 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_127 : primeAt 127 = 719 :=
  primeAt_next_gap_of_between prime_126 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_128 : primeAt 128 = 727 :=
  primeAt_next_gap_of_between prime_127 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_129 : primeAt 129 = 733 :=
  primeAt_next_gap_of_between prime_128 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_130 : primeAt 130 = 739 :=
  primeAt_next_gap_of_between prime_129 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_131 : primeAt 131 = 743 :=
  primeAt_next_gap_of_between prime_130 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_132 : primeAt 132 = 751 :=
  primeAt_next_gap_of_between prime_131 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_133 : primeAt 133 = 757 :=
  primeAt_next_gap_of_between prime_132 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_134 : primeAt 134 = 761 :=
  primeAt_next_gap_of_between prime_133 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_135 : primeAt 135 = 769 :=
  primeAt_next_gap_of_between prime_134 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_136 : primeAt 136 = 773 :=
  primeAt_next_gap_of_between prime_135 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_137 : primeAt 137 = 787 :=
  primeAt_next_gap_of_between prime_136 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_138 : primeAt 138 = 797 :=
  primeAt_next_gap_of_between prime_137 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_139 : primeAt 139 = 809 :=
  primeAt_next_gap_of_between prime_138 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_140 : primeAt 140 = 811 :=
  primeAt_next_gap_of_between prime_139 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_141 : primeAt 141 = 821 :=
  primeAt_next_gap_of_between prime_140 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_142 : primeAt 142 = 823 :=
  primeAt_next_gap_of_between prime_141 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_143 : primeAt 143 = 827 :=
  primeAt_next_gap_of_between prime_142 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_144 : primeAt 144 = 829 :=
  primeAt_next_gap_of_between prime_143 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_145 : primeAt 145 = 839 :=
  primeAt_next_gap_of_between prime_144 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_146 : primeAt 146 = 853 :=
  primeAt_next_gap_of_between prime_145 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_147 : primeAt 147 = 857 :=
  primeAt_next_gap_of_between prime_146 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_148 : primeAt 148 = 859 :=
  primeAt_next_gap_of_between prime_147 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_149 : primeAt 149 = 863 :=
  primeAt_next_gap_of_between prime_148 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_150 : primeAt 150 = 877 :=
  primeAt_next_gap_of_between prime_149 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_151 : primeAt 151 = 881 :=
  primeAt_next_gap_of_between prime_150 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_152 : primeAt 152 = 883 :=
  primeAt_next_gap_of_between prime_151 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_153 : primeAt 153 = 887 :=
  primeAt_next_gap_of_between prime_152 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_154 : primeAt 154 = 907 :=
  primeAt_next_gap_of_between prime_153 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_155 : primeAt 155 = 911 :=
  primeAt_next_gap_of_between prime_154 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_156 : primeAt 156 = 919 :=
  primeAt_next_gap_of_between prime_155 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_157 : primeAt 157 = 929 :=
  primeAt_next_gap_of_between prime_156 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_158 : primeAt 158 = 937 :=
  primeAt_next_gap_of_between prime_157 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_159 : primeAt 159 = 941 :=
  primeAt_next_gap_of_between prime_158 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_160 : primeAt 160 = 947 :=
  primeAt_next_gap_of_between prime_159 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_161 : primeAt 161 = 953 :=
  primeAt_next_gap_of_between prime_160 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_162 : primeAt 162 = 967 :=
  primeAt_next_gap_of_between prime_161 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_163 : primeAt 163 = 971 :=
  primeAt_next_gap_of_between prime_162 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_164 : primeAt 164 = 977 :=
  primeAt_next_gap_of_between prime_163 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_165 : primeAt 165 = 983 :=
  primeAt_next_gap_of_between prime_164 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_166 : primeAt 166 = 991 :=
  primeAt_next_gap_of_between prime_165 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_167 : primeAt 167 = 997 :=
  primeAt_next_gap_of_between prime_166 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_168 : primeAt 168 = 1009 :=
  primeAt_next_gap_of_between prime_167 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_169 : primeAt 169 = 1013 :=
  primeAt_next_gap_of_between prime_168 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_170 : primeAt 170 = 1019 :=
  primeAt_next_gap_of_between prime_169 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_171 : primeAt 171 = 1021 :=
  primeAt_next_gap_of_between prime_170 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_172 : primeAt 172 = 1031 :=
  primeAt_next_gap_of_between prime_171 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_173 : primeAt 173 = 1033 :=
  primeAt_next_gap_of_between prime_172 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_174 : primeAt 174 = 1039 :=
  primeAt_next_gap_of_between prime_173 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_175 : primeAt 175 = 1049 :=
  primeAt_next_gap_of_between prime_174 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_176 : primeAt 176 = 1051 :=
  primeAt_next_gap_of_between prime_175 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_177 : primeAt 177 = 1061 :=
  primeAt_next_gap_of_between prime_176 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_178 : primeAt 178 = 1063 :=
  primeAt_next_gap_of_between prime_177 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_179 : primeAt 179 = 1069 :=
  primeAt_next_gap_of_between prime_178 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_180 : primeAt 180 = 1087 :=
  primeAt_next_gap_of_between prime_179 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_181 : primeAt 181 = 1091 :=
  primeAt_next_gap_of_between prime_180 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_182 : primeAt 182 = 1093 :=
  primeAt_next_gap_of_between prime_181 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_183 : primeAt 183 = 1097 :=
  primeAt_next_gap_of_between prime_182 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_184 : primeAt 184 = 1103 :=
  primeAt_next_gap_of_between prime_183 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_185 : primeAt 185 = 1109 :=
  primeAt_next_gap_of_between prime_184 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_186 : primeAt 186 = 1117 :=
  primeAt_next_gap_of_between prime_185 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

theorem prime_187 : primeAt 187 = 1123 :=
  primeAt_next_gap_of_between prime_186 (by norm_num1) (by decide) (by
    intro n hp hq
    interval_cases n <;> norm_num1)

end JacobsthalH188



namespace JacobsthalH188

open JacobsthalLean JacobsthalFormal

def wheel : ℕ := 105

/-- The successive counts in the first `count` positions after `start`, including zero. -/
def prefixFrom (q start : ℕ) : (count acc : ℕ) → List ℕ
  | 0, acc => [acc]
  | n + 1, acc => acc :: prefixFrom q (start + 1) n
      (acc + if intCoprime ((start : ℤ) + 1) q then 1 else 0)

private theorem prefixFrom_length (q start count acc : ℕ) :
    (prefixFrom q start count acc).length = count + 1 := by
  induction count generalizing start acc with
  | zero => rfl
  | succ _ ih => simp [prefixFrom, ih]

private theorem prefixFrom_get (q start count acc i : ℕ)
    (hi : i < (prefixFrom q start count acc).length) :
    (prefixFrom q start count acc)[i] = acc + coprimeCount q (start : ℤ) i := by
  induction count generalizing start acc i with
  | zero =>
    have : i = 0 := by simpa [prefixFrom] using hi
    subst i
    simp [prefixFrom, coprimeCount_zero]
  | succ n ih =>
    cases i with
    | zero => simp [prefixFrom, coprimeCount_zero]
    | succ i =>
      simp only [prefixFrom, List.getElem_cons_succ]
      rw [ih]
      rw [show i + 1 = 1 + i by omega, coprimeCount_add, coprimeCount_succ,
        coprimeCount_zero]
      simp [Nat.cast_add, add_assoc]

private def wheelPrefix : List ℕ := prefixFrom wheel 0 (2 * wheel) 0

/-- Counts for all translates modulo the wheel, by subtracting two prefix counts. -/
def wheelWindows (r : ℕ) : List ℕ :=
  List.zipWith (· - ·) (wheelPrefix.drop r) (wheelPrefix.take wheel)

private theorem wheelWindow_mem (a r : ℕ) (ha : a < wheel) (hr : r < wheel) :
    coprimeCount wheel (a : ℤ) r ∈ wheelWindows r := by
  have hlen : wheelPrefix.length = 2 * wheel + 1 := by
    simp [wheelPrefix, prefixFrom_length]
  have hi : a < (wheelWindows r).length := by
    simp only [wheelWindows, List.length_zipWith, List.length_drop, List.length_take, hlen]
    omega
  have he : (wheelWindows r)[a] = coprimeCount wheel (a : ℤ) r := by
    simp only [wheelWindows, List.getElem_zipWith, List.getElem_drop, List.getElem_take,
      wheelPrefix, prefixFrom_get, Nat.cast_zero, zero_add]
    rw [show r + a = a + r by omega, coprimeCount_add]
    simp
  rw [← he]
  exact List.getElem_mem _

def checkWheelLower (r v : ℕ) : Bool := (wheelWindows r).all (fun c => v ≤ c)

def checkWheelUpper (r v : ℕ) : Bool := (wheelWindows r).all (fun c => c ≤ v)

theorem wheel_lower {r v : ℕ} (hr : r < wheel) (h : checkWheelLower r v = true) :
    Lower wheel r v := by
  apply (lower_iff_residues (by decide : 0 < wheel)).mpr
  intro a ha
  simpa [checkWheelLower] using
    (List.all_eq_true.mp h _ (wheelWindow_mem a r ha hr))

theorem wheel_upper {r v : ℕ} (hr : r < wheel) (h : checkWheelUpper r v = true) :
    Upper wheel r v := by
  apply (upper_iff_residues (by decide : 0 < wheel)).mpr
  intro a ha
  simpa [checkWheelUpper] using
    (List.all_eq_true.mp h _ (wheelWindow_mem a r ha hr))

end JacobsthalH188






namespace JacobsthalH188

open JacobsthalLean JacobsthalFormal

private theorem wheel_eq : oddPrimorial 4 = wheel := by
  rw [oddPrimorial_succ (x := 3) (by decide), oddPrimorial_succ (x := 2) (by decide),
      oddPrimorial_succ (x := 1) (by decide), oddPrimorial_one]
  norm_num [prime_3, prime_2, prime_1, wheel]

private theorem wheel_totient : coprimeCount wheel 0 wheel = 48 := by
  rw [coprimeCount_period_totient]
  decide +kernel

theorem lower_base (n l : ℕ) (h : Lower wheel (n % wheel) l) :
    Lower (oddPrimorial 4) n (n / wheel * 48 + l) := by
  rw [wheel_eq]
  simpa only [wheel_totient] using lower_period_extension h

theorem upper_base (n u : ℕ) (h : Upper wheel (n % wheel) u) :
    Upper (oddPrimorial 4) n (n / wheel * 48 + u) := by
  rw [wheel_eq]
  simpa only [wheel_totient] using upper_period_extension h

theorem lower_step (k p n l u : ℕ) (hk : 0 < k) (hp : primeAt k = p)
    (hl : Lower (oddPrimorial k) n l)
    (hu : Upper (oddPrimorial k) ((n + p - 1) / p) u) :
    Lower (oddPrimorial (k + 1)) n (l - u) := by
  subst p
  rw [oddPrimorial_succ hk]
  exact lower_delete _ _ _ _ _ (primeAt_prime k) (primeAt_coprime_oddPrimorial k) hl hu

theorem upper_step (k p n u l : ℕ) (hk : 0 < k) (hp : primeAt k = p)
    (hu : Upper (oddPrimorial k) n u)
    (hl : Lower (oddPrimorial k) (n / p) l) :
    Upper (oddPrimorial (k + 1)) n (u - l) := by
  subst p
  rw [oddPrimorial_succ hk]
  exact upper_delete _ _ _ _ _ (primeAt_prime k) (primeAt_coprime_oddPrimorial k) hu hl

end JacobsthalH188


namespace JacobsthalH188
open JacobsthalFormal
set_option maxRecDepth 65536
set_option maxHeartbeats 2000000
private theorem s0_4_11970 : Lower (oddPrimorial 4) 11970 5472 :=
  lower_base 11970 0 (wheel_lower (by decide) (by decide +kernel))
private theorem s1_4_1089 : Upper (oddPrimorial 4) 1089 499 :=
  upper_base 1089 19 (wheel_upper (by decide) (by decide +kernel))
private theorem s0_5_11970 : Lower (oddPrimorial 5) 11970 4973 :=
  lower_step 4 11 11970 5472 499 (by decide) prime_4 s0_4_11970 s1_4_1089
private theorem s1_4_921 : Upper (oddPrimorial 4) 921 423 :=
  upper_base 921 39 (wheel_upper (by decide) (by decide +kernel))
private theorem s0_4_83 : Lower (oddPrimorial 4) 83 36 :=
  lower_base 83 36 (wheel_lower (by decide) (by decide +kernel))
private theorem s1_5_921 : Upper (oddPrimorial 5) 921 387 :=
  upper_step 4 11 921 423 36 (by decide) prime_4 s1_4_921 s0_4_83
private theorem s0_6_11970 : Lower (oddPrimorial 6) 11970 4586 :=
  lower_step 5 13 11970 4973 387 (by decide) prime_5 s0_5_11970 s1_5_921
private theorem s1_4_705 : Upper (oddPrimorial 4) 705 324 :=
  upper_base 705 36 (wheel_upper (by decide) (by decide +kernel))
private theorem s0_4_64 : Lower (oddPrimorial 4) 64 28 :=
  lower_base 64 28 (wheel_lower (by decide) (by decide +kernel))
private theorem s1_5_705 : Upper (oddPrimorial 5) 705 296 :=
  upper_step 4 11 705 324 28 (by decide) prime_4 s1_4_705 s0_4_64
private theorem s0_4_54 : Lower (oddPrimorial 4) 54 23 :=
  lower_base 54 23 (wheel_lower (by decide) (by decide +kernel))
private theorem s1_4_5 : Upper (oddPrimorial 4) 5 4 :=
  upper_base 5 4 (wheel_upper (by decide) (by decide +kernel))
private theorem s0_5_54 : Lower (oddPrimorial 5) 54 19 :=
  lower_step 4 11 54 23 4 (by decide) prime_4 s0_4_54 s1_4_5
private theorem s1_6_705 : Upper (oddPrimorial 6) 705 277 :=
  upper_step 5 13 705 296 19 (by decide) prime_5 s1_5_705 s0_5_54
private theorem s0_7_11970 : Lower (oddPrimorial 7) 11970 4309 :=
  lower_step 6 17 11970 4586 277 (by decide) prime_6 s0_6_11970 s1_6_705
private theorem s1_4_630 : Upper (oddPrimorial 4) 630 288 :=
  upper_base 630 0 (wheel_upper (by decide) (by decide +kernel))
private theorem s0_4_57 : Lower (oddPrimorial 4) 57 24 :=
  lower_base 57 24 (wheel_lower (by decide) (by decide +kernel))
private theorem s1_5_630 : Upper (oddPrimorial 5) 630 264 :=
  upper_step 4 11 630 288 24 (by decide) prime_4 s1_4_630 s0_4_57
private theorem s0_4_48 : Lower (oddPrimorial 4) 48 21 :=
  lower_base 48 21 (wheel_lower (by decide) (by decide +kernel))
private theorem s0_5_48 : Lower (oddPrimorial 5) 48 17 :=
  lower_step 4 11 48 21 4 (by decide) prime_4 s0_4_48 s1_4_5
private theorem s1_6_630 : Upper (oddPrimorial 6) 630 247 :=
  upper_step 5 13 630 264 17 (by decide) prime_5 s1_5_630 s0_5_48
private theorem s0_4_37 : Lower (oddPrimorial 4) 37 15 :=
  lower_base 37 15 (wheel_lower (by decide) (by decide +kernel))
private theorem s1_4_4 : Upper (oddPrimorial 4) 4 3 :=
  upper_base 4 3 (wheel_upper (by decide) (by decide +kernel))
private theorem s0_5_37 : Lower (oddPrimorial 5) 37 12 :=
  lower_step 4 11 37 15 3 (by decide) prime_4 s0_4_37 s1_4_4
private theorem s1_4_3 : Upper (oddPrimorial 4) 3 2 :=
  upper_base 3 2 (wheel_upper (by decide) (by decide +kernel))
private theorem s1_5_3 : Upper (oddPrimorial 5) 3 2 :=
  upper_divisor_mono (oddPrimorial_dvd (by decide : 4 ≤ 5)) s1_4_3
private theorem s0_6_37 : Lower (oddPrimorial 6) 37 10 :=
  lower_step 5 13 37 12 2 (by decide) prime_5 s0_5_37 s1_5_3
private theorem s1_7_630 : Upper (oddPrimorial 7) 630 237 :=
  upper_step 6 17 630 247 10 (by decide) prime_6 s1_6_630 s0_6_37
private theorem s0_8_11970 : Lower (oddPrimorial 8) 11970 4072 :=
  lower_step 7 19 11970 4309 237 (by decide) prime_7 s0_7_11970 s1_7_630
private theorem s1_4_521 : Upper (oddPrimorial 4) 521 240 :=
  upper_base 521 48 (wheel_upper (by decide) (by decide +kernel))
private theorem s0_4_47 : Lower (oddPrimorial 4) 47 20 :=
  lower_base 47 20 (wheel_lower (by decide) (by decide +kernel))
private theorem s1_5_521 : Upper (oddPrimorial 5) 521 220 :=
  upper_step 4 11 521 240 20 (by decide) prime_4 s1_4_521 s0_4_47
private theorem s0_4_40 : Lower (oddPrimorial 4) 40 17 :=
  lower_base 40 17 (wheel_lower (by decide) (by decide +kernel))
private theorem s0_5_40 : Lower (oddPrimorial 5) 40 14 :=
  lower_step 4 11 40 17 3 (by decide) prime_4 s0_4_40 s1_4_4
private theorem s1_6_521 : Upper (oddPrimorial 6) 521 206 :=
  upper_step 5 13 521 220 14 (by decide) prime_5 s1_5_521 s0_5_40
private theorem s0_4_30 : Lower (oddPrimorial 4) 30 12 :=
  lower_base 30 12 (wheel_lower (by decide) (by decide +kernel))
private theorem s0_5_30 : Lower (oddPrimorial 5) 30 10 :=
  lower_step 4 11 30 12 2 (by decide) prime_4 s0_4_30 s1_4_3
private theorem s0_6_30 : Lower (oddPrimorial 6) 30 8 :=
  lower_step 5 13 30 10 2 (by decide) prime_5 s0_5_30 s1_5_3
private theorem s1_7_521 : Upper (oddPrimorial 7) 521 198 :=
  upper_step 6 17 521 206 8 (by decide) prime_6 s1_6_521 s0_6_30
private theorem s0_4_27 : Lower (oddPrimorial 4) 27 11 :=
  lower_base 27 11 (wheel_lower (by decide) (by decide +kernel))
private theorem s0_5_27 : Lower (oddPrimorial 5) 27 9 :=
  lower_step 4 11 27 11 2 (by decide) prime_4 s0_4_27 s1_4_3
private theorem s0_6_27 : Lower (oddPrimorial 6) 27 7 :=
  lower_step 5 13 27 9 2 (by decide) prime_5 s0_5_27 s1_5_3
private theorem s1_4_2 : Upper (oddPrimorial 4) 2 2 :=
  upper_base 2 2 (wheel_upper (by decide) (by decide +kernel))
private theorem s1_6_2 : Upper (oddPrimorial 6) 2 2 :=
  upper_divisor_mono (oddPrimorial_dvd (by decide : 4 ≤ 6)) s1_4_2
private theorem s0_7_27 : Lower (oddPrimorial 7) 27 5 :=
  lower_step 6 17 27 7 2 (by decide) prime_6 s0_6_27 s1_6_2
private theorem s1_8_521 : Upper (oddPrimorial 8) 521 193 :=
  upper_step 7 19 521 198 5 (by decide) prime_7 s1_7_521 s0_7_27
private theorem s0_9_11970 : Lower (oddPrimorial 9) 11970 3879 :=
  lower_step 8 23 11970 4072 193 (by decide) prime_8 s0_8_11970 s1_8_521
private theorem s1_4_413 : Upper (oddPrimorial 4) 413 190 :=
  upper_base 413 46 (wheel_upper (by decide) (by decide +kernel))
private theorem s1_5_413 : Upper (oddPrimorial 5) 413 175 :=
  upper_step 4 11 413 190 15 (by decide) prime_4 s1_4_413 s0_4_37
private theorem s0_4_31 : Lower (oddPrimorial 4) 31 12 :=
  lower_base 31 12 (wheel_lower (by decide) (by decide +kernel))
private theorem s0_5_31 : Lower (oddPrimorial 5) 31 10 :=
  lower_step 4 11 31 12 2 (by decide) prime_4 s0_4_31 s1_4_3
private theorem s1_6_413 : Upper (oddPrimorial 6) 413 165 :=
  upper_step 5 13 413 175 10 (by decide) prime_5 s1_5_413 s0_5_31
private theorem s0_4_24 : Lower (oddPrimorial 4) 24 9 :=
  lower_base 24 9 (wheel_lower (by decide) (by decide +kernel))
private theorem s0_5_24 : Lower (oddPrimorial 5) 24 7 :=
  lower_step 4 11 24 9 2 (by decide) prime_4 s0_4_24 s1_4_3
private theorem s1_5_2 : Upper (oddPrimorial 5) 2 2 :=
  upper_divisor_mono (oddPrimorial_dvd (by decide : 4 ≤ 5)) s1_4_2
private theorem s0_6_24 : Lower (oddPrimorial 6) 24 5 :=
  lower_step 5 13 24 7 2 (by decide) prime_5 s0_5_24 s1_5_2
private theorem s1_7_413 : Upper (oddPrimorial 7) 413 160 :=
  upper_step 6 17 413 165 5 (by decide) prime_6 s1_6_413 s0_6_24
private theorem s0_4_21 : Lower (oddPrimorial 4) 21 8 :=
  lower_base 21 8 (wheel_lower (by decide) (by decide +kernel))
private theorem s0_5_21 : Lower (oddPrimorial 5) 21 6 :=
  lower_step 4 11 21 8 2 (by decide) prime_4 s0_4_21 s1_4_2
private theorem s0_6_21 : Lower (oddPrimorial 6) 21 4 :=
  lower_step 5 13 21 6 2 (by decide) prime_5 s0_5_21 s1_5_2
private theorem s0_7_21 : Lower (oddPrimorial 7) 21 2 :=
  lower_step 6 17 21 4 2 (by decide) prime_6 s0_6_21 s1_6_2
private theorem s1_8_413 : Upper (oddPrimorial 8) 413 158 :=
  upper_step 7 19 413 160 2 (by decide) prime_7 s1_7_413 s0_7_21
private theorem s1_9_413 : Upper (oddPrimorial 9) 413 158 :=
  upper_divisor_mono (oddPrimorial_dvd (by decide : 8 ≤ 9)) s1_8_413
private theorem s0_10_11970 : Lower (oddPrimorial 10) 11970 3721 :=
  lower_step 9 29 11970 3879 158 (by decide) prime_9 s0_9_11970 s1_9_413
private theorem s1_4_387 : Upper (oddPrimorial 4) 387 178 :=
  upper_base 387 34 (wheel_upper (by decide) (by decide +kernel))
private theorem s0_4_35 : Lower (oddPrimorial 4) 35 15 :=
  lower_base 35 15 (wheel_lower (by decide) (by decide +kernel))
private theorem s1_5_387 : Upper (oddPrimorial 5) 387 163 :=
  upper_step 4 11 387 178 15 (by decide) prime_4 s1_4_387 s0_4_35
private theorem s0_4_29 : Lower (oddPrimorial 4) 29 12 :=
  lower_base 29 12 (wheel_lower (by decide) (by decide +kernel))
private theorem s0_5_29 : Lower (oddPrimorial 5) 29 10 :=
  lower_step 4 11 29 12 2 (by decide) prime_4 s0_4_29 s1_4_3
private theorem s1_6_387 : Upper (oddPrimorial 6) 387 153 :=
  upper_step 5 13 387 163 10 (by decide) prime_5 s1_5_387 s0_5_29
private theorem s0_4_22 : Lower (oddPrimorial 4) 22 9 :=
  lower_base 22 9 (wheel_lower (by decide) (by decide +kernel))
private theorem s0_5_22 : Lower (oddPrimorial 5) 22 7 :=
  lower_step 4 11 22 9 2 (by decide) prime_4 s0_4_22 s1_4_2
private theorem s0_6_22 : Lower (oddPrimorial 6) 22 5 :=
  lower_step 5 13 22 7 2 (by decide) prime_5 s0_5_22 s1_5_2
private theorem s1_7_387 : Upper (oddPrimorial 7) 387 148 :=
  upper_step 6 17 387 153 5 (by decide) prime_6 s1_6_387 s0_6_22
private theorem s0_4_20 : Lower (oddPrimorial 4) 20 8 :=
  lower_base 20 8 (wheel_lower (by decide) (by decide +kernel))
private theorem s0_5_20 : Lower (oddPrimorial 5) 20 6 :=
  lower_step 4 11 20 8 2 (by decide) prime_4 s0_4_20 s1_4_2
private theorem s0_6_20 : Lower (oddPrimorial 6) 20 4 :=
  lower_step 5 13 20 6 2 (by decide) prime_5 s0_5_20 s1_5_2
private theorem s0_7_20 : Lower (oddPrimorial 7) 20 2 :=
  lower_step 6 17 20 4 2 (by decide) prime_6 s0_6_20 s1_6_2
private theorem s1_8_387 : Upper (oddPrimorial 8) 387 146 :=
  upper_step 7 19 387 148 2 (by decide) prime_7 s1_7_387 s0_7_20
private theorem s1_10_387 : Upper (oddPrimorial 10) 387 146 :=
  upper_divisor_mono (oddPrimorial_dvd (by decide : 8 ≤ 10)) s1_8_387
private theorem s0_11_11970 : Lower (oddPrimorial 11) 11970 3575 :=
  lower_step 10 31 11970 3721 146 (by decide) prime_10 s0_10_11970 s1_10_387
private theorem s1_4_324 : Upper (oddPrimorial 4) 324 150 :=
  upper_base 324 6 (wheel_upper (by decide) (by decide +kernel))
private theorem s1_5_324 : Upper (oddPrimorial 5) 324 138 :=
  upper_step 4 11 324 150 12 (by decide) prime_4 s1_4_324 s0_4_29
private theorem s1_6_324 : Upper (oddPrimorial 6) 324 131 :=
  upper_step 5 13 324 138 7 (by decide) prime_5 s1_5_324 s0_5_24
private theorem s0_4_19 : Lower (oddPrimorial 4) 19 7 :=
  lower_base 19 7 (wheel_lower (by decide) (by decide +kernel))
private theorem s0_5_19 : Lower (oddPrimorial 5) 19 5 :=
  lower_step 4 11 19 7 2 (by decide) prime_4 s0_4_19 s1_4_2
private theorem s0_6_19 : Lower (oddPrimorial 6) 19 3 :=
  lower_step 5 13 19 5 2 (by decide) prime_5 s0_5_19 s1_5_2
private theorem s1_7_324 : Upper (oddPrimorial 7) 324 128 :=
  upper_step 6 17 324 131 3 (by decide) prime_6 s1_6_324 s0_6_19
private theorem s0_4_17 : Lower (oddPrimorial 4) 17 6 :=
  lower_base 17 6 (wheel_lower (by decide) (by decide +kernel))
private theorem s0_5_17 : Lower (oddPrimorial 5) 17 4 :=
  lower_step 4 11 17 6 2 (by decide) prime_4 s0_4_17 s1_4_2
private theorem s0_6_17 : Lower (oddPrimorial 6) 17 2 :=
  lower_step 5 13 17 4 2 (by decide) prime_5 s0_5_17 s1_5_2
private theorem s1_4_1 : Upper (oddPrimorial 4) 1 1 :=
  upper_base 1 1 (wheel_upper (by decide) (by decide +kernel))
private theorem s1_6_1 : Upper (oddPrimorial 6) 1 1 :=
  upper_divisor_mono (oddPrimorial_dvd (by decide : 4 ≤ 6)) s1_4_1
private theorem s0_7_17 : Lower (oddPrimorial 7) 17 1 :=
  lower_step 6 17 17 2 1 (by decide) prime_6 s0_6_17 s1_6_1
private theorem s1_8_324 : Upper (oddPrimorial 8) 324 127 :=
  upper_step 7 19 324 128 1 (by decide) prime_7 s1_7_324 s0_7_17
private theorem s1_11_324 : Upper (oddPrimorial 11) 324 127 :=
  upper_divisor_mono (oddPrimorial_dvd (by decide : 8 ≤ 11)) s1_8_324
private theorem s0_12_11970 : Lower (oddPrimorial 12) 11970 3448 :=
  lower_step 11 37 11970 3575 127 (by decide) prime_11 s0_11_11970 s1_11_324
private theorem s1_4_292 : Upper (oddPrimorial 4) 292 135 :=
  upper_base 292 39 (wheel_upper (by decide) (by decide +kernel))
private theorem s0_4_26 : Lower (oddPrimorial 4) 26 10 :=
  lower_base 26 10 (wheel_lower (by decide) (by decide +kernel))
private theorem s1_5_292 : Upper (oddPrimorial 5) 292 125 :=
  upper_step 4 11 292 135 10 (by decide) prime_4 s1_4_292 s0_4_26
private theorem s1_6_292 : Upper (oddPrimorial 6) 292 118 :=
  upper_step 5 13 292 125 7 (by decide) prime_5 s1_5_292 s0_5_22
private theorem s1_7_292 : Upper (oddPrimorial 7) 292 116 :=
  upper_step 6 17 292 118 2 (by decide) prime_6 s1_6_292 s0_6_17
private theorem s0_4_15 : Lower (oddPrimorial 4) 15 6 :=
  lower_base 15 6 (wheel_lower (by decide) (by decide +kernel))
private theorem s0_5_15 : Lower (oddPrimorial 5) 15 4 :=
  lower_step 4 11 15 6 2 (by decide) prime_4 s0_4_15 s1_4_2
private theorem s0_6_15 : Lower (oddPrimorial 6) 15 2 :=
  lower_step 5 13 15 4 2 (by decide) prime_5 s0_5_15 s1_5_2
private theorem s0_7_15 : Lower (oddPrimorial 7) 15 1 :=
  lower_step 6 17 15 2 1 (by decide) prime_6 s0_6_15 s1_6_1
private theorem s1_8_292 : Upper (oddPrimorial 8) 292 115 :=
  upper_step 7 19 292 116 1 (by decide) prime_7 s1_7_292 s0_7_15
private theorem s1_12_292 : Upper (oddPrimorial 12) 292 115 :=
  upper_divisor_mono (oddPrimorial_dvd (by decide : 8 ≤ 12)) s1_8_292
private theorem s0_13_11970 : Lower (oddPrimorial 13) 11970 3333 :=
  lower_step 12 41 11970 3448 115 (by decide) prime_12 s0_12_11970 s1_12_292
private theorem s1_4_279 : Upper (oddPrimorial 4) 279 129 :=
  upper_base 279 33 (wheel_upper (by decide) (by decide +kernel))
private theorem s0_4_25 : Lower (oddPrimorial 4) 25 10 :=
  lower_base 25 10 (wheel_lower (by decide) (by decide +kernel))
private theorem s1_5_279 : Upper (oddPrimorial 5) 279 119 :=
  upper_step 4 11 279 129 10 (by decide) prime_4 s1_4_279 s0_4_25
private theorem s1_6_279 : Upper (oddPrimorial 6) 279 113 :=
  upper_step 5 13 279 119 6 (by decide) prime_5 s1_5_279 s0_5_21
private theorem s0_4_16 : Lower (oddPrimorial 4) 16 6 :=
  lower_base 16 6 (wheel_lower (by decide) (by decide +kernel))
private theorem s0_5_16 : Lower (oddPrimorial 5) 16 4 :=
  lower_step 4 11 16 6 2 (by decide) prime_4 s0_4_16 s1_4_2
private theorem s0_6_16 : Lower (oddPrimorial 6) 16 2 :=
  lower_step 5 13 16 4 2 (by decide) prime_5 s0_5_16 s1_5_2
private theorem s1_7_279 : Upper (oddPrimorial 7) 279 111 :=
  upper_step 6 17 279 113 2 (by decide) prime_6 s1_6_279 s0_6_16
private theorem s1_13_279 : Upper (oddPrimorial 13) 279 111 :=
  upper_divisor_mono (oddPrimorial_dvd (by decide : 7 ≤ 13)) s1_7_279
private theorem s0_14_11970 : Lower (oddPrimorial 14) 11970 3222 :=
  lower_step 13 43 11970 3333 111 (by decide) prime_13 s0_13_11970 s1_13_279
private theorem s1_4_255 : Upper (oddPrimorial 4) 255 118 :=
  upper_base 255 22 (wheel_upper (by decide) (by decide +kernel))
private theorem s0_4_23 : Lower (oddPrimorial 4) 23 9 :=
  lower_base 23 9 (wheel_lower (by decide) (by decide +kernel))
private theorem s1_5_255 : Upper (oddPrimorial 5) 255 109 :=
  upper_step 4 11 255 118 9 (by decide) prime_4 s1_4_255 s0_4_23
private theorem s1_6_255 : Upper (oddPrimorial 6) 255 104 :=
  upper_step 5 13 255 109 5 (by decide) prime_5 s1_5_255 s0_5_19
private theorem s1_7_255 : Upper (oddPrimorial 7) 255 102 :=
  upper_step 6 17 255 104 2 (by decide) prime_6 s1_6_255 s0_6_15
private theorem s1_14_255 : Upper (oddPrimorial 14) 255 102 :=
  upper_divisor_mono (oddPrimorial_dvd (by decide : 7 ≤ 14)) s1_7_255
private theorem s0_15_11970 : Lower (oddPrimorial 15) 11970 3120 :=
  lower_step 14 47 11970 3222 102 (by decide) prime_14 s0_14_11970 s1_14_255
private theorem s1_4_226 : Upper (oddPrimorial 4) 226 105 :=
  upper_base 226 9 (wheel_upper (by decide) (by decide +kernel))
private theorem s1_5_226 : Upper (oddPrimorial 5) 226 97 :=
  upper_step 4 11 226 105 8 (by decide) prime_4 s1_4_226 s0_4_20
private theorem s1_6_226 : Upper (oddPrimorial 6) 226 93 :=
  upper_step 5 13 226 97 4 (by decide) prime_5 s1_5_226 s0_5_17
private theorem s0_4_13 : Lower (oddPrimorial 4) 13 4 :=
  lower_base 13 4 (wheel_lower (by decide) (by decide +kernel))
private theorem s0_5_13 : Lower (oddPrimorial 5) 13 2 :=
  lower_step 4 11 13 4 2 (by decide) prime_4 s0_4_13 s1_4_2
private theorem s1_5_1 : Upper (oddPrimorial 5) 1 1 :=
  upper_divisor_mono (oddPrimorial_dvd (by decide : 4 ≤ 5)) s1_4_1
private theorem s0_6_13 : Lower (oddPrimorial 6) 13 1 :=
  lower_step 5 13 13 2 1 (by decide) prime_5 s0_5_13 s1_5_1
private theorem s1_7_226 : Upper (oddPrimorial 7) 226 92 :=
  upper_step 6 17 226 93 1 (by decide) prime_6 s1_6_226 s0_6_13
private theorem s1_15_226 : Upper (oddPrimorial 15) 226 92 :=
  upper_divisor_mono (oddPrimorial_dvd (by decide : 7 ≤ 15)) s1_7_226
private theorem s0_16_11970 : Lower (oddPrimorial 16) 11970 3028 :=
  lower_step 15 53 11970 3120 92 (by decide) prime_15 s0_15_11970 s1_15_226
private theorem s1_4_203 : Upper (oddPrimorial 4) 203 94 :=
  upper_base 203 46 (wheel_upper (by decide) (by decide +kernel))
private theorem s0_4_18 : Lower (oddPrimorial 4) 18 7 :=
  lower_base 18 7 (wheel_lower (by decide) (by decide +kernel))
private theorem s1_5_203 : Upper (oddPrimorial 5) 203 87 :=
  upper_step 4 11 203 94 7 (by decide) prime_4 s1_4_203 s0_4_18
private theorem s1_6_203 : Upper (oddPrimorial 6) 203 83 :=
  upper_step 5 13 203 87 4 (by decide) prime_5 s1_5_203 s0_5_15
private theorem s0_4_11 : Lower (oddPrimorial 4) 11 3 :=
  lower_base 11 3 (wheel_lower (by decide) (by decide +kernel))
private theorem s0_5_11 : Lower (oddPrimorial 5) 11 2 :=
  lower_step 4 11 11 3 1 (by decide) prime_4 s0_4_11 s1_4_1
private theorem s0_6_11 : Lower (oddPrimorial 6) 11 1 :=
  lower_step 5 13 11 2 1 (by decide) prime_5 s0_5_11 s1_5_1
private theorem s1_7_203 : Upper (oddPrimorial 7) 203 82 :=
  upper_step 6 17 203 83 1 (by decide) prime_6 s1_6_203 s0_6_11
private theorem s1_16_203 : Upper (oddPrimorial 16) 203 82 :=
  upper_divisor_mono (oddPrimorial_dvd (by decide : 7 ≤ 16)) s1_7_203
private theorem s0_17_11970 : Lower (oddPrimorial 17) 11970 2946 :=
  lower_step 16 59 11970 3028 82 (by decide) prime_16 s0_16_11970 s1_16_203
private theorem s1_4_197 : Upper (oddPrimorial 4) 197 92 :=
  upper_base 197 44 (wheel_upper (by decide) (by decide +kernel))
private theorem s1_5_197 : Upper (oddPrimorial 5) 197 86 :=
  upper_step 4 11 197 92 6 (by decide) prime_4 s1_4_197 s0_4_17
private theorem s1_6_197 : Upper (oddPrimorial 6) 197 82 :=
  upper_step 5 13 197 86 4 (by decide) prime_5 s1_5_197 s0_5_15
private theorem s1_7_197 : Upper (oddPrimorial 7) 197 81 :=
  upper_step 6 17 197 82 1 (by decide) prime_6 s1_6_197 s0_6_11
private theorem s1_17_197 : Upper (oddPrimorial 17) 197 81 :=
  upper_divisor_mono (oddPrimorial_dvd (by decide : 7 ≤ 17)) s1_7_197
private theorem s0_18_11970 : Lower (oddPrimorial 18) 11970 2865 :=
  lower_step 17 61 11970 2946 81 (by decide) prime_17 s0_17_11970 s1_17_197
private theorem s1_4_179 : Upper (oddPrimorial 4) 179 84 :=
  upper_base 179 36 (wheel_upper (by decide) (by decide +kernel))
private theorem s1_5_179 : Upper (oddPrimorial 5) 179 78 :=
  upper_step 4 11 179 84 6 (by decide) prime_4 s1_4_179 s0_4_16
private theorem s1_6_179 : Upper (oddPrimorial 6) 179 76 :=
  upper_step 5 13 179 78 2 (by decide) prime_5 s1_5_179 s0_5_13
private theorem s1_18_179 : Upper (oddPrimorial 18) 179 76 :=
  upper_divisor_mono (oddPrimorial_dvd (by decide : 6 ≤ 18)) s1_6_179
private theorem s0_19_11970 : Lower (oddPrimorial 19) 11970 2789 :=
  lower_step 18 67 11970 2865 76 (by decide) prime_18 s0_18_11970 s1_18_179
private theorem s1_4_169 : Upper (oddPrimorial 4) 169 79 :=
  upper_base 169 31 (wheel_upper (by decide) (by decide +kernel))
private theorem s1_5_169 : Upper (oddPrimorial 5) 169 73 :=
  upper_step 4 11 169 79 6 (by decide) prime_4 s1_4_169 s0_4_15
private theorem s1_6_169 : Upper (oddPrimorial 6) 169 71 :=
  upper_step 5 13 169 73 2 (by decide) prime_5 s1_5_169 s0_5_13
private theorem s1_19_169 : Upper (oddPrimorial 19) 169 71 :=
  upper_divisor_mono (oddPrimorial_dvd (by decide : 6 ≤ 19)) s1_6_169
private theorem s0_20_11970 : Lower (oddPrimorial 20) 11970 2718 :=
  lower_step 19 71 11970 2789 71 (by decide) prime_19 s0_19_11970 s1_19_169
private theorem s1_4_164 : Upper (oddPrimorial 4) 164 77 :=
  upper_base 164 29 (wheel_upper (by decide) (by decide +kernel))
private theorem s0_4_14 : Lower (oddPrimorial 4) 14 5 :=
  lower_base 14 5 (wheel_lower (by decide) (by decide +kernel))
private theorem s1_5_164 : Upper (oddPrimorial 5) 164 72 :=
  upper_step 4 11 164 77 5 (by decide) prime_4 s1_4_164 s0_4_14
private theorem s0_4_12 : Lower (oddPrimorial 4) 12 4 :=
  lower_base 12 4 (wheel_lower (by decide) (by decide +kernel))
private theorem s0_5_12 : Lower (oddPrimorial 5) 12 2 :=
  lower_step 4 11 12 4 2 (by decide) prime_4 s0_4_12 s1_4_2
private theorem s1_6_164 : Upper (oddPrimorial 6) 164 70 :=
  upper_step 5 13 164 72 2 (by decide) prime_5 s1_5_164 s0_5_12
private theorem s1_20_164 : Upper (oddPrimorial 20) 164 70 :=
  upper_divisor_mono (oddPrimorial_dvd (by decide : 6 ≤ 20)) s1_6_164
private theorem s0_21_11970 : Lower (oddPrimorial 21) 11970 2648 :=
  lower_step 20 73 11970 2718 70 (by decide) prime_20 s0_20_11970 s1_20_164
private theorem s1_4_152 : Upper (oddPrimorial 4) 152 71 :=
  upper_base 152 23 (wheel_upper (by decide) (by decide +kernel))
private theorem s1_5_152 : Upper (oddPrimorial 5) 152 67 :=
  upper_step 4 11 152 71 4 (by decide) prime_4 s1_4_152 s0_4_13
private theorem s1_6_152 : Upper (oddPrimorial 6) 152 65 :=
  upper_step 5 13 152 67 2 (by decide) prime_5 s1_5_152 s0_5_11
private theorem s1_21_152 : Upper (oddPrimorial 21) 152 65 :=
  upper_divisor_mono (oddPrimorial_dvd (by decide : 6 ≤ 21)) s1_6_152
private theorem s0_22_11970 : Lower (oddPrimorial 22) 11970 2583 :=
  lower_step 21 79 11970 2648 65 (by decide) prime_21 s0_21_11970 s1_21_152
private theorem s1_4_145 : Upper (oddPrimorial 4) 145 68 :=
  upper_base 145 20 (wheel_upper (by decide) (by decide +kernel))
private theorem s1_5_145 : Upper (oddPrimorial 5) 145 64 :=
  upper_step 4 11 145 68 4 (by decide) prime_4 s1_4_145 s0_4_13
private theorem s1_6_145 : Upper (oddPrimorial 6) 145 62 :=
  upper_step 5 13 145 64 2 (by decide) prime_5 s1_5_145 s0_5_11
private theorem s1_22_145 : Upper (oddPrimorial 22) 145 62 :=
  upper_divisor_mono (oddPrimorial_dvd (by decide : 6 ≤ 22)) s1_6_145
private theorem s0_23_11970 : Lower (oddPrimorial 23) 11970 2521 :=
  lower_step 22 83 11970 2583 62 (by decide) prime_22 s0_22_11970 s1_22_145
private theorem s1_4_135 : Upper (oddPrimorial 4) 135 63 :=
  upper_base 135 15 (wheel_upper (by decide) (by decide +kernel))
private theorem s1_5_135 : Upper (oddPrimorial 5) 135 59 :=
  upper_step 4 11 135 63 4 (by decide) prime_4 s1_4_135 s0_4_12
private theorem s0_4_10 : Lower (oddPrimorial 4) 10 2 :=
  lower_base 10 2 (wheel_lower (by decide) (by decide +kernel))
private theorem s0_5_10 : Lower (oddPrimorial 5) 10 1 :=
  lower_step 4 11 10 2 1 (by decide) prime_4 s0_4_10 s1_4_1
private theorem s1_6_135 : Upper (oddPrimorial 6) 135 58 :=
  upper_step 5 13 135 59 1 (by decide) prime_5 s1_5_135 s0_5_10
private theorem s1_23_135 : Upper (oddPrimorial 23) 135 58 :=
  upper_divisor_mono (oddPrimorial_dvd (by decide : 6 ≤ 23)) s1_6_135
private theorem s0_24_11970 : Lower (oddPrimorial 24) 11970 2463 :=
  lower_step 23 89 11970 2521 58 (by decide) prime_23 s0_23_11970 s1_23_135
private theorem s1_4_124 : Upper (oddPrimorial 4) 124 59 :=
  upper_base 124 11 (wheel_upper (by decide) (by decide +kernel))
private theorem s1_5_124 : Upper (oddPrimorial 5) 124 56 :=
  upper_step 4 11 124 59 3 (by decide) prime_4 s1_4_124 s0_4_11
private theorem s0_4_9 : Lower (oddPrimorial 4) 9 2 :=
  lower_base 9 2 (wheel_lower (by decide) (by decide +kernel))
private theorem s0_5_9 : Lower (oddPrimorial 5) 9 1 :=
  lower_step 4 11 9 2 1 (by decide) prime_4 s0_4_9 s1_4_1
private theorem s1_6_124 : Upper (oddPrimorial 6) 124 55 :=
  upper_step 5 13 124 56 1 (by decide) prime_5 s1_5_124 s0_5_9
private theorem s1_24_124 : Upper (oddPrimorial 24) 124 55 :=
  upper_divisor_mono (oddPrimorial_dvd (by decide : 6 ≤ 24)) s1_6_124
private theorem s0_25_11970 : Lower (oddPrimorial 25) 11970 2408 :=
  lower_step 24 97 11970 2463 55 (by decide) prime_24 s0_24_11970 s1_24_124
private theorem s1_4_119 : Upper (oddPrimorial 4) 119 56 :=
  upper_base 119 8 (wheel_upper (by decide) (by decide +kernel))
private theorem s1_5_119 : Upper (oddPrimorial 5) 119 54 :=
  upper_step 4 11 119 56 2 (by decide) prime_4 s1_4_119 s0_4_10
private theorem s1_6_119 : Upper (oddPrimorial 6) 119 53 :=
  upper_step 5 13 119 54 1 (by decide) prime_5 s1_5_119 s0_5_9
private theorem s1_25_119 : Upper (oddPrimorial 25) 119 53 :=
  upper_divisor_mono (oddPrimorial_dvd (by decide : 6 ≤ 25)) s1_6_119
private theorem s0_26_11970 : Lower (oddPrimorial 26) 11970 2355 :=
  lower_step 25 101 11970 2408 53 (by decide) prime_25 s0_25_11970 s1_25_119
private theorem s1_4_117 : Upper (oddPrimorial 4) 117 55 :=
  upper_base 117 7 (wheel_upper (by decide) (by decide +kernel))
private theorem s1_5_117 : Upper (oddPrimorial 5) 117 53 :=
  upper_step 4 11 117 55 2 (by decide) prime_4 s1_4_117 s0_4_10
private theorem s1_6_117 : Upper (oddPrimorial 6) 117 52 :=
  upper_step 5 13 117 53 1 (by decide) prime_5 s1_5_117 s0_5_9
private theorem s1_26_117 : Upper (oddPrimorial 26) 117 52 :=
  upper_divisor_mono (oddPrimorial_dvd (by decide : 6 ≤ 26)) s1_6_117
private theorem s0_27_11970 : Lower (oddPrimorial 27) 11970 2303 :=
  lower_step 26 103 11970 2355 52 (by decide) prime_26 s0_26_11970 s1_26_117
private theorem s1_4_112 : Upper (oddPrimorial 4) 112 53 :=
  upper_base 112 5 (wheel_upper (by decide) (by decide +kernel))
private theorem s1_5_112 : Upper (oddPrimorial 5) 112 51 :=
  upper_step 4 11 112 53 2 (by decide) prime_4 s1_4_112 s0_4_10
private theorem s0_4_8 : Lower (oddPrimorial 4) 8 2 :=
  lower_base 8 2 (wheel_lower (by decide) (by decide +kernel))
private theorem s0_5_8 : Lower (oddPrimorial 5) 8 1 :=
  lower_step 4 11 8 2 1 (by decide) prime_4 s0_4_8 s1_4_1
private theorem s1_6_112 : Upper (oddPrimorial 6) 112 50 :=
  upper_step 5 13 112 51 1 (by decide) prime_5 s1_5_112 s0_5_8
private theorem s1_27_112 : Upper (oddPrimorial 27) 112 50 :=
  upper_divisor_mono (oddPrimorial_dvd (by decide : 6 ≤ 27)) s1_6_112
private theorem s0_28_11970 : Lower (oddPrimorial 28) 11970 2253 :=
  lower_step 27 107 11970 2303 50 (by decide) prime_27 s0_27_11970 s1_27_112
private theorem s1_4_110 : Upper (oddPrimorial 4) 110 52 :=
  upper_base 110 4 (wheel_upper (by decide) (by decide +kernel))
private theorem s1_5_110 : Upper (oddPrimorial 5) 110 50 :=
  upper_step 4 11 110 52 2 (by decide) prime_4 s1_4_110 s0_4_10
private theorem s1_6_110 : Upper (oddPrimorial 6) 110 49 :=
  upper_step 5 13 110 50 1 (by decide) prime_5 s1_5_110 s0_5_8
private theorem s1_28_110 : Upper (oddPrimorial 28) 110 49 :=
  upper_divisor_mono (oddPrimorial_dvd (by decide : 6 ≤ 28)) s1_6_110
private theorem s0_29_11970 : Lower (oddPrimorial 29) 11970 2204 :=
  lower_step 28 109 11970 2253 49 (by decide) prime_28 s0_28_11970 s1_28_110
private theorem s1_4_106 : Upper (oddPrimorial 4) 106 49 :=
  upper_base 106 1 (wheel_upper (by decide) (by decide +kernel))
private theorem s1_5_106 : Upper (oddPrimorial 5) 106 47 :=
  upper_step 4 11 106 49 2 (by decide) prime_4 s1_4_106 s0_4_9
private theorem s1_6_106 : Upper (oddPrimorial 6) 106 46 :=
  upper_step 5 13 106 47 1 (by decide) prime_5 s1_5_106 s0_5_8
private theorem s1_29_106 : Upper (oddPrimorial 29) 106 46 :=
  upper_divisor_mono (oddPrimorial_dvd (by decide : 6 ≤ 29)) s1_6_106
private theorem s0_30_11970 : Lower (oddPrimorial 30) 11970 2158 :=
  lower_step 29 113 11970 2204 46 (by decide) prime_29 s0_29_11970 s1_29_106
private theorem s1_4_95 : Upper (oddPrimorial 4) 95 46 :=
  upper_base 95 46 (wheel_upper (by decide) (by decide +kernel))
private theorem s1_5_95 : Upper (oddPrimorial 5) 95 44 :=
  upper_step 4 11 95 46 2 (by decide) prime_4 s1_4_95 s0_4_8
private theorem s0_4_7 : Lower (oddPrimorial 4) 7 2 :=
  lower_base 7 2 (wheel_lower (by decide) (by decide +kernel))
private theorem s0_5_7 : Lower (oddPrimorial 5) 7 1 :=
  lower_step 4 11 7 2 1 (by decide) prime_4 s0_4_7 s1_4_1
private theorem s1_6_95 : Upper (oddPrimorial 6) 95 43 :=
  upper_step 5 13 95 44 1 (by decide) prime_5 s1_5_95 s0_5_7
private theorem s1_30_95 : Upper (oddPrimorial 30) 95 43 :=
  upper_divisor_mono (oddPrimorial_dvd (by decide : 6 ≤ 30)) s1_6_95
private theorem s0_31_11970 : Lower (oddPrimorial 31) 11970 2115 :=
  lower_step 30 127 11970 2158 43 (by decide) prime_30 s0_30_11970 s1_30_95
private theorem s1_4_92 : Upper (oddPrimorial 4) 92 44 :=
  upper_base 92 44 (wheel_upper (by decide) (by decide +kernel))
private theorem s1_5_92 : Upper (oddPrimorial 5) 92 42 :=
  upper_step 4 11 92 44 2 (by decide) prime_4 s1_4_92 s0_4_8
private theorem s1_6_92 : Upper (oddPrimorial 6) 92 41 :=
  upper_step 5 13 92 42 1 (by decide) prime_5 s1_5_92 s0_5_7
private theorem s1_31_92 : Upper (oddPrimorial 31) 92 41 :=
  upper_divisor_mono (oddPrimorial_dvd (by decide : 6 ≤ 31)) s1_6_92
private theorem s0_32_11970 : Lower (oddPrimorial 32) 11970 2074 :=
  lower_step 31 131 11970 2115 41 (by decide) prime_31 s0_31_11970 s1_31_92
private theorem s1_4_88 : Upper (oddPrimorial 4) 88 42 :=
  upper_base 88 42 (wheel_upper (by decide) (by decide +kernel))
private theorem s1_5_88 : Upper (oddPrimorial 5) 88 40 :=
  upper_step 4 11 88 42 2 (by decide) prime_4 s1_4_88 s0_4_8
private theorem s1_32_88 : Upper (oddPrimorial 32) 88 40 :=
  upper_divisor_mono (oddPrimorial_dvd (by decide : 5 ≤ 32)) s1_5_88
private theorem s0_33_11970 : Lower (oddPrimorial 33) 11970 2034 :=
  lower_step 32 137 11970 2074 40 (by decide) prime_32 s0_32_11970 s1_32_88
private theorem s1_4_87 : Upper (oddPrimorial 4) 87 41 :=
  upper_base 87 41 (wheel_upper (by decide) (by decide +kernel))
private theorem s1_5_87 : Upper (oddPrimorial 5) 87 39 :=
  upper_step 4 11 87 41 2 (by decide) prime_4 s1_4_87 s0_4_7
private theorem s1_33_87 : Upper (oddPrimorial 33) 87 39 :=
  upper_divisor_mono (oddPrimorial_dvd (by decide : 5 ≤ 33)) s1_5_87
private theorem s0_34_11970 : Lower (oddPrimorial 34) 11970 1995 :=
  lower_step 33 139 11970 2034 39 (by decide) prime_33 s0_33_11970 s1_33_87
private theorem s1_4_81 : Upper (oddPrimorial 4) 81 39 :=
  upper_base 81 39 (wheel_upper (by decide) (by decide +kernel))
private theorem s1_5_81 : Upper (oddPrimorial 5) 81 37 :=
  upper_step 4 11 81 39 2 (by decide) prime_4 s1_4_81 s0_4_7
private theorem s1_34_81 : Upper (oddPrimorial 34) 81 37 :=
  upper_divisor_mono (oddPrimorial_dvd (by decide : 5 ≤ 34)) s1_5_81
private theorem s0_35_11970 : Lower (oddPrimorial 35) 11970 1958 :=
  lower_step 34 149 11970 1995 37 (by decide) prime_34 s0_34_11970 s1_34_81
private theorem s1_4_80 : Upper (oddPrimorial 4) 80 38 :=
  upper_base 80 38 (wheel_upper (by decide) (by decide +kernel))
private theorem s1_5_80 : Upper (oddPrimorial 5) 80 36 :=
  upper_step 4 11 80 38 2 (by decide) prime_4 s1_4_80 s0_4_7
private theorem s1_35_80 : Upper (oddPrimorial 35) 80 36 :=
  upper_divisor_mono (oddPrimorial_dvd (by decide : 5 ≤ 35)) s1_5_80
private theorem s0_36_11970 : Lower (oddPrimorial 36) 11970 1922 :=
  lower_step 35 151 11970 1958 36 (by decide) prime_35 s0_35_11970 s1_35_80
private theorem s1_4_77 : Upper (oddPrimorial 4) 77 37 :=
  upper_base 77 37 (wheel_upper (by decide) (by decide +kernel))
private theorem s1_5_77 : Upper (oddPrimorial 5) 77 35 :=
  upper_step 4 11 77 37 2 (by decide) prime_4 s1_4_77 s0_4_7
private theorem s1_36_77 : Upper (oddPrimorial 36) 77 35 :=
  upper_divisor_mono (oddPrimorial_dvd (by decide : 5 ≤ 36)) s1_5_77
private theorem s0_37_11970 : Lower (oddPrimorial 37) 11970 1887 :=
  lower_step 36 157 11970 1922 35 (by decide) prime_36 s0_36_11970 s1_36_77
private theorem s1_4_74 : Upper (oddPrimorial 4) 74 36 :=
  upper_base 74 36 (wheel_upper (by decide) (by decide +kernel))
private theorem s0_4_6 : Lower (oddPrimorial 4) 6 1 :=
  lower_base 6 1 (wheel_lower (by decide) (by decide +kernel))
private theorem s1_5_74 : Upper (oddPrimorial 5) 74 35 :=
  upper_step 4 11 74 36 1 (by decide) prime_4 s1_4_74 s0_4_6
private theorem s1_37_74 : Upper (oddPrimorial 37) 74 35 :=
  upper_divisor_mono (oddPrimorial_dvd (by decide : 5 ≤ 37)) s1_5_74
private theorem s0_38_11970 : Lower (oddPrimorial 38) 11970 1852 :=
  lower_step 37 163 11970 1887 35 (by decide) prime_37 s0_37_11970 s1_37_74
private theorem s1_4_72 : Upper (oddPrimorial 4) 72 34 :=
  upper_base 72 34 (wheel_upper (by decide) (by decide +kernel))
private theorem s1_5_72 : Upper (oddPrimorial 5) 72 33 :=
  upper_step 4 11 72 34 1 (by decide) prime_4 s1_4_72 s0_4_6
private theorem s1_38_72 : Upper (oddPrimorial 38) 72 33 :=
  upper_divisor_mono (oddPrimorial_dvd (by decide : 5 ≤ 38)) s1_5_72
private theorem s0_39_11970 : Lower (oddPrimorial 39) 11970 1819 :=
  lower_step 38 167 11970 1852 33 (by decide) prime_38 s0_38_11970 s1_38_72
private theorem s1_4_70 : Upper (oddPrimorial 4) 70 33 :=
  upper_base 70 33 (wheel_upper (by decide) (by decide +kernel))
private theorem s1_5_70 : Upper (oddPrimorial 5) 70 32 :=
  upper_step 4 11 70 33 1 (by decide) prime_4 s1_4_70 s0_4_6
private theorem s1_39_70 : Upper (oddPrimorial 39) 70 32 :=
  upper_divisor_mono (oddPrimorial_dvd (by decide : 5 ≤ 39)) s1_5_70
private theorem s0_40_11970 : Lower (oddPrimorial 40) 11970 1787 :=
  lower_step 39 173 11970 1819 32 (by decide) prime_39 s0_39_11970 s1_39_70
private theorem s1_4_67 : Upper (oddPrimorial 4) 67 32 :=
  upper_base 67 32 (wheel_upper (by decide) (by decide +kernel))
private theorem s1_5_67 : Upper (oddPrimorial 5) 67 31 :=
  upper_step 4 11 67 32 1 (by decide) prime_4 s1_4_67 s0_4_6
private theorem s1_40_67 : Upper (oddPrimorial 40) 67 31 :=
  upper_divisor_mono (oddPrimorial_dvd (by decide : 5 ≤ 40)) s1_5_67
private theorem s0_41_11970 : Lower (oddPrimorial 41) 11970 1756 :=
  lower_step 40 179 11970 1787 31 (by decide) prime_40 s0_40_11970 s1_40_67
private theorem s1_41_67 : Upper (oddPrimorial 41) 67 31 :=
  upper_divisor_mono (oddPrimorial_dvd (by decide : 5 ≤ 41)) s1_5_67
private theorem s0_42_11970 : Lower (oddPrimorial 42) 11970 1725 :=
  lower_step 41 181 11970 1756 31 (by decide) prime_41 s0_41_11970 s1_41_67
private theorem s1_4_63 : Upper (oddPrimorial 4) 63 30 :=
  upper_base 63 30 (wheel_upper (by decide) (by decide +kernel))
private theorem s0_4_5 : Lower (oddPrimorial 4) 5 1 :=
  lower_base 5 1 (wheel_lower (by decide) (by decide +kernel))
private theorem s1_5_63 : Upper (oddPrimorial 5) 63 29 :=
  upper_step 4 11 63 30 1 (by decide) prime_4 s1_4_63 s0_4_5
private theorem s1_42_63 : Upper (oddPrimorial 42) 63 29 :=
  upper_divisor_mono (oddPrimorial_dvd (by decide : 5 ≤ 42)) s1_5_63
private theorem s0_43_11970 : Lower (oddPrimorial 43) 11970 1696 :=
  lower_step 42 191 11970 1725 29 (by decide) prime_42 s0_42_11970 s1_42_63
private theorem s1_43_63 : Upper (oddPrimorial 43) 63 29 :=
  upper_divisor_mono (oddPrimorial_dvd (by decide : 5 ≤ 43)) s1_5_63
private theorem s0_44_11970 : Lower (oddPrimorial 44) 11970 1667 :=
  lower_step 43 193 11970 1696 29 (by decide) prime_43 s0_43_11970 s1_43_63
private theorem s1_4_61 : Upper (oddPrimorial 4) 61 30 :=
  upper_base 61 30 (wheel_upper (by decide) (by decide +kernel))
private theorem s1_5_61 : Upper (oddPrimorial 5) 61 29 :=
  upper_step 4 11 61 30 1 (by decide) prime_4 s1_4_61 s0_4_5
private theorem s1_44_61 : Upper (oddPrimorial 44) 61 29 :=
  upper_divisor_mono (oddPrimorial_dvd (by decide : 5 ≤ 44)) s1_5_61
private theorem s0_45_11970 : Lower (oddPrimorial 45) 11970 1638 :=
  lower_step 44 197 11970 1667 29 (by decide) prime_44 s0_44_11970 s1_44_61
private theorem s1_45_61 : Upper (oddPrimorial 45) 61 29 :=
  upper_divisor_mono (oddPrimorial_dvd (by decide : 5 ≤ 45)) s1_5_61
private theorem s0_46_11970 : Lower (oddPrimorial 46) 11970 1609 :=
  lower_step 45 199 11970 1638 29 (by decide) prime_45 s0_45_11970 s1_45_61
private theorem s1_4_57 : Upper (oddPrimorial 4) 57 27 :=
  upper_base 57 27 (wheel_upper (by decide) (by decide +kernel))
private theorem s1_5_57 : Upper (oddPrimorial 5) 57 26 :=
  upper_step 4 11 57 27 1 (by decide) prime_4 s1_4_57 s0_4_5
private theorem s1_46_57 : Upper (oddPrimorial 46) 57 26 :=
  upper_divisor_mono (oddPrimorial_dvd (by decide : 5 ≤ 46)) s1_5_57
private theorem s0_47_11970 : Lower (oddPrimorial 47) 11970 1583 :=
  lower_step 46 211 11970 1609 26 (by decide) prime_46 s0_46_11970 s1_46_57
private theorem s1_4_54 : Upper (oddPrimorial 4) 54 26 :=
  upper_base 54 26 (wheel_upper (by decide) (by decide +kernel))
private theorem s1_47_54 : Upper (oddPrimorial 47) 54 26 :=
  upper_divisor_mono (oddPrimorial_dvd (by decide : 4 ≤ 47)) s1_4_54
private theorem s0_48_11970 : Lower (oddPrimorial 48) 11970 1557 :=
  lower_step 47 223 11970 1583 26 (by decide) prime_47 s0_47_11970 s1_47_54
private theorem s1_4_53 : Upper (oddPrimorial 4) 53 26 :=
  upper_base 53 26 (wheel_upper (by decide) (by decide +kernel))
private theorem s1_48_53 : Upper (oddPrimorial 48) 53 26 :=
  upper_divisor_mono (oddPrimorial_dvd (by decide : 4 ≤ 48)) s1_4_53
private theorem s0_49_11970 : Lower (oddPrimorial 49) 11970 1531 :=
  lower_step 48 227 11970 1557 26 (by decide) prime_48 s0_48_11970 s1_48_53
private theorem s1_49_53 : Upper (oddPrimorial 49) 53 26 :=
  upper_divisor_mono (oddPrimorial_dvd (by decide : 4 ≤ 49)) s1_4_53
private theorem s0_50_11970 : Lower (oddPrimorial 50) 11970 1505 :=
  lower_step 49 229 11970 1531 26 (by decide) prime_49 s0_49_11970 s1_49_53
private theorem s1_4_52 : Upper (oddPrimorial 4) 52 26 :=
  upper_base 52 26 (wheel_upper (by decide) (by decide +kernel))
private theorem s1_50_52 : Upper (oddPrimorial 50) 52 26 :=
  upper_divisor_mono (oddPrimorial_dvd (by decide : 4 ≤ 50)) s1_4_52
private theorem s0_51_11970 : Lower (oddPrimorial 51) 11970 1479 :=
  lower_step 50 233 11970 1505 26 (by decide) prime_50 s0_50_11970 s1_50_52
private theorem s1_4_51 : Upper (oddPrimorial 4) 51 25 :=
  upper_base 51 25 (wheel_upper (by decide) (by decide +kernel))
private theorem s1_51_51 : Upper (oddPrimorial 51) 51 25 :=
  upper_divisor_mono (oddPrimorial_dvd (by decide : 4 ≤ 51)) s1_4_51
private theorem s0_52_11970 : Lower (oddPrimorial 52) 11970 1454 :=
  lower_step 51 239 11970 1479 25 (by decide) prime_51 s0_51_11970 s1_51_51
private theorem s1_4_50 : Upper (oddPrimorial 4) 50 25 :=
  upper_base 50 25 (wheel_upper (by decide) (by decide +kernel))
private theorem s1_52_50 : Upper (oddPrimorial 52) 50 25 :=
  upper_divisor_mono (oddPrimorial_dvd (by decide : 4 ≤ 52)) s1_4_50
private theorem s0_53_11970 : Lower (oddPrimorial 53) 11970 1429 :=
  lower_step 52 241 11970 1454 25 (by decide) prime_52 s0_52_11970 s1_52_50
private theorem s1_4_48 : Upper (oddPrimorial 4) 48 24 :=
  upper_base 48 24 (wheel_upper (by decide) (by decide +kernel))
private theorem s1_53_48 : Upper (oddPrimorial 53) 48 24 :=
  upper_divisor_mono (oddPrimorial_dvd (by decide : 4 ≤ 53)) s1_4_48
private theorem s0_54_11970 : Lower (oddPrimorial 54) 11970 1405 :=
  lower_step 53 251 11970 1429 24 (by decide) prime_53 s0_53_11970 s1_53_48
private theorem s1_4_47 : Upper (oddPrimorial 4) 47 23 :=
  upper_base 47 23 (wheel_upper (by decide) (by decide +kernel))
private theorem s1_54_47 : Upper (oddPrimorial 54) 47 23 :=
  upper_divisor_mono (oddPrimorial_dvd (by decide : 4 ≤ 54)) s1_4_47
private theorem s0_55_11970 : Lower (oddPrimorial 55) 11970 1382 :=
  lower_step 54 257 11970 1405 23 (by decide) prime_54 s0_54_11970 s1_54_47
private theorem s1_4_46 : Upper (oddPrimorial 4) 46 23 :=
  upper_base 46 23 (wheel_upper (by decide) (by decide +kernel))
private theorem s1_55_46 : Upper (oddPrimorial 55) 46 23 :=
  upper_divisor_mono (oddPrimorial_dvd (by decide : 4 ≤ 55)) s1_4_46
private theorem s0_56_11970 : Lower (oddPrimorial 56) 11970 1359 :=
  lower_step 55 263 11970 1382 23 (by decide) prime_55 s0_55_11970 s1_55_46
private theorem s1_4_45 : Upper (oddPrimorial 4) 45 22 :=
  upper_base 45 22 (wheel_upper (by decide) (by decide +kernel))
private theorem s1_56_45 : Upper (oddPrimorial 56) 45 22 :=
  upper_divisor_mono (oddPrimorial_dvd (by decide : 4 ≤ 56)) s1_4_45
private theorem s0_57_11970 : Lower (oddPrimorial 57) 11970 1337 :=
  lower_step 56 269 11970 1359 22 (by decide) prime_56 s0_56_11970 s1_56_45
private theorem s1_57_45 : Upper (oddPrimorial 57) 45 22 :=
  upper_divisor_mono (oddPrimorial_dvd (by decide : 4 ≤ 57)) s1_4_45
private theorem s0_58_11970 : Lower (oddPrimorial 58) 11970 1315 :=
  lower_step 57 271 11970 1337 22 (by decide) prime_57 s0_57_11970 s1_57_45
private theorem s1_4_44 : Upper (oddPrimorial 4) 44 22 :=
  upper_base 44 22 (wheel_upper (by decide) (by decide +kernel))
private theorem s1_58_44 : Upper (oddPrimorial 58) 44 22 :=
  upper_divisor_mono (oddPrimorial_dvd (by decide : 4 ≤ 58)) s1_4_44
private theorem s0_59_11970 : Lower (oddPrimorial 59) 11970 1293 :=
  lower_step 58 277 11970 1315 22 (by decide) prime_58 s0_58_11970 s1_58_44
private theorem s1_4_43 : Upper (oddPrimorial 4) 43 21 :=
  upper_base 43 21 (wheel_upper (by decide) (by decide +kernel))
private theorem s1_59_43 : Upper (oddPrimorial 59) 43 21 :=
  upper_divisor_mono (oddPrimorial_dvd (by decide : 4 ≤ 59)) s1_4_43
private theorem s0_60_11970 : Lower (oddPrimorial 60) 11970 1272 :=
  lower_step 59 281 11970 1293 21 (by decide) prime_59 s0_59_11970 s1_59_43
private theorem s1_60_43 : Upper (oddPrimorial 60) 43 21 :=
  upper_divisor_mono (oddPrimorial_dvd (by decide : 4 ≤ 60)) s1_4_43
private theorem s0_61_11970 : Lower (oddPrimorial 61) 11970 1251 :=
  lower_step 60 283 11970 1272 21 (by decide) prime_60 s0_60_11970 s1_60_43
private theorem s1_4_41 : Upper (oddPrimorial 4) 41 20 :=
  upper_base 41 20 (wheel_upper (by decide) (by decide +kernel))
private theorem s1_61_41 : Upper (oddPrimorial 61) 41 20 :=
  upper_divisor_mono (oddPrimorial_dvd (by decide : 4 ≤ 61)) s1_4_41
private theorem s0_62_11970 : Lower (oddPrimorial 62) 11970 1231 :=
  lower_step 61 293 11970 1251 20 (by decide) prime_61 s0_61_11970 s1_61_41
private theorem s1_4_39 : Upper (oddPrimorial 4) 39 19 :=
  upper_base 39 19 (wheel_upper (by decide) (by decide +kernel))
private theorem s1_62_39 : Upper (oddPrimorial 62) 39 19 :=
  upper_divisor_mono (oddPrimorial_dvd (by decide : 4 ≤ 62)) s1_4_39
private theorem s0_63_11970 : Lower (oddPrimorial 63) 11970 1212 :=
  lower_step 62 307 11970 1231 19 (by decide) prime_62 s0_62_11970 s1_62_39
private theorem s1_63_39 : Upper (oddPrimorial 63) 39 19 :=
  upper_divisor_mono (oddPrimorial_dvd (by decide : 4 ≤ 63)) s1_4_39
private theorem s0_64_11970 : Lower (oddPrimorial 64) 11970 1193 :=
  lower_step 63 311 11970 1212 19 (by decide) prime_63 s0_63_11970 s1_63_39
private theorem s1_64_39 : Upper (oddPrimorial 64) 39 19 :=
  upper_divisor_mono (oddPrimorial_dvd (by decide : 4 ≤ 64)) s1_4_39
private theorem s0_65_11970 : Lower (oddPrimorial 65) 11970 1174 :=
  lower_step 64 313 11970 1193 19 (by decide) prime_64 s0_64_11970 s1_64_39
private theorem s1_4_38 : Upper (oddPrimorial 4) 38 19 :=
  upper_base 38 19 (wheel_upper (by decide) (by decide +kernel))
private theorem s1_65_38 : Upper (oddPrimorial 65) 38 19 :=
  upper_divisor_mono (oddPrimorial_dvd (by decide : 4 ≤ 65)) s1_4_38
private theorem s0_66_11970 : Lower (oddPrimorial 66) 11970 1155 :=
  lower_step 65 317 11970 1174 19 (by decide) prime_65 s0_65_11970 s1_65_38
private theorem s1_4_37 : Upper (oddPrimorial 4) 37 19 :=
  upper_base 37 19 (wheel_upper (by decide) (by decide +kernel))
private theorem s1_66_37 : Upper (oddPrimorial 66) 37 19 :=
  upper_divisor_mono (oddPrimorial_dvd (by decide : 4 ≤ 66)) s1_4_37
private theorem s0_67_11970 : Lower (oddPrimorial 67) 11970 1136 :=
  lower_step 66 331 11970 1155 19 (by decide) prime_66 s0_66_11970 s1_66_37
private theorem s1_4_36 : Upper (oddPrimorial 4) 36 18 :=
  upper_base 36 18 (wheel_upper (by decide) (by decide +kernel))
private theorem s1_67_36 : Upper (oddPrimorial 67) 36 18 :=
  upper_divisor_mono (oddPrimorial_dvd (by decide : 4 ≤ 67)) s1_4_36
private theorem s0_68_11970 : Lower (oddPrimorial 68) 11970 1118 :=
  lower_step 67 337 11970 1136 18 (by decide) prime_67 s0_67_11970 s1_67_36
private theorem s1_4_35 : Upper (oddPrimorial 4) 35 18 :=
  upper_base 35 18 (wheel_upper (by decide) (by decide +kernel))
private theorem s1_68_35 : Upper (oddPrimorial 68) 35 18 :=
  upper_divisor_mono (oddPrimorial_dvd (by decide : 4 ≤ 68)) s1_4_35
private theorem s0_69_11970 : Lower (oddPrimorial 69) 11970 1100 :=
  lower_step 68 347 11970 1118 18 (by decide) prime_68 s0_68_11970 s1_68_35
private theorem s1_69_35 : Upper (oddPrimorial 69) 35 18 :=
  upper_divisor_mono (oddPrimorial_dvd (by decide : 4 ≤ 69)) s1_4_35
private theorem s0_70_11970 : Lower (oddPrimorial 70) 11970 1082 :=
  lower_step 69 349 11970 1100 18 (by decide) prime_69 s0_69_11970 s1_69_35
private theorem s1_4_34 : Upper (oddPrimorial 4) 34 17 :=
  upper_base 34 17 (wheel_upper (by decide) (by decide +kernel))
private theorem s1_70_34 : Upper (oddPrimorial 70) 34 17 :=
  upper_divisor_mono (oddPrimorial_dvd (by decide : 4 ≤ 70)) s1_4_34
private theorem s0_71_11970 : Lower (oddPrimorial 71) 11970 1065 :=
  lower_step 70 353 11970 1082 17 (by decide) prime_70 s0_70_11970 s1_70_34
private theorem s1_71_34 : Upper (oddPrimorial 71) 34 17 :=
  upper_divisor_mono (oddPrimorial_dvd (by decide : 4 ≤ 71)) s1_4_34
private theorem s0_72_11970 : Lower (oddPrimorial 72) 11970 1048 :=
  lower_step 71 359 11970 1065 17 (by decide) prime_71 s0_71_11970 s1_71_34
private theorem s1_4_33 : Upper (oddPrimorial 4) 33 17 :=
  upper_base 33 17 (wheel_upper (by decide) (by decide +kernel))
private theorem s1_72_33 : Upper (oddPrimorial 72) 33 17 :=
  upper_divisor_mono (oddPrimorial_dvd (by decide : 4 ≤ 72)) s1_4_33
private theorem s0_73_11970 : Lower (oddPrimorial 73) 11970 1031 :=
  lower_step 72 367 11970 1048 17 (by decide) prime_72 s0_72_11970 s1_72_33
private theorem s1_73_33 : Upper (oddPrimorial 73) 33 17 :=
  upper_divisor_mono (oddPrimorial_dvd (by decide : 4 ≤ 73)) s1_4_33
private theorem s0_74_11970 : Lower (oddPrimorial 74) 11970 1014 :=
  lower_step 73 373 11970 1031 17 (by decide) prime_73 s0_73_11970 s1_73_33
private theorem s1_4_32 : Upper (oddPrimorial 4) 32 17 :=
  upper_base 32 17 (wheel_upper (by decide) (by decide +kernel))
private theorem s1_74_32 : Upper (oddPrimorial 74) 32 17 :=
  upper_divisor_mono (oddPrimorial_dvd (by decide : 4 ≤ 74)) s1_4_32
private theorem s0_75_11970 : Lower (oddPrimorial 75) 11970 997 :=
  lower_step 74 379 11970 1014 17 (by decide) prime_74 s0_74_11970 s1_74_32
private theorem s1_75_32 : Upper (oddPrimorial 75) 32 17 :=
  upper_divisor_mono (oddPrimorial_dvd (by decide : 4 ≤ 75)) s1_4_32
private theorem s0_76_11970 : Lower (oddPrimorial 76) 11970 980 :=
  lower_step 75 383 11970 997 17 (by decide) prime_75 s0_75_11970 s1_75_32
private theorem s1_4_31 : Upper (oddPrimorial 4) 31 16 :=
  upper_base 31 16 (wheel_upper (by decide) (by decide +kernel))
private theorem s1_76_31 : Upper (oddPrimorial 76) 31 16 :=
  upper_divisor_mono (oddPrimorial_dvd (by decide : 4 ≤ 76)) s1_4_31
private theorem s0_77_11970 : Lower (oddPrimorial 77) 11970 964 :=
  lower_step 76 389 11970 980 16 (by decide) prime_76 s0_76_11970 s1_76_31
private theorem s1_77_31 : Upper (oddPrimorial 77) 31 16 :=
  upper_divisor_mono (oddPrimorial_dvd (by decide : 4 ≤ 77)) s1_4_31
private theorem s0_78_11970 : Lower (oddPrimorial 78) 11970 948 :=
  lower_step 77 397 11970 964 16 (by decide) prime_77 s0_77_11970 s1_77_31
private theorem s1_4_30 : Upper (oddPrimorial 4) 30 15 :=
  upper_base 30 15 (wheel_upper (by decide) (by decide +kernel))
private theorem s1_78_30 : Upper (oddPrimorial 78) 30 15 :=
  upper_divisor_mono (oddPrimorial_dvd (by decide : 4 ≤ 78)) s1_4_30
private theorem s0_79_11970 : Lower (oddPrimorial 79) 11970 933 :=
  lower_step 78 401 11970 948 15 (by decide) prime_78 s0_78_11970 s1_78_30
private theorem s1_79_30 : Upper (oddPrimorial 79) 30 15 :=
  upper_divisor_mono (oddPrimorial_dvd (by decide : 4 ≤ 79)) s1_4_30
private theorem s0_80_11970 : Lower (oddPrimorial 80) 11970 918 :=
  lower_step 79 409 11970 933 15 (by decide) prime_79 s0_79_11970 s1_79_30
private theorem s1_4_29 : Upper (oddPrimorial 4) 29 15 :=
  upper_base 29 15 (wheel_upper (by decide) (by decide +kernel))
private theorem s1_80_29 : Upper (oddPrimorial 80) 29 15 :=
  upper_divisor_mono (oddPrimorial_dvd (by decide : 4 ≤ 80)) s1_4_29
private theorem s0_81_11970 : Lower (oddPrimorial 81) 11970 903 :=
  lower_step 80 419 11970 918 15 (by decide) prime_80 s0_80_11970 s1_80_29
private theorem s1_81_29 : Upper (oddPrimorial 81) 29 15 :=
  upper_divisor_mono (oddPrimorial_dvd (by decide : 4 ≤ 81)) s1_4_29
private theorem s0_82_11970 : Lower (oddPrimorial 82) 11970 888 :=
  lower_step 81 421 11970 903 15 (by decide) prime_81 s0_81_11970 s1_81_29
private theorem s1_4_28 : Upper (oddPrimorial 4) 28 14 :=
  upper_base 28 14 (wheel_upper (by decide) (by decide +kernel))
private theorem s1_82_28 : Upper (oddPrimorial 82) 28 14 :=
  upper_divisor_mono (oddPrimorial_dvd (by decide : 4 ≤ 82)) s1_4_28
private theorem s0_83_11970 : Lower (oddPrimorial 83) 11970 874 :=
  lower_step 82 431 11970 888 14 (by decide) prime_82 s0_82_11970 s1_82_28
private theorem s1_83_28 : Upper (oddPrimorial 83) 28 14 :=
  upper_divisor_mono (oddPrimorial_dvd (by decide : 4 ≤ 83)) s1_4_28
private theorem s0_84_11970 : Lower (oddPrimorial 84) 11970 860 :=
  lower_step 83 433 11970 874 14 (by decide) prime_83 s0_83_11970 s1_83_28
private theorem s1_84_28 : Upper (oddPrimorial 84) 28 14 :=
  upper_divisor_mono (oddPrimorial_dvd (by decide : 4 ≤ 84)) s1_4_28
private theorem s0_85_11970 : Lower (oddPrimorial 85) 11970 846 :=
  lower_step 84 439 11970 860 14 (by decide) prime_84 s0_84_11970 s1_84_28
private theorem s1_85_28 : Upper (oddPrimorial 85) 28 14 :=
  upper_divisor_mono (oddPrimorial_dvd (by decide : 4 ≤ 85)) s1_4_28
private theorem s0_86_11970 : Lower (oddPrimorial 86) 11970 832 :=
  lower_step 85 443 11970 846 14 (by decide) prime_85 s0_85_11970 s1_85_28
private theorem s1_4_27 : Upper (oddPrimorial 4) 27 14 :=
  upper_base 27 14 (wheel_upper (by decide) (by decide +kernel))
private theorem s1_86_27 : Upper (oddPrimorial 86) 27 14 :=
  upper_divisor_mono (oddPrimorial_dvd (by decide : 4 ≤ 86)) s1_4_27
private theorem s0_87_11970 : Lower (oddPrimorial 87) 11970 818 :=
  lower_step 86 449 11970 832 14 (by decide) prime_86 s0_86_11970 s1_86_27
private theorem s1_87_27 : Upper (oddPrimorial 87) 27 14 :=
  upper_divisor_mono (oddPrimorial_dvd (by decide : 4 ≤ 87)) s1_4_27
private theorem s0_88_11970 : Lower (oddPrimorial 88) 11970 804 :=
  lower_step 87 457 11970 818 14 (by decide) prime_87 s0_87_11970 s1_87_27
private theorem s1_4_26 : Upper (oddPrimorial 4) 26 14 :=
  upper_base 26 14 (wheel_upper (by decide) (by decide +kernel))
private theorem s1_88_26 : Upper (oddPrimorial 88) 26 14 :=
  upper_divisor_mono (oddPrimorial_dvd (by decide : 4 ≤ 88)) s1_4_26
private theorem s0_89_11970 : Lower (oddPrimorial 89) 11970 790 :=
  lower_step 88 461 11970 804 14 (by decide) prime_88 s0_88_11970 s1_88_26
private theorem s1_89_26 : Upper (oddPrimorial 89) 26 14 :=
  upper_divisor_mono (oddPrimorial_dvd (by decide : 4 ≤ 89)) s1_4_26
private theorem s0_90_11970 : Lower (oddPrimorial 90) 11970 776 :=
  lower_step 89 463 11970 790 14 (by decide) prime_89 s0_89_11970 s1_89_26
private theorem s1_90_26 : Upper (oddPrimorial 90) 26 14 :=
  upper_divisor_mono (oddPrimorial_dvd (by decide : 4 ≤ 90)) s1_4_26
private theorem s0_91_11970 : Lower (oddPrimorial 91) 11970 762 :=
  lower_step 90 467 11970 776 14 (by decide) prime_90 s0_90_11970 s1_90_26
private theorem s1_4_25 : Upper (oddPrimorial 4) 25 13 :=
  upper_base 25 13 (wheel_upper (by decide) (by decide +kernel))
private theorem s1_91_25 : Upper (oddPrimorial 91) 25 13 :=
  upper_divisor_mono (oddPrimorial_dvd (by decide : 4 ≤ 91)) s1_4_25
private theorem s0_92_11970 : Lower (oddPrimorial 92) 11970 749 :=
  lower_step 91 479 11970 762 13 (by decide) prime_91 s0_91_11970 s1_91_25
private theorem s1_92_25 : Upper (oddPrimorial 92) 25 13 :=
  upper_divisor_mono (oddPrimorial_dvd (by decide : 4 ≤ 92)) s1_4_25
private theorem s0_93_11970 : Lower (oddPrimorial 93) 11970 736 :=
  lower_step 92 487 11970 749 13 (by decide) prime_92 s0_92_11970 s1_92_25
private theorem s1_93_25 : Upper (oddPrimorial 93) 25 13 :=
  upper_divisor_mono (oddPrimorial_dvd (by decide : 4 ≤ 93)) s1_4_25
private theorem s0_94_11970 : Lower (oddPrimorial 94) 11970 723 :=
  lower_step 93 491 11970 736 13 (by decide) prime_93 s0_93_11970 s1_93_25
private theorem s1_4_24 : Upper (oddPrimorial 4) 24 12 :=
  upper_base 24 12 (wheel_upper (by decide) (by decide +kernel))
private theorem s1_94_24 : Upper (oddPrimorial 94) 24 12 :=
  upper_divisor_mono (oddPrimorial_dvd (by decide : 4 ≤ 94)) s1_4_24
private theorem s0_95_11970 : Lower (oddPrimorial 95) 11970 711 :=
  lower_step 94 499 11970 723 12 (by decide) prime_94 s0_94_11970 s1_94_24
private theorem s1_95_24 : Upper (oddPrimorial 95) 24 12 :=
  upper_divisor_mono (oddPrimorial_dvd (by decide : 4 ≤ 95)) s1_4_24
private theorem s0_96_11970 : Lower (oddPrimorial 96) 11970 699 :=
  lower_step 95 503 11970 711 12 (by decide) prime_95 s0_95_11970 s1_95_24
private theorem s1_96_24 : Upper (oddPrimorial 96) 24 12 :=
  upper_divisor_mono (oddPrimorial_dvd (by decide : 4 ≤ 96)) s1_4_24
private theorem s0_97_11970 : Lower (oddPrimorial 97) 11970 687 :=
  lower_step 96 509 11970 699 12 (by decide) prime_96 s0_96_11970 s1_96_24
private theorem s1_4_23 : Upper (oddPrimorial 4) 23 12 :=
  upper_base 23 12 (wheel_upper (by decide) (by decide +kernel))
private theorem s1_97_23 : Upper (oddPrimorial 97) 23 12 :=
  upper_divisor_mono (oddPrimorial_dvd (by decide : 4 ≤ 97)) s1_4_23
private theorem s0_98_11970 : Lower (oddPrimorial 98) 11970 675 :=
  lower_step 97 521 11970 687 12 (by decide) prime_97 s0_97_11970 s1_97_23
private theorem s1_98_23 : Upper (oddPrimorial 98) 23 12 :=
  upper_divisor_mono (oddPrimorial_dvd (by decide : 4 ≤ 98)) s1_4_23
private theorem s0_99_11970 : Lower (oddPrimorial 99) 11970 663 :=
  lower_step 98 523 11970 675 12 (by decide) prime_98 s0_98_11970 s1_98_23
private theorem s1_99_23 : Upper (oddPrimorial 99) 23 12 :=
  upper_divisor_mono (oddPrimorial_dvd (by decide : 4 ≤ 99)) s1_4_23
private theorem s0_100_11970 : Lower (oddPrimorial 100) 11970 651 :=
  lower_step 99 541 11970 663 12 (by decide) prime_99 s0_99_11970 s1_99_23
private theorem s1_4_22 : Upper (oddPrimorial 4) 22 12 :=
  upper_base 22 12 (wheel_upper (by decide) (by decide +kernel))
private theorem s1_100_22 : Upper (oddPrimorial 100) 22 12 :=
  upper_divisor_mono (oddPrimorial_dvd (by decide : 4 ≤ 100)) s1_4_22
private theorem s0_101_11970 : Lower (oddPrimorial 101) 11970 639 :=
  lower_step 100 547 11970 651 12 (by decide) prime_100 s0_100_11970 s1_100_22
private theorem s1_101_22 : Upper (oddPrimorial 101) 22 12 :=
  upper_divisor_mono (oddPrimorial_dvd (by decide : 4 ≤ 101)) s1_4_22
private theorem s0_102_11970 : Lower (oddPrimorial 102) 11970 627 :=
  lower_step 101 557 11970 639 12 (by decide) prime_101 s0_101_11970 s1_101_22
private theorem s1_102_22 : Upper (oddPrimorial 102) 22 12 :=
  upper_divisor_mono (oddPrimorial_dvd (by decide : 4 ≤ 102)) s1_4_22
private theorem s0_103_11970 : Lower (oddPrimorial 103) 11970 615 :=
  lower_step 102 563 11970 627 12 (by decide) prime_102 s0_102_11970 s1_102_22
private theorem s1_103_22 : Upper (oddPrimorial 103) 22 12 :=
  upper_divisor_mono (oddPrimorial_dvd (by decide : 4 ≤ 103)) s1_4_22
private theorem s0_104_11970 : Lower (oddPrimorial 104) 11970 603 :=
  lower_step 103 569 11970 615 12 (by decide) prime_103 s0_103_11970 s1_103_22
private theorem s1_4_21 : Upper (oddPrimorial 4) 21 11 :=
  upper_base 21 11 (wheel_upper (by decide) (by decide +kernel))
private theorem s1_104_21 : Upper (oddPrimorial 104) 21 11 :=
  upper_divisor_mono (oddPrimorial_dvd (by decide : 4 ≤ 104)) s1_4_21
private theorem s0_105_11970 : Lower (oddPrimorial 105) 11970 592 :=
  lower_step 104 571 11970 603 11 (by decide) prime_104 s0_104_11970 s1_104_21
private theorem s1_105_21 : Upper (oddPrimorial 105) 21 11 :=
  upper_divisor_mono (oddPrimorial_dvd (by decide : 4 ≤ 105)) s1_4_21
private theorem s0_106_11970 : Lower (oddPrimorial 106) 11970 581 :=
  lower_step 105 577 11970 592 11 (by decide) prime_105 s0_105_11970 s1_105_21
private theorem s1_106_21 : Upper (oddPrimorial 106) 21 11 :=
  upper_divisor_mono (oddPrimorial_dvd (by decide : 4 ≤ 106)) s1_4_21
private theorem s0_107_11970 : Lower (oddPrimorial 107) 11970 570 :=
  lower_step 106 587 11970 581 11 (by decide) prime_106 s0_106_11970 s1_106_21
private theorem s1_107_21 : Upper (oddPrimorial 107) 21 11 :=
  upper_divisor_mono (oddPrimorial_dvd (by decide : 4 ≤ 107)) s1_4_21
private theorem s0_108_11970 : Lower (oddPrimorial 108) 11970 559 :=
  lower_step 107 593 11970 570 11 (by decide) prime_107 s0_107_11970 s1_107_21
private theorem s1_4_20 : Upper (oddPrimorial 4) 20 11 :=
  upper_base 20 11 (wheel_upper (by decide) (by decide +kernel))
private theorem s1_108_20 : Upper (oddPrimorial 108) 20 11 :=
  upper_divisor_mono (oddPrimorial_dvd (by decide : 4 ≤ 108)) s1_4_20
private theorem s0_109_11970 : Lower (oddPrimorial 109) 11970 548 :=
  lower_step 108 599 11970 559 11 (by decide) prime_108 s0_108_11970 s1_108_20
private theorem s1_109_20 : Upper (oddPrimorial 109) 20 11 :=
  upper_divisor_mono (oddPrimorial_dvd (by decide : 4 ≤ 109)) s1_4_20
private theorem s0_110_11970 : Lower (oddPrimorial 110) 11970 537 :=
  lower_step 109 601 11970 548 11 (by decide) prime_109 s0_109_11970 s1_109_20
private theorem s1_110_20 : Upper (oddPrimorial 110) 20 11 :=
  upper_divisor_mono (oddPrimorial_dvd (by decide : 4 ≤ 110)) s1_4_20
private theorem s0_111_11970 : Lower (oddPrimorial 111) 11970 526 :=
  lower_step 110 607 11970 537 11 (by decide) prime_110 s0_110_11970 s1_110_20
private theorem s1_111_20 : Upper (oddPrimorial 111) 20 11 :=
  upper_divisor_mono (oddPrimorial_dvd (by decide : 4 ≤ 111)) s1_4_20
private theorem s0_112_11970 : Lower (oddPrimorial 112) 11970 515 :=
  lower_step 111 613 11970 526 11 (by decide) prime_111 s0_111_11970 s1_111_20
private theorem s1_112_20 : Upper (oddPrimorial 112) 20 11 :=
  upper_divisor_mono (oddPrimorial_dvd (by decide : 4 ≤ 112)) s1_4_20
private theorem s0_113_11970 : Lower (oddPrimorial 113) 11970 504 :=
  lower_step 112 617 11970 515 11 (by decide) prime_112 s0_112_11970 s1_112_20
private theorem s1_113_20 : Upper (oddPrimorial 113) 20 11 :=
  upper_divisor_mono (oddPrimorial_dvd (by decide : 4 ≤ 113)) s1_4_20
private theorem s0_114_11970 : Lower (oddPrimorial 114) 11970 493 :=
  lower_step 113 619 11970 504 11 (by decide) prime_113 s0_113_11970 s1_113_20
private theorem s1_4_19 : Upper (oddPrimorial 4) 19 11 :=
  upper_base 19 11 (wheel_upper (by decide) (by decide +kernel))
private theorem s1_114_19 : Upper (oddPrimorial 114) 19 11 :=
  upper_divisor_mono (oddPrimorial_dvd (by decide : 4 ≤ 114)) s1_4_19
private theorem s0_115_11970 : Lower (oddPrimorial 115) 11970 482 :=
  lower_step 114 631 11970 493 11 (by decide) prime_114 s0_114_11970 s1_114_19
private theorem s1_115_19 : Upper (oddPrimorial 115) 19 11 :=
  upper_divisor_mono (oddPrimorial_dvd (by decide : 4 ≤ 115)) s1_4_19
private theorem s0_116_11970 : Lower (oddPrimorial 116) 11970 471 :=
  lower_step 115 641 11970 482 11 (by decide) prime_115 s0_115_11970 s1_115_19
private theorem s1_116_19 : Upper (oddPrimorial 116) 19 11 :=
  upper_divisor_mono (oddPrimorial_dvd (by decide : 4 ≤ 116)) s1_4_19
private theorem s0_117_11970 : Lower (oddPrimorial 117) 11970 460 :=
  lower_step 116 643 11970 471 11 (by decide) prime_116 s0_116_11970 s1_116_19
private theorem s1_117_19 : Upper (oddPrimorial 117) 19 11 :=
  upper_divisor_mono (oddPrimorial_dvd (by decide : 4 ≤ 117)) s1_4_19
private theorem s0_118_11970 : Lower (oddPrimorial 118) 11970 449 :=
  lower_step 117 647 11970 460 11 (by decide) prime_117 s0_117_11970 s1_117_19
private theorem s1_118_19 : Upper (oddPrimorial 118) 19 11 :=
  upper_divisor_mono (oddPrimorial_dvd (by decide : 4 ≤ 118)) s1_4_19
private theorem s0_119_11970 : Lower (oddPrimorial 119) 11970 438 :=
  lower_step 118 653 11970 449 11 (by decide) prime_118 s0_118_11970 s1_118_19
private theorem s1_119_19 : Upper (oddPrimorial 119) 19 11 :=
  upper_divisor_mono (oddPrimorial_dvd (by decide : 4 ≤ 119)) s1_4_19
private theorem s0_120_11970 : Lower (oddPrimorial 120) 11970 427 :=
  lower_step 119 659 11970 438 11 (by decide) prime_119 s0_119_11970 s1_119_19
private theorem s1_120_19 : Upper (oddPrimorial 120) 19 11 :=
  upper_divisor_mono (oddPrimorial_dvd (by decide : 4 ≤ 120)) s1_4_19
private theorem s0_121_11970 : Lower (oddPrimorial 121) 11970 416 :=
  lower_step 120 661 11970 427 11 (by decide) prime_120 s0_120_11970 s1_120_19
private theorem s1_4_18 : Upper (oddPrimorial 4) 18 10 :=
  upper_base 18 10 (wheel_upper (by decide) (by decide +kernel))
private theorem s1_121_18 : Upper (oddPrimorial 121) 18 10 :=
  upper_divisor_mono (oddPrimorial_dvd (by decide : 4 ≤ 121)) s1_4_18
private theorem s0_122_11970 : Lower (oddPrimorial 122) 11970 406 :=
  lower_step 121 673 11970 416 10 (by decide) prime_121 s0_121_11970 s1_121_18
private theorem s1_122_18 : Upper (oddPrimorial 122) 18 10 :=
  upper_divisor_mono (oddPrimorial_dvd (by decide : 4 ≤ 122)) s1_4_18
private theorem s0_123_11970 : Lower (oddPrimorial 123) 11970 396 :=
  lower_step 122 677 11970 406 10 (by decide) prime_122 s0_122_11970 s1_122_18
private theorem s1_123_18 : Upper (oddPrimorial 123) 18 10 :=
  upper_divisor_mono (oddPrimorial_dvd (by decide : 4 ≤ 123)) s1_4_18
private theorem s0_124_11970 : Lower (oddPrimorial 124) 11970 386 :=
  lower_step 123 683 11970 396 10 (by decide) prime_123 s0_123_11970 s1_123_18
private theorem s1_124_18 : Upper (oddPrimorial 124) 18 10 :=
  upper_divisor_mono (oddPrimorial_dvd (by decide : 4 ≤ 124)) s1_4_18
private theorem s0_125_11970 : Lower (oddPrimorial 125) 11970 376 :=
  lower_step 124 691 11970 386 10 (by decide) prime_124 s0_124_11970 s1_124_18
private theorem s1_125_18 : Upper (oddPrimorial 125) 18 10 :=
  upper_divisor_mono (oddPrimorial_dvd (by decide : 4 ≤ 125)) s1_4_18
private theorem s0_126_11970 : Lower (oddPrimorial 126) 11970 366 :=
  lower_step 125 701 11970 376 10 (by decide) prime_125 s0_125_11970 s1_125_18
private theorem s1_4_17 : Upper (oddPrimorial 4) 17 10 :=
  upper_base 17 10 (wheel_upper (by decide) (by decide +kernel))
private theorem s1_126_17 : Upper (oddPrimorial 126) 17 10 :=
  upper_divisor_mono (oddPrimorial_dvd (by decide : 4 ≤ 126)) s1_4_17
private theorem s0_127_11970 : Lower (oddPrimorial 127) 11970 356 :=
  lower_step 126 709 11970 366 10 (by decide) prime_126 s0_126_11970 s1_126_17
private theorem s1_127_17 : Upper (oddPrimorial 127) 17 10 :=
  upper_divisor_mono (oddPrimorial_dvd (by decide : 4 ≤ 127)) s1_4_17
private theorem s0_128_11970 : Lower (oddPrimorial 128) 11970 346 :=
  lower_step 127 719 11970 356 10 (by decide) prime_127 s0_127_11970 s1_127_17
private theorem s1_128_17 : Upper (oddPrimorial 128) 17 10 :=
  upper_divisor_mono (oddPrimorial_dvd (by decide : 4 ≤ 128)) s1_4_17
private theorem s0_129_11970 : Lower (oddPrimorial 129) 11970 336 :=
  lower_step 128 727 11970 346 10 (by decide) prime_128 s0_128_11970 s1_128_17
private theorem s1_129_17 : Upper (oddPrimorial 129) 17 10 :=
  upper_divisor_mono (oddPrimorial_dvd (by decide : 4 ≤ 129)) s1_4_17
private theorem s0_130_11970 : Lower (oddPrimorial 130) 11970 326 :=
  lower_step 129 733 11970 336 10 (by decide) prime_129 s0_129_11970 s1_129_17
private theorem s1_130_17 : Upper (oddPrimorial 130) 17 10 :=
  upper_divisor_mono (oddPrimorial_dvd (by decide : 4 ≤ 130)) s1_4_17
private theorem s0_131_11970 : Lower (oddPrimorial 131) 11970 316 :=
  lower_step 130 739 11970 326 10 (by decide) prime_130 s0_130_11970 s1_130_17
private theorem s1_131_17 : Upper (oddPrimorial 131) 17 10 :=
  upper_divisor_mono (oddPrimorial_dvd (by decide : 4 ≤ 131)) s1_4_17
private theorem s0_132_11970 : Lower (oddPrimorial 132) 11970 306 :=
  lower_step 131 743 11970 316 10 (by decide) prime_131 s0_131_11970 s1_131_17
private theorem s1_4_16 : Upper (oddPrimorial 4) 16 9 :=
  upper_base 16 9 (wheel_upper (by decide) (by decide +kernel))
private theorem s1_132_16 : Upper (oddPrimorial 132) 16 9 :=
  upper_divisor_mono (oddPrimorial_dvd (by decide : 4 ≤ 132)) s1_4_16
private theorem s0_133_11970 : Lower (oddPrimorial 133) 11970 297 :=
  lower_step 132 751 11970 306 9 (by decide) prime_132 s0_132_11970 s1_132_16
private theorem s1_133_16 : Upper (oddPrimorial 133) 16 9 :=
  upper_divisor_mono (oddPrimorial_dvd (by decide : 4 ≤ 133)) s1_4_16
private theorem s0_134_11970 : Lower (oddPrimorial 134) 11970 288 :=
  lower_step 133 757 11970 297 9 (by decide) prime_133 s0_133_11970 s1_133_16
private theorem s1_134_16 : Upper (oddPrimorial 134) 16 9 :=
  upper_divisor_mono (oddPrimorial_dvd (by decide : 4 ≤ 134)) s1_4_16
private theorem s0_135_11970 : Lower (oddPrimorial 135) 11970 279 :=
  lower_step 134 761 11970 288 9 (by decide) prime_134 s0_134_11970 s1_134_16
private theorem s1_135_16 : Upper (oddPrimorial 135) 16 9 :=
  upper_divisor_mono (oddPrimorial_dvd (by decide : 4 ≤ 135)) s1_4_16
private theorem s0_136_11970 : Lower (oddPrimorial 136) 11970 270 :=
  lower_step 135 769 11970 279 9 (by decide) prime_135 s0_135_11970 s1_135_16
private theorem s1_136_16 : Upper (oddPrimorial 136) 16 9 :=
  upper_divisor_mono (oddPrimorial_dvd (by decide : 4 ≤ 136)) s1_4_16
private theorem s0_137_11970 : Lower (oddPrimorial 137) 11970 261 :=
  lower_step 136 773 11970 270 9 (by decide) prime_136 s0_136_11970 s1_136_16
private theorem s1_137_16 : Upper (oddPrimorial 137) 16 9 :=
  upper_divisor_mono (oddPrimorial_dvd (by decide : 4 ≤ 137)) s1_4_16
private theorem s0_138_11970 : Lower (oddPrimorial 138) 11970 252 :=
  lower_step 137 787 11970 261 9 (by decide) prime_137 s0_137_11970 s1_137_16
private theorem s1_138_16 : Upper (oddPrimorial 138) 16 9 :=
  upper_divisor_mono (oddPrimorial_dvd (by decide : 4 ≤ 138)) s1_4_16
private theorem s0_139_11970 : Lower (oddPrimorial 139) 11970 243 :=
  lower_step 138 797 11970 252 9 (by decide) prime_138 s0_138_11970 s1_138_16
private theorem s1_4_15 : Upper (oddPrimorial 4) 15 8 :=
  upper_base 15 8 (wheel_upper (by decide) (by decide +kernel))
private theorem s1_139_15 : Upper (oddPrimorial 139) 15 8 :=
  upper_divisor_mono (oddPrimorial_dvd (by decide : 4 ≤ 139)) s1_4_15
private theorem s0_140_11970 : Lower (oddPrimorial 140) 11970 235 :=
  lower_step 139 809 11970 243 8 (by decide) prime_139 s0_139_11970 s1_139_15
private theorem s1_140_15 : Upper (oddPrimorial 140) 15 8 :=
  upper_divisor_mono (oddPrimorial_dvd (by decide : 4 ≤ 140)) s1_4_15
private theorem s0_141_11970 : Lower (oddPrimorial 141) 11970 227 :=
  lower_step 140 811 11970 235 8 (by decide) prime_140 s0_140_11970 s1_140_15
private theorem s1_141_15 : Upper (oddPrimorial 141) 15 8 :=
  upper_divisor_mono (oddPrimorial_dvd (by decide : 4 ≤ 141)) s1_4_15
private theorem s0_142_11970 : Lower (oddPrimorial 142) 11970 219 :=
  lower_step 141 821 11970 227 8 (by decide) prime_141 s0_141_11970 s1_141_15
private theorem s1_142_15 : Upper (oddPrimorial 142) 15 8 :=
  upper_divisor_mono (oddPrimorial_dvd (by decide : 4 ≤ 142)) s1_4_15
private theorem s0_143_11970 : Lower (oddPrimorial 143) 11970 211 :=
  lower_step 142 823 11970 219 8 (by decide) prime_142 s0_142_11970 s1_142_15
private theorem s1_143_15 : Upper (oddPrimorial 143) 15 8 :=
  upper_divisor_mono (oddPrimorial_dvd (by decide : 4 ≤ 143)) s1_4_15
private theorem s0_144_11970 : Lower (oddPrimorial 144) 11970 203 :=
  lower_step 143 827 11970 211 8 (by decide) prime_143 s0_143_11970 s1_143_15
private theorem s1_144_15 : Upper (oddPrimorial 144) 15 8 :=
  upper_divisor_mono (oddPrimorial_dvd (by decide : 4 ≤ 144)) s1_4_15
private theorem s0_145_11970 : Lower (oddPrimorial 145) 11970 195 :=
  lower_step 144 829 11970 203 8 (by decide) prime_144 s0_144_11970 s1_144_15
private theorem s1_145_15 : Upper (oddPrimorial 145) 15 8 :=
  upper_divisor_mono (oddPrimorial_dvd (by decide : 4 ≤ 145)) s1_4_15
private theorem s0_146_11970 : Lower (oddPrimorial 146) 11970 187 :=
  lower_step 145 839 11970 195 8 (by decide) prime_145 s0_145_11970 s1_145_15
private theorem s1_146_15 : Upper (oddPrimorial 146) 15 8 :=
  upper_divisor_mono (oddPrimorial_dvd (by decide : 4 ≤ 146)) s1_4_15
private theorem s0_147_11970 : Lower (oddPrimorial 147) 11970 179 :=
  lower_step 146 853 11970 187 8 (by decide) prime_146 s0_146_11970 s1_146_15
private theorem s1_4_14 : Upper (oddPrimorial 4) 14 8 :=
  upper_base 14 8 (wheel_upper (by decide) (by decide +kernel))
private theorem s1_147_14 : Upper (oddPrimorial 147) 14 8 :=
  upper_divisor_mono (oddPrimorial_dvd (by decide : 4 ≤ 147)) s1_4_14
private theorem s0_148_11970 : Lower (oddPrimorial 148) 11970 171 :=
  lower_step 147 857 11970 179 8 (by decide) prime_147 s0_147_11970 s1_147_14
private theorem s1_148_14 : Upper (oddPrimorial 148) 14 8 :=
  upper_divisor_mono (oddPrimorial_dvd (by decide : 4 ≤ 148)) s1_4_14
private theorem s0_149_11970 : Lower (oddPrimorial 149) 11970 163 :=
  lower_step 148 859 11970 171 8 (by decide) prime_148 s0_148_11970 s1_148_14
private theorem s1_149_14 : Upper (oddPrimorial 149) 14 8 :=
  upper_divisor_mono (oddPrimorial_dvd (by decide : 4 ≤ 149)) s1_4_14
private theorem s0_150_11970 : Lower (oddPrimorial 150) 11970 155 :=
  lower_step 149 863 11970 163 8 (by decide) prime_149 s0_149_11970 s1_149_14
private theorem s1_150_14 : Upper (oddPrimorial 150) 14 8 :=
  upper_divisor_mono (oddPrimorial_dvd (by decide : 4 ≤ 150)) s1_4_14
private theorem s0_151_11970 : Lower (oddPrimorial 151) 11970 147 :=
  lower_step 150 877 11970 155 8 (by decide) prime_150 s0_150_11970 s1_150_14
private theorem s1_151_14 : Upper (oddPrimorial 151) 14 8 :=
  upper_divisor_mono (oddPrimorial_dvd (by decide : 4 ≤ 151)) s1_4_14
private theorem s0_152_11970 : Lower (oddPrimorial 152) 11970 139 :=
  lower_step 151 881 11970 147 8 (by decide) prime_151 s0_151_11970 s1_151_14
private theorem s1_152_14 : Upper (oddPrimorial 152) 14 8 :=
  upper_divisor_mono (oddPrimorial_dvd (by decide : 4 ≤ 152)) s1_4_14
private theorem s0_153_11970 : Lower (oddPrimorial 153) 11970 131 :=
  lower_step 152 883 11970 139 8 (by decide) prime_152 s0_152_11970 s1_152_14
private theorem s1_153_14 : Upper (oddPrimorial 153) 14 8 :=
  upper_divisor_mono (oddPrimorial_dvd (by decide : 4 ≤ 153)) s1_4_14
private theorem s0_154_11970 : Lower (oddPrimorial 154) 11970 123 :=
  lower_step 153 887 11970 131 8 (by decide) prime_153 s0_153_11970 s1_153_14
private theorem s1_154_14 : Upper (oddPrimorial 154) 14 8 :=
  upper_divisor_mono (oddPrimorial_dvd (by decide : 4 ≤ 154)) s1_4_14
private theorem s0_155_11970 : Lower (oddPrimorial 155) 11970 115 :=
  lower_step 154 907 11970 123 8 (by decide) prime_154 s0_154_11970 s1_154_14
private theorem s1_155_14 : Upper (oddPrimorial 155) 14 8 :=
  upper_divisor_mono (oddPrimorial_dvd (by decide : 4 ≤ 155)) s1_4_14
private theorem s0_156_11970 : Lower (oddPrimorial 156) 11970 107 :=
  lower_step 155 911 11970 115 8 (by decide) prime_155 s0_155_11970 s1_155_14
private theorem s1_156_14 : Upper (oddPrimorial 156) 14 8 :=
  upper_divisor_mono (oddPrimorial_dvd (by decide : 4 ≤ 156)) s1_4_14
private theorem s0_157_11970 : Lower (oddPrimorial 157) 11970 99 :=
  lower_step 156 919 11970 107 8 (by decide) prime_156 s0_156_11970 s1_156_14
private theorem s1_4_13 : Upper (oddPrimorial 4) 13 7 :=
  upper_base 13 7 (wheel_upper (by decide) (by decide +kernel))
private theorem s1_157_13 : Upper (oddPrimorial 157) 13 7 :=
  upper_divisor_mono (oddPrimorial_dvd (by decide : 4 ≤ 157)) s1_4_13
private theorem s0_158_11970 : Lower (oddPrimorial 158) 11970 92 :=
  lower_step 157 929 11970 99 7 (by decide) prime_157 s0_157_11970 s1_157_13
private theorem s1_158_13 : Upper (oddPrimorial 158) 13 7 :=
  upper_divisor_mono (oddPrimorial_dvd (by decide : 4 ≤ 158)) s1_4_13
private theorem s0_159_11970 : Lower (oddPrimorial 159) 11970 85 :=
  lower_step 158 937 11970 92 7 (by decide) prime_158 s0_158_11970 s1_158_13
private theorem s1_159_13 : Upper (oddPrimorial 159) 13 7 :=
  upper_divisor_mono (oddPrimorial_dvd (by decide : 4 ≤ 159)) s1_4_13
private theorem s0_160_11970 : Lower (oddPrimorial 160) 11970 78 :=
  lower_step 159 941 11970 85 7 (by decide) prime_159 s0_159_11970 s1_159_13
private theorem s1_160_13 : Upper (oddPrimorial 160) 13 7 :=
  upper_divisor_mono (oddPrimorial_dvd (by decide : 4 ≤ 160)) s1_4_13
private theorem s0_161_11970 : Lower (oddPrimorial 161) 11970 71 :=
  lower_step 160 947 11970 78 7 (by decide) prime_160 s0_160_11970 s1_160_13
private theorem s1_161_13 : Upper (oddPrimorial 161) 13 7 :=
  upper_divisor_mono (oddPrimorial_dvd (by decide : 4 ≤ 161)) s1_4_13
private theorem s0_162_11970 : Lower (oddPrimorial 162) 11970 64 :=
  lower_step 161 953 11970 71 7 (by decide) prime_161 s0_161_11970 s1_161_13
private theorem s1_162_13 : Upper (oddPrimorial 162) 13 7 :=
  upper_divisor_mono (oddPrimorial_dvd (by decide : 4 ≤ 162)) s1_4_13
private theorem s0_163_11970 : Lower (oddPrimorial 163) 11970 57 :=
  lower_step 162 967 11970 64 7 (by decide) prime_162 s0_162_11970 s1_162_13
private theorem s1_163_13 : Upper (oddPrimorial 163) 13 7 :=
  upper_divisor_mono (oddPrimorial_dvd (by decide : 4 ≤ 163)) s1_4_13
private theorem s0_164_11970 : Lower (oddPrimorial 164) 11970 50 :=
  lower_step 163 971 11970 57 7 (by decide) prime_163 s0_163_11970 s1_163_13
private theorem s1_164_13 : Upper (oddPrimorial 164) 13 7 :=
  upper_divisor_mono (oddPrimorial_dvd (by decide : 4 ≤ 164)) s1_4_13
private theorem s0_165_11970 : Lower (oddPrimorial 165) 11970 43 :=
  lower_step 164 977 11970 50 7 (by decide) prime_164 s0_164_11970 s1_164_13
private theorem s1_165_13 : Upper (oddPrimorial 165) 13 7 :=
  upper_divisor_mono (oddPrimorial_dvd (by decide : 4 ≤ 165)) s1_4_13
private theorem s0_166_11970 : Lower (oddPrimorial 166) 11970 36 :=
  lower_step 165 983 11970 43 7 (by decide) prime_165 s0_165_11970 s1_165_13
private theorem s1_166_13 : Upper (oddPrimorial 166) 13 7 :=
  upper_divisor_mono (oddPrimorial_dvd (by decide : 4 ≤ 166)) s1_4_13
private theorem s0_167_11970 : Lower (oddPrimorial 167) 11970 29 :=
  lower_step 166 991 11970 36 7 (by decide) prime_166 s0_166_11970 s1_166_13
private theorem s1_167_13 : Upper (oddPrimorial 167) 13 7 :=
  upper_divisor_mono (oddPrimorial_dvd (by decide : 4 ≤ 167)) s1_4_13
private theorem s0_168_11970 : Lower (oddPrimorial 168) 11970 22 :=
  lower_step 167 997 11970 29 7 (by decide) prime_167 s0_167_11970 s1_167_13
private theorem s1_4_12 : Upper (oddPrimorial 4) 12 7 :=
  upper_base 12 7 (wheel_upper (by decide) (by decide +kernel))
private theorem s1_168_12 : Upper (oddPrimorial 168) 12 7 :=
  upper_divisor_mono (oddPrimorial_dvd (by decide : 4 ≤ 168)) s1_4_12
private theorem s0_169_11970 : Lower (oddPrimorial 169) 11970 15 :=
  lower_step 168 1009 11970 22 7 (by decide) prime_168 s0_168_11970 s1_168_12
private theorem s1_169_12 : Upper (oddPrimorial 169) 12 7 :=
  upper_divisor_mono (oddPrimorial_dvd (by decide : 4 ≤ 169)) s1_4_12
private theorem s0_170_11970 : Lower (oddPrimorial 170) 11970 8 :=
  lower_step 169 1013 11970 15 7 (by decide) prime_169 s0_169_11970 s1_169_12
private theorem s1_170_12 : Upper (oddPrimorial 170) 12 7 :=
  upper_divisor_mono (oddPrimorial_dvd (by decide : 4 ≤ 170)) s1_4_12
private theorem s0_171_11970 : Lower (oddPrimorial 171) 11970 1 :=
  lower_step 170 1019 11970 8 7 (by decide) prime_170 s0_170_11970 s1_170_12
theorem cap171 : JacobsthalLean.IsJacobsthalBound (JacobsthalFormal.primorial 171) 23940 := by
  rw [primorial_parity (by decide : 0 < (171 : ℕ))]
  exact jacobsthal_of_odd_lower (oddPrimorial_odd 171) (lower_weaken (by decide : 1 ≤ 1) s0_171_11970)
end JacobsthalH188




namespace SharpBounds
open JacobsthalFormal JacobsthalLean

private theorem cap_bridge
    (h : IsJacobsthalBound (JacobsthalFormal.primorial 171) 23940) :
    JacobsthalB1Zf504623Bound 23940 := by
  refine ⟨by norm_num, ?_⟩
  intro r _ hr
  dsimp only
  intro a
  have hdiv : (∏ i ∈ Finset.range r, Nat.nth Nat.Prime i) ∣ JacobsthalFormal.primorial 171 := by
    unfold JacobsthalFormal.primorial prefixPrimes
    rw [Finset.prod_image (fun a _ b _ e => primeAt_strictMono.injective e)]
    exact Finset.prod_dvd_prod_of_subset _ _ primeAt (Finset.range_mono (by omega))
  have hc := h.2 (a : ℤ)
  rw [coprimeCount_eq_intervalCount] at hc
  obtain ⟨z, hz⟩ := Finset.card_pos.mp (show 0 < (survivors _ _ _).card from hc)
  obtain ⟨hz, hcop⟩ := Finset.mem_filter.mp hz
  obtain ⟨hl, hu⟩ := Finset.mem_Ioc.mp hz
  have hn : (z.toNat : ℤ) = z := Int.toNat_of_nonneg (by omega)
  have hnat : z.natAbs = z.toNat := by omega
  refine ⟨z.toNat-a, by omega, ?_, ?_⟩
  · exact_mod_cast (show z.toNat-a ≤ 23940 by omega)
  · rw [Nat.add_sub_of_le (by omega : a ≤ z.toNat), ← hnat]
    exact hcop.of_dvd_right hdiv
theorem target_bound : JacobsthalB1Zf504623Bound 23940 := cap_bridge JacobsthalH188.cap171

end SharpBounds
#print axioms SharpBounds.target_bound
