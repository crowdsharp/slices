import JacobsthalFormal.CountBridge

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
    have ha := Int.emod_add_ediv a p
    have hrewrite : a + n = (a % p + n) + (p : ℤ) * (a / p) := by omega
    rw [hrewrite, Int.add_mul_ediv_left _ _ hpz.ne']
    omega
  rw [he]
  have hlo : (n : ℤ) / p ≤ (a % p + n) / p := Int.ediv_le_ediv hpz (by omega)
  have hhi : (a % p + n) / p ≤ ((n : ℤ) + p - 1) / p :=
    Int.ediv_le_ediv hpz (by omega)
  have hc : ((n + p - 1 : ℕ) : ℤ) = (n : ℤ) + p - 1 := by omega
  rw [← hc] at hhi
  have he1 : ((n / p : ℕ) : ℤ) = (n : ℤ) / p := Int.ofNat_ediv n p
  have he2 : (((n + p - 1) / p : ℕ) : ℤ) = ((n + p - 1 : ℕ) : ℤ) / p :=
    Int.ofNat_ediv (n + p - 1) p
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

#print axioms jacobsthal_of_lower
#print axioms lower_delete
#print axioms upper_delete
end JacobsthalFormal
