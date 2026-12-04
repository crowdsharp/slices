import TwinJacobsthal.Pass96VFastSteps

namespace TwinJacobsthal.Pass106
open Pass96
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

/-- The first k multiples of p, represented by their bit positions. -/
def multiples (p : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => multiples p k ||| (1 <<< (k*p))

private theorem bits_multiples (p k i : ℕ) :
    (multiples p k).testBit i = true ↔ ∃ j<k,i=j*p := by
  induction k with
  | zero => simp [multiples]
  | succ k ih =>
    rw [multiples,Nat.testBit_or,Bool.or_eq_true,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow,decide_eq_true_eq,ih]
    constructor
    · rintro (⟨j,h,e⟩|e)
      · exact ⟨j,by omega,e⟩
      · exact ⟨k,by omega,e.symm⟩
    · rintro ⟨j,h,e⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with h|rfl
      · exact Or.inl ⟨j,h,e⟩
      · exact Or.inr e.symm

def segmentMask (p start width : ℕ) :=
  multiples p ((width+p)/p+1) >>> (start%p)

theorem bit_segmentMask {p start width i : ℕ} (hp : 0<p) (hi : i<width) :
    (segmentMask p start width).testBit i = true ↔ p ∣ start+i := by
  rw [segmentMask,Nat.testBit_shiftRight,bits_multiples]
  have equiv : p ∣ i+start%p ↔ p ∣ start+i := by
    rw [Nat.dvd_iff_mod_eq_zero,Nat.dvd_iff_mod_eq_zero,Nat.add_mod, Nat.mod_mod,
      Nat.add_comm (i%p),←Nat.add_mod]
  rw [←equiv]
  constructor
  · rintro ⟨j,_,h⟩; exact ⟨j,by simpa [Nat.mul_comm,Nat.add_comm] using h⟩
  · rintro ⟨j,h⟩
    refine ⟨j,Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hp).mpr ?_),?_⟩
    · have := Nat.mod_lt start hp
      simp only [Nat.mul_comm p j] at h ⊢
      omega
    · simpa [Nat.mul_comm,Nat.add_comm] using h

def compositeMask (start width : ℕ) : List ℕ → ℕ
  | [] => 0
  | p::ps => segmentMask p start width ||| compositeMask start width ps

theorem bit_compositeMask {ps : List ℕ} {start width i : ℕ}
    (hs : ∀ p∈ps,0<p) (hi : i<width) :
    (compositeMask start width ps).testBit i = true ↔ ∃ p∈ps,p ∣ start+i := by
  induction ps with
  | nil => simp [compositeMask]
  | cons p ps ih =>
    rw [compositeMask,Nat.testBit_or,Bool.or_eq_true,bit_segmentMask (hs p (by simp)) hi,
      ih (fun d h => hs d (by simp [h]))]
    simp

def divisors : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823,827,829,839,853,857,859,863,877,881,883,887,907,911,919,929,937,941,947,953,967,971,977,983,991,997]

private def basePrimes : List ℕ := [2,3,5,7,11,13,17,19,23,29,31]

private theorem complete (p : Fin 1001) (hp : p.val.Prime) : p.val∈divisors := by
  by_cases hs : p.val<32
  · have hb : ∀ a : Fin 32, a.val.Prime → a.val∈divisors := by decide +kernel
    exact hb ⟨_,hs⟩ hp
  have hc : (List.range' 32 969).all (fun a =>
      basePrimes.any (fun r => a%r==0) || divisors.contains a)=true := by decide +kernel
  have mem : p.val∈List.range' 32 969 := by
    rw [List.mem_range']; exact ⟨p.val-32,by have := p.isLt; omega,by simp only [one_mul]; omega⟩
  have hh := List.all_eq_true.mp hc p.val mem
  simp only [Bool.or_eq_true] at hh
  rcases hh with h|h
  · obtain ⟨r,hr,e⟩ := List.any_eq_true.mp h
    have hdiv := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp e)
    have hb : ∀ r∈basePrimes, 2≤r ∧ r≤31 := by decide +kernel
    rcases (Nat.dvd_prime hp).mp hdiv with he|he <;> have := hb r hr <;> omega
  · exact List.contains_iff_mem.mp h

private theorem valid : ∀ p∈divisors, 2≤p ∧ p≤1000 := by decide +kernel

theorem segment_prime {start width i : ℕ} (hs : 1000<start) (hi : i<width)
    (hu : start+width≤1000001) :
    (compositeMask start width divisors).testBit i = false ↔ (start+i).Prime := by
  have hb := bit_compositeMask (start:=start) (ps:=divisors) (fun p h => by have := (valid p h).1; omega) hi
  rw [Bool.eq_false_iff]
  change (¬(compositeMask start width divisors).testBit i = true) ↔ _
  rw [hb]
  constructor
  · intro h
    by_contra hn
    let n := start+i
    have hsq := Nat.minFac_sq_le_self (show 0<n by dsimp [n]; omega) hn
    have hlt : n.minFac<1001 := by
      by_contra! h
      have hh := Nat.pow_le_pow_left h 2
      dsimp [n] at hsq hh
      omega
    have hpr := Nat.minFac_prime (show n≠1 by dsimp [n]; omega)
    exact h ⟨n.minFac,complete ⟨_,hlt⟩ hpr,Nat.minFac_dvd n⟩
  · rintro hn ⟨p,hp,hd⟩
    rcases (Nat.dvd_prime hn).mp hd with h|h <;> have hv := valid p hp <;> omega

def maskRun (start mask : ℕ) : ℕ → ℕ → (ℕ × ℕ) → (ℕ × ℕ)
  | _,0,B => B
  | i,k+1,B =>
    let n := start+i
    let b := if mask.testBit i then B else (B.1*(n-2)/n,B.2*(n-2)/n+1)
    maskRun start mask (i+1) k b

theorem maskRun_sound {start width : ℕ} (hs : 1000<start) (hu : start+width≤1000001)
    (i k : ℕ) (hik : i+k≤width) (B : ℕ × ℕ) :
    maskRun start (compositeMask start width divisors) i k B = run (start+i) k B := by
  induction k generalizing i B with
  | zero => rfl
  | succ k ih =>
    rw [maskRun,run,ih _ (by omega)]
    congr 1
    unfold step
    by_cases h : (compositeMask start width divisors).testBit i = false
    · have hp := (segment_prime hs (by omega : i<width) hu).mp h
      simp [h,hp,show 5≤start+i by omega]
    · have hn := fun hp => h ((segment_prime hs (by omega : i<width) hu).mpr hp)
      simp [Bool.eq_true_of_not_eq_false h,if_neg (fun H : Nat.Prime (start+i) ∧ 5≤start+i => hn H.1)]

/-- One checked segment advances the same scaled Euler-product bracket as Pass 96. -/
theorem segment_sound {n width : ℕ} {B C : ℕ × ℕ} (hs : 1000<n) (hu : n+width≤1000001)
    (he : maskRun n (compositeMask n width divisors) 0 width B = C)
    (hb : Bracket n B) : Bracket (n+width) C := by
  have h := maskRun_sound hs hu 0 width (by omega) B
  simp only [Nat.add_zero] at h
  rw [h] at he
  exact he ▸ run_sound width hb

private theorem maskRun_congr (start a b i k : ℕ) (B : ℕ × ℕ)
    (h : ∀ j, i ≤ j → j < i + k → a.testBit j=b.testBit j) :
    maskRun start a i k B=maskRun start b i k B := by
  induction k generalizing i B with
  | zero => rfl
  | succ k ih =>
    simp only [maskRun, h i le_rfl (by omega)]
    apply ih; intro j hj hk; exact h j (by omega) (by omega)

theorem segment_sound_trim {n width : ℕ} {B C : ℕ × ℕ} (hs : 1000<n) (hu : n+width≤1000001)
    (he : maskRun n ((compositeMask n width divisors)%2^width) 0 width B = C)
    (hb : Bracket n B) : Bracket (n+width) C := by
  apply segment_sound hs hu _ hb
  refine Eq.trans (maskRun_congr _ _ _ _ _ _ ?_) he
  intro j _ hj
  simp [Nat.testBit_mod_two_pow,show j<width by omega]

end TwinJacobsthal.Pass106
