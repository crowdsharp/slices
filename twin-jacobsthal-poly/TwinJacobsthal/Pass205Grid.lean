import TwinJacobsthal.Pass203RungInterval

namespace TwinJacobsthal.Pass205
open Pass173
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 6500000

noncomputable def gridCut (N q d : ℕ) : ℝ := (q:ℝ)*N/d

noncomputable def gridTheta (N q d : ℕ) : ℝ :=
  Pass100.primeLogBefore (⌊gridCut N q d⌋₊+1)

private noncomputable def gridBlock (q n k : ℕ) : ℝ :=
  (∑ j ∈ Finset.Icc 1 (q-1), if q*k+j≤n then (1:ℝ) else 0) -
    (q-1:ℕ)*(if q*(k+1)≤n then (1:ℝ) else 0)

private theorem grid_block_eval {q : ℕ} (hq : 0<q) (n k : ℕ) :
    gridBlock q n k = if n/q=k then ((n%q:ℕ):ℝ) else 0 := by
  have hStart : k≤n/q ↔ q*k≤n := by rw [Nat.le_div_iff_mul_le hq,Nat.mul_comm k q]
  have hEnd : n/q<k+1 ↔ n<q*(k+1) := by rw [Nat.div_lt_iff_lt_mul hq,Nat.mul_comm (k+1) q]
  have hSucc : q*(k+1)=q*k+q := by ring
  unfold gridBlock
  by_cases hk : n/q=k
  · have h₁ := hStart.mp hk.ge
    have h₂ := hEnd.mp (by omega)
    have hmod : n%q+q*k=n := by simpa only [hk] using Nat.mod_add_div n q
    rw [if_pos hk,if_neg (by omega : ¬q*(k+1)≤n),mul_zero,sub_zero]
    have he : (Finset.Icc 1 (q-1)).filter (fun j => q*k+j≤n) = Finset.Icc 1 (n%q) := by
      ext j
      have hlt := Nat.mod_lt n hq
      simp only [Finset.mem_filter,Finset.mem_Icc]
      omega
    rw [← Finset.sum_filter,he]
    simp
  · rw [if_neg hk]
    by_cases hu : n/q<k
    · have he : ¬q*k≤n := fun h => (not_le_of_gt hu) (hStart.mpr h)
      rw [if_neg (by omega : ¬q*(k+1)≤n),mul_zero,sub_zero]
      exact Finset.sum_eq_zero (fun j _ => if_neg (by omega))
    · have he : q*(k+1)≤n := by
        have hf : ¬ n/q<k+1 := by omega
        exact le_of_not_gt (fun h => hf (hEnd.mpr h))
      rw [if_pos he]
      rw [Finset.sum_congr rfl (show ∀ j ∈ Finset.Icc 1 (q-1), (if q*k+j≤n then (1:ℝ) else 0)=1 by
        intro j hj
        have := (Finset.mem_Icc.mp hj).2
        exact if_pos (by omega))]
      simp

private theorem grid_eval {q n : ℕ} (hq : 0<q) (hn : q≤n) (K : ℕ) :
    (∑ k ∈ Finset.Icc 1 K, gridBlock q n k) = if n/q≤K then ((n%q:ℕ):ℝ) else 0 := by
  simp_rw [grid_block_eval hq]
  have hq₁ : 1≤n/q := (Nat.le_div_iff_mul_le hq).mpr (by simpa using hn)
  by_cases h : n/q≤K
  · rw [if_pos h,Finset.sum_eq_single (n/q)]
    · simp
    · intro b _ hb
      exact if_neg (Ne.symm hb)
    · exact fun hh => (hh (Finset.mem_Icc.mpr ⟨hq₁,h⟩)).elim
  · rw [if_neg h]
    exact Finset.sum_eq_zero (fun k hk => if_neg (by have := (Finset.mem_Icc.mp hk).2; omega))

private theorem grid_fractional {q : ℕ} (hq : 0<q) (K : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    let n := ⌊(q:ℝ)*x⌋₊
    let r := ∑ k ∈ Finset.Icc 1 K, gridBlock q n k
    r/q ≤ x-(⌊x⌋₊:ℝ) ∧
      x-(⌊x⌋₊:ℝ) ≤ (r+1+(q-1:ℕ)*(if q*(K+1)≤n then (1:ℝ) else 0))/q := by
  let n := ⌊(q:ℝ)*x⌋₊
  let v := ⌊x⌋₊
  have hqR : (0:ℝ)<q := by exact_mod_cast hq
  have hprod : 0≤(q:ℝ)*x := by positivity
  have hn : q≤n := Nat.le_floor (by simpa using mul_le_mul_of_nonneg_left hx hqR.le)
  have hnlo : (n:ℝ)≤(q:ℝ)*x := Nat.floor_le hprod
  have hnhi : (q:ℝ)*x<(n:ℝ)+1 := Nat.lt_floor_add_one _
  have hvlo : (v:ℝ)≤x := Nat.floor_le (by linarith only [hx])
  have hvhi : x<(v:ℝ)+1 := Nat.lt_floor_add_one _
  have hqv : n/q=v := by
    have h₁ : q*v≤n := Nat.le_floor (by push_cast; exact mul_le_mul_of_nonneg_left hvlo hqR.le)
    have h₂ : n<q*(v+1) := by
      exact_mod_cast hnlo.trans_lt (mul_lt_mul_of_pos_left hvhi hqR)
    exact Nat.div_eq_of_lt_le (by simpa only [Nat.mul_comm v q] using h₁)
      (by simpa only [Nat.mul_comm (v+1) q] using h₂)
  have hmod : ((n%q:ℕ):ℝ)=(n:ℝ)-(q:ℝ)*v := by
    apply eq_sub_of_add_eq
    exact_mod_cast (show n%q+q*v=n by simpa only [hqv] using Nat.mod_add_div n q)
  have hEnd : n/q<K+1 ↔ n<q*(K+1) := by rw [Nat.div_lt_iff_lt_mul hq,Nat.mul_comm (K+1) q]
  dsimp only
  change (∑ k ∈ Finset.Icc 1 K, gridBlock q n k)/q ≤ x-(v:ℝ) ∧
    x-(v:ℝ) ≤ ((∑ k ∈ Finset.Icc 1 K, gridBlock q n k)+1+
      (q-1:ℕ)*(if q*(K+1)≤n then (1:ℝ) else 0))/q
  rw [grid_eval hq hn,hmod]
  by_cases h : n/q ≤ K
  · have he := hEnd.mp (by omega)
    rw [if_pos h,if_neg (by omega : ¬q*(K+1)≤n),mul_zero,add_zero]
    exact ⟨(div_le_iff₀ hqR).mpr (by nlinarith only [hnlo]),
      (le_div_iff₀ hqR).mpr (by nlinarith only [hnhi])⟩
  · have he : q*(K+1)≤n := le_of_not_gt (fun he => h (Nat.lt_succ_iff.mp (hEnd.mpr he)))
    rw [if_neg h,if_pos he,zero_div,zero_add,mul_one,Nat.cast_sub (by omega : 1≤q),Nat.cast_one]
    exact ⟨sub_nonneg.mpr hvlo,(le_div_iff₀ hqR).mpr
      (by nlinarith only [mul_le_mul_of_nonneg_left hvhi.le hqR.le])⟩

theorem grid_indicator_sum {N q d : ℕ} (hq : 0<q) (hd : q≤d) :
    (∑ p ∈ (N+1).primesBelow, (if d≤⌊(q:ℝ)*((N:ℝ)/p)⌋₊ then (1:ℝ) else 0)*Real.log p) =
      gridTheta N q d := by
  let P := (N+1).primesBelow
  let r := gridCut N q d
  have hdR : (0:ℝ)<d := by exact_mod_cast hq.trans_le hd
  have hr : 0≤r := by unfold r gridCut; positivity
  have hrN : r≤N := by
    apply (div_le_iff₀ hdR).mpr
    have h : (q:ℝ)≤d := by exact_mod_cast hd
    simpa only [mul_comm (d:ℝ)] using mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α:=ℝ) N)
  have hset : P.filter (fun p : ℕ => d≤⌊(q:ℝ)*((N:ℝ)/p)⌋₊) = (⌊r⌋₊+1).primesBelow := by
    ext p
    simp only [P,Finset.mem_filter,Nat.mem_primesBelow,Nat.lt_succ_iff]
    have hiff (hp : p.Prime) : d≤⌊(q:ℝ)*((N:ℝ)/p)⌋₊ ↔ p≤⌊r⌋₊ := by
      have hpR : (0:ℝ)<p := by exact_mod_cast hp.pos
      rw [Nat.le_floor_iff (by positivity : 0≤(q:ℝ)*((N:ℝ)/p)),Nat.le_floor_iff hr]
      change (d:ℝ) ≤ (q:ℝ)*((N:ℝ)/p) ↔ (p:ℝ) ≤ (q:ℝ)*(N:ℝ)/d
      rw [← mul_div_assoc,le_div_iff₀ hpR,le_div_iff₀ hdR,mul_comm (d:ℝ)]
    constructor
    · rintro ⟨⟨_,hp⟩,h⟩
      exact ⟨(hiff hp).mp h,hp⟩
    · rintro ⟨h,hp⟩
      have hN : ⌊r⌋₊ ≤ N := by exact_mod_cast (Nat.floor_le hr).trans hrN
      exact ⟨⟨h.trans hN,hp⟩,(hiff hp).mpr h⟩
  simp only [ite_mul,one_mul,zero_mul]
  rw [← Finset.sum_filter]
  change (∑ p ∈ P.filter _,Real.log p) = _
  rw [hset,gridTheta,Pass100.primeLogBefore]

noncomputable def gridLowerSum (N q K : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 K,
    ((∑ j ∈ Finset.Icc 1 (q-1), gridTheta N q (q*k+j))-(q-1:ℕ)*gridTheta N q (q*(k+1)))

/-- The signed sums of a finite grid enclose the real floor-rounding sum. -/
theorem weighted_rounding_grid (N : ℕ) {q : ℕ} (hq : 0<q) (K : ℕ) :
    gridLowerSum N q K/q ≤ roundingSum N ∧
    roundingSum N ≤ (gridLowerSum N q K+Pass100.primeLogBefore (N+1)+
      (q-1:ℕ)*gridTheta N q (q*(K+1)))/q := by
  let P := (N+1).primesBelow
  let grid (p : ℕ) := ⌊(q:ℝ)*((N:ℝ)/p)⌋₊
  let f (d p : ℕ) : ℝ := if d≤grid p then 1 else 0
  let A (p : ℕ) : ℝ := ∑ k ∈ Finset.Icc 1 K, gridBlock q (grid p) k
  have hterm (p : ℕ) (hp : p ∈ P) :
      A p/q*Real.log p ≤ ((N:ℝ)/p-(N/p:ℕ))*Real.log p ∧
      ((N:ℝ)/p-(N/p:ℕ))*Real.log p ≤
        (A p+1+(q-1:ℕ)*f (q*(K+1)) p)/q*Real.log p := by
    have hpr := Nat.prime_of_mem_primesBelow hp
    have hle := Nat.lt_succ_iff.mp (Nat.mem_primesBelow.mp hp).1
    have hx : (1:ℝ)≤(N:ℝ)/p := (le_div_iff₀ (by exact_mod_cast hpr.pos)).mpr
      (by simpa using (show (p:ℝ)≤N by exact_mod_cast hle))
    have hln := Real.log_nonneg (by exact_mod_cast hpr.one_le : (1:ℝ)≤p)
    have h := grid_fractional hq K hx
    dsimp only at h
    rw [Nat.floor_div_natCast,Nat.floor_natCast] at h
    exact ⟨mul_le_mul_of_nonneg_right h.1 hln,mul_le_mul_of_nonneg_right h.2 hln⟩
  have hi (d : ℕ) (hd : q≤d) : (∑ p ∈ P, f d p*Real.log p) = gridTheta N q d :=
    grid_indicator_sum hq hd
  have hsum : (∑ p ∈ P, A p*Real.log p) = gridLowerSum N q K := by
    simp only [A,Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k hk
    have hqk : q≤q*k := by
      simpa only [mul_one] using Nat.mul_le_mul_left q (Finset.mem_Icc.mp hk).1
    simp only [gridBlock,sub_mul,Finset.sum_sub_distrib,Finset.sum_mul,mul_assoc,← Finset.mul_sum]
    rw [Finset.sum_comm]
    change (∑ j ∈ Finset.Icc 1 (q-1), ∑ p ∈ P, f (q*k+j) p*Real.log p) -
      (q-1:ℕ)*(∑ p ∈ P, f (q*(k+1)) p*Real.log p) = _
    rw [hi _ (hqk.trans (Nat.mul_le_mul_left q (Nat.le_succ k)))]
    apply congrArg (fun w : ℝ => w-(q-1:ℕ)*gridTheta N q (q*(k+1)))
    exact Finset.sum_congr rfl (fun j _ => hi _ (hqk.trans (Nat.le_add_right _ _)))
  have hL := Finset.sum_le_sum (fun p hp => (hterm p hp).1)
  have hU := Finset.sum_le_sum (fun p hp => (hterm p hp).2)
  simp only [div_mul_eq_mul_div,← Finset.sum_div] at hL hU
  rw [hsum] at hL
  simp only [add_mul,one_mul,mul_assoc,Finset.sum_add_distrib,← Finset.sum_mul] at hU
  have hEnd : q≤q*(K+1) := by simpa only [mul_one] using Nat.mul_le_mul_left q (by omega : 1≤K+1)
  simp only [← Finset.mul_sum] at hU
  rw [hsum,hi _ hEnd] at hU
  exact ⟨hL,hU⟩

end
end TwinJacobsthal.Pass205
