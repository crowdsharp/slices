import TwinJacobsthal.Pass159ShiftedCount

namespace TwinJacobsthal.Pass161
open Pass128
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 12000

/-- Sort the reference and target supports in the same order. Every target
prime at a given rank is at least the corresponding reference prime. -/
theorem prime_support_embedding {z : ℝ} (Q : Finset ℕ)
    (hprime : ∀ p ∈ Q, p.Prime ∧ 5 ≤ p)
    (hcard : Q.card = (strictSievePrimes z).card) :
    ∃ e : ℕ ↪ ℕ, (strictSievePrimes z).map e = Q ∧
      ∀ p ∈ strictSievePrimes z, p ≤ e p := by
  let P := strictSievePrimes z
  let source := P.orderIsoOfFin rfl
  let target := Q.orderIsoOfFin hcard
  let rank (p : ℕ) (hp : p ∈ P) := source.symm ⟨p,hp⟩
  let pick (p : ℕ) (hp : p ∈ P) : ℕ := (target (rank p hp)).val
  have hmem (p : ℕ) (hp : p ∈ P) : pick p hp ∈ Q := (target (rank p hp)).property
  let M := Q.sup id + 1
  let f (p : ℕ) : ℕ := if hp : p ∈ P then pick p hp else p + M
  have hsmall {p : ℕ} (hp : p ∈ P) : f p < M := by
    dsimp [f]
    rw [dif_pos hp]
    have h := Finset.le_sup (f:=id) (hmem p hp)
    exact Nat.lt_succ_of_le h
  have hlarge {p : ℕ} (hp : p ∉ P) : M ≤ f p := by
    dsimp [f]
    rw [dif_neg hp]
    omega
  have hinj : Function.Injective f := by
    intro p q he
    by_cases hp : p ∈ P
    · by_cases hq : q ∈ P
      · have heq : pick p hp = pick q hq := by
          simpa only [f,dif_pos hp,dif_pos hq] using he
        have ht : target (rank p hp) = target (rank q hq) := Subtype.ext heq
        have hs := source.symm.injective (target.injective ht)
        exact congrArg Subtype.val hs
      · have hh := hsmall hp
        rw [he] at hh
        exact False.elim (not_lt_of_ge (hlarge hq) hh)
    · by_cases hq : q ∈ P
      · have hh := hsmall hq
        rw [←he] at hh
        exact False.elim (not_lt_of_ge (hlarge hp) hh)
      · simpa only [f,dif_neg hp,dif_neg hq,Nat.add_right_cancel_iff] using he
  let e : ℕ ↪ ℕ := ⟨f,hinj⟩
  refine ⟨e,?_,?_⟩
  · change P.map e = Q
    have hsubset : P.map e ⊆ Q := by
      intro q hq
      obtain ⟨p,hp,rfl⟩ := Finset.mem_map.mp hq
      change f p ∈ Q
      simpa only [f,dif_pos hp] using hmem p hp
    exact Finset.eq_of_subset_of_card_le hsubset (by simpa [Finset.card_map] using hcard.le)
  · intro p hp
    change p ≤ f p
    have hpP : p ∈ P := hp
    rw [show f p = pick p hpP by simp only [f,dif_pos hpP]]
    by_contra h
    have hlt : pick p hpP < p := lt_of_not_ge h
    let j := rank p hpP
    let g (k : Fin (j.val+1)) : Fin P.card := Fin.castLE (by have := j.isLt; omega) k
    have hsmallRank (k : Fin (j.val+1)) : (target (g k)).val < p := by
      have hle : g k ≤ j := Fin.mk_le_mk.mpr (Nat.le_of_lt_succ k.isLt)
      have hmon : (target (g k)).val ≤ (target j).val := target.monotone hle
      exact hmon.trans_lt hlt
    have hmark (k : Fin (j.val+1)) : (target (g k)).val ∈ P := by
      have hq := hprime _ (target (g k)).property
      have hltz := (mem_strictSievePrimes z p |>.mp hp).2.2
      exact (mem_strictSievePrimes z _).mpr
        ⟨hq.1,hq.2,(by exact_mod_cast hsmallRank k : ((target (g k)).val:ℝ) < p).trans hltz⟩
    let s (k : Fin (j.val+1)) := rank _ (hmark k)
    have hltj (k : Fin (j.val+1)) : s k < j := by
      apply source.symm.strictMono
      change (target (g k)).val < p
      exact hsmallRank k
    let G (k : Fin (j.val+1)) : Fin j.val := ⟨(s k).val,hltj k⟩
    have hG : Function.Injective G := by
      intro v u heq
      have heq' : (G v).val = (G u).val := congrArg Fin.val heq
      have hs : s v = s u := Fin.ext heq'
      have hsub := source.symm.injective hs
      have ht' := congrArg Subtype.val hsub
      have ht : target (g v) = target (g u) := Subtype.ext ht'
      have hg := congrArg Fin.val (target.injective ht)
      exact Fin.ext hg
    have hbad := Fintype.card_le_of_injective G hG
    simp only [Fintype.card_fin] at hbad
    omega

theorem count_of_equal_card {z : ℝ} (hlog : 9600016 ≤ Real.log z) (hz : 1 < z)
    (Q : Finset ℕ) (hprime : ∀ p ∈ Q, p.Prime ∧ 5 ≤ p)
    (hcard : Q.card = (strictSievePrimes z).card) (A : ℕ → Finset ℕ)
    (hres : ∀ p ∈ Q, ∀ a ∈ A p, a < p) (hcap : ∀ p ∈ Q, (A p).card ≤ 2)
    (L : ℕ) (hL : z^(2201/512:ℝ) ≤ L) :
    (36/10^5:ℝ)*(L:ℝ)*sieveV z-1 ≤
      (((Finset.range L).filter fun t => ∀ p ∈ Q, t%p ∉ A p).card:ℝ) := by
  obtain ⟨e,he,hup⟩ := prime_support_embedding Q hprime hcard
  have hq (p : ℕ) (hp : p ∈ strictSievePrimes z) : (e p).Prime := by
    apply (hprime (e p) _).1
    rw [←he]
    exact Finset.mem_map.mpr ⟨p,hp,rfl⟩
  have h := Pass159.shifted_count_at_2201_div_512 hlog hz e hq hup A
    (by rwa [he]) (by rwa [he]) L hL
  rwa [he] at h

theorem count_pos_of_equal_card {z : ℝ} (hlog : 9600016 ≤ Real.log z) (hz : 1 < z)
    (Q : Finset ℕ) (hprime : ∀ p ∈ Q, p.Prime ∧ 5 ≤ p)
    (hcard : Q.card = (strictSievePrimes z).card) (A : ℕ → Finset ℕ)
    (hres : ∀ p ∈ Q, ∀ a ∈ A p, a < p) (hcap : ∀ p ∈ Q, (A p).card ≤ 2)
    (L : ℕ) (hL : z^(2201/512:ℝ) ≤ L) :
    0 < ((Finset.range L).filter fun t => ∀ p ∈ Q, t%p ∉ A p).card := by
  obtain ⟨e,he,hup⟩ := prime_support_embedding Q hprime hcard
  have hq (p : ℕ) (hp : p ∈ strictSievePrimes z) : (e p).Prime := by
    apply (hprime (e p) _).1
    rw [←he]
    exact Finset.mem_map.mpr ⟨p,hp,rfl⟩
  have h := Pass159.shifted_count_pos_at_2201_div_512 hlog hz e hq hup A
    (by rwa [he]) (by rwa [he]) L hL
  rwa [he] at h

end
end TwinJacobsthal.Pass161
