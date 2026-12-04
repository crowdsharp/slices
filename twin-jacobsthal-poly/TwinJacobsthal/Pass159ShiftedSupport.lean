import TwinJacobsthal.ShiftedPrimeSieve

namespace TwinJacobsthal.Pass159
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 3000000

private def pull (e : ℕ ↪ ℕ) (Q U : Finset ℕ) : Finset ℕ :=
  Q.filter (fun p => e p ∈ U)

private theorem pull_map (e : ℕ ↪ ℕ) {Q U : Finset ℕ} (hU : U ⊆ Q) :
    pull e Q (U.map e) = U := by
  ext p
  simp only [pull, Finset.mem_filter, Finset.mem_map]
  constructor
  · rintro ⟨_,q,hq,heq⟩
    exact e.injective heq ▸ hq
  · exact fun hp => ⟨hU hp,p,hp,rfl⟩

private theorem map_pull (e : ℕ ↪ ℕ) {Q U : Finset ℕ} (hU : U ⊆ Q.map e) :
    (pull e Q U).map e = U := by
  ext p
  simp only [pull,Finset.mem_map,Finset.mem_filter]
  constructor
  · rintro ⟨q,⟨_,hq⟩,rfl⟩
    exact hq
  · intro hp
    obtain ⟨q,hq,rfl⟩ := Finset.mem_map.mp (hU hp)
    exact ⟨q,⟨hq,hp⟩,rfl⟩

private theorem powerset_map (e : ℕ ↪ ℕ) (Q : Finset ℕ) :
    (Q.map e).powerset = Q.powerset.map (Finset.mapEmbedding e).toEmbedding := by
  ext U
  simp only [Finset.mem_powerset,Finset.mem_map,RelEmbedding.coe_toEmbedding,Finset.mapEmbedding_apply]
  constructor
  · intro h
    exact ⟨pull e Q U,Finset.filter_subset _ _,map_pull e h⟩
  · rintro ⟨T,hT,rfl⟩
    exact Finset.map_subset_map.mpr hT

private def relabel (e : ℕ ↪ ℕ) (Q : Finset ℕ) (w : Finset ℕ → ℚ) :
    Finset ℕ → ℚ := fun U => w (pull e Q U)

private theorem relabel_apply (e : ℕ ↪ ℕ) {Q U : Finset ℕ} (hU : U ⊆ Q)
    (w : Finset ℕ → ℚ) : relabel e Q w (U.map e) = w U := by
  rw [relabel,pull_map e hU]

private theorem relabel_lower (e : ℕ ↪ ℕ) {Q : Finset ℕ} {w : Finset ℕ → ℚ}
    (hw : SieveLower Q w) : SieveLower (Q.map e) (relabel e Q w) := by
  refine ⟨by simpa [relabel,pull] using hw.1,?_⟩
  intro U hU hne
  let T := pull e Q U
  have hT : T ⊆ Q := Finset.filter_subset _ _
  have hmap : T.map e = U := map_pull e hU
  have htne : T.Nonempty := by
    obtain ⟨p,hp⟩ := hne
    rw [←hmap] at hp
    obtain ⟨q,hq,_⟩ := Finset.mem_map.mp hp
    exact ⟨q,hq⟩
  have he : sieveTheta (relabel e Q w) U = sieveTheta w T := by
    rw [←hmap,sieveTheta,powerset_map,Finset.sum_map,sieveTheta]
    apply Finset.sum_congr rfl
    intro V hV
    exact relabel_apply e ((Finset.mem_powerset.mp hV).trans hT) w
  exact he.trans_le (hw.2 T hT htne)

private theorem relabel_main (e : ℕ ↪ ℕ) (Q : Finset ℕ)
    (w : Finset ℕ → ℚ) (base : ℕ → ℕ) (hbase : ∀ p ∈ Q, base (e p) = p) :
    sieveMain (Q.map e) (relabel e Q w) (fun q => 2/(base q:ℚ)) =
      sieveMain Q w (fun p => 2/(p:ℚ)) := by
  simp only [sieveMain,powerset_map,Finset.sum_map,RelEmbedding.coe_toEmbedding,Finset.mapEmbedding_apply]
  apply Finset.sum_congr rfl
  intro U hU
  have hsub := Finset.mem_powerset.mp hU
  rw [relabel_apply e hsub,Finset.prod_map]
  congr 1
  exact Finset.prod_congr rfl (fun p hp => by rw [hbase p (hsub hp)])

private theorem relabel_remainder (e : ℕ ↪ ℕ) (Q : Finset ℕ)
    (w : Finset ℕ → ℚ) :
    sieveRemainder (Q.map e) (relabel e Q w) (fun _ => 2) =
      sieveRemainder Q w (fun _ => 2) := by
  simp only [sieveRemainder,powerset_map,Finset.sum_map,RelEmbedding.coe_toEmbedding,Finset.mapEmbedding_apply]
  apply Finset.sum_congr rfl
  intro U hU
  rw [relabel_apply e (Finset.mem_powerset.mp hU),Finset.prod_map]

/-- An increasing prime replacement preserves the weighted lower bound and
full divisor remainder, with the same subset labels on the replaced support. -/
theorem shifted_interval_count (e : ℕ ↪ ℕ) (Q : Finset ℕ)
    (A : ℕ → Finset ℕ) (w : Finset ℕ → ℚ) (hw : SieveLower Q w)
    (hq : ∀ p ∈ Q, (e p).Prime) (hb : ∀ p ∈ Q, 5 ≤ p)
    (hup : ∀ p ∈ Q, p ≤ e p)
    (hres : ∀ p ∈ Q.map e, ∀ a ∈ A p, a < p)
    (hcard : ∀ p ∈ Q.map e, (A p).card ≤ 2)
    (hm : 0 ≤ sieveMain Q w (fun p => 2/(p:ℚ))) (L : ℕ) :
    (L:ℚ)*sieveMain Q w (fun p => 2/(p:ℚ)) -
        sieveRemainder Q w (fun _ => 2) ≤
      (((Finset.range L).filter fun t => ∀ p ∈ Q.map e, t%p ∉ A p).card:ℚ) := by
  let base : ℕ → ℕ := Function.invFun e
  have hbase (p : ℕ) : base (e p) = p := Function.leftInverse_invFun e.injective p
  have he := relabel_main e Q w base (fun p _ => hbase p)
  have hr := relabel_remainder e Q w
  have ht := interval_shifted_prime_sieve (Q.map e) base A (relabel e Q w)
    (relabel_lower e hw)
    (by intro q hq'; obtain ⟨p,hp,rfl⟩ := Finset.mem_map.mp hq'; exact hq p hp)
    (by intro q hq'; obtain ⟨p,hp,rfl⟩ := Finset.mem_map.mp hq'; rw [hbase]; exact le_trans (by decide) (hb p hp))
    (by intro q hq'; obtain ⟨p,hp,rfl⟩ := Finset.mem_map.mp hq'; rw [hbase]; exact hup p hp)
    hres hcard L _ hr.le (by rwa [he])
  simpa only [he] using ht.2

end
end TwinJacobsthal.Pass159
