import TwinJacobsthal.SelbergOptimizedBound
import TwinJacobsthal.BuchstabRemainderChain
import TwinJacobsthal.BuchstabCountingError
import Mathlib.Data.Finset.Max
set_option maxHeartbeats 2000000
namespace TwinJacobsthal.Pass110
noncomputable section

def before (Q : Finset ℕ) (p : ℕ) := Q.filter (fun r => r<p)

theorem sum_before_insert {R : Type*} [AddCommMonoid R] (F : Finset ℕ → ℕ → R)
    {Q : Finset ℕ} {p : ℕ} (hmax : ∀ r ∈ Q,r<p) :
    (∑ r ∈ insert p Q,F (before (insert p Q) r) r) =
      F Q p+∑ r ∈ Q,F (before Q r) r := by
  have hp : p∉Q := fun h => (Nat.lt_irrefl _ (hmax p h))
  have he : before (insert p Q) p=Q := by
    ext r; simp only [before,Finset.mem_filter,Finset.mem_insert]
    exact ⟨fun h => h.1.resolve_left (Nat.ne_of_lt h.2),fun hr => ⟨Or.inr hr,hmax r hr⟩⟩
  rw [Finset.sum_insert hp,he]; congr 1
  apply Finset.sum_congr rfl; intro r hr
  have eqn : before (insert p Q) r=before Q r := by
    ext t; simp only [before,Finset.mem_filter,Finset.mem_insert]
    exact ⟨fun h => ⟨h.1.resolve_left (Nat.ne_of_lt (h.2.trans (hmax r hr))),h.2⟩,
      fun h => ⟨Or.inr h.1,h.2⟩⟩
  rw [eqn]

def upperMass (Q : Finset ℕ) (x : ℝ) : ℚ :=
  ∑ p ∈ Q,(2/(p:ℚ))*(1/selbergG2 (before Q p) x)

def upperRemainder (Q : Finset ℕ) (x : ℝ) : ℚ :=
  ∑ p ∈ Q,2*(selbergQ6 (before Q p) x/selbergG2 (before Q p) x)^2

/-- Lower Buchstab weights formed from the Selberg upper sieve at each
first excluded prime. Only nonempty CRT intersections contribute error. -/
theorem chain_weights (Q : Finset ℕ) (hQ : ∀ p ∈ Q,5≤p) {x : ℝ} (hx : 1<x) :
    ∃ w : Finset ℕ → ℚ,SieveLower Q w ∧
      sieveMain Q w (fun p => 2/(p:ℚ))=1-upperMass Q x ∧
      nontrivialSieveRemainder Q w (fun _ => 2)≤upperRemainder Q x := by
  induction Q using Finset.induction_on_max with
  | h0 =>
    refine ⟨fun _ => 1,⟨rfl,?_⟩,?_,?_⟩
    · intro D hD hn; exact False.elim (hn.ne_empty (Finset.subset_empty.mp hD))
    · simp [sieveMain,upperMass]
    · simp [nontrivialSieveRemainder_empty,upperRemainder]
  | step p Q hmax ih =>
    have hp : p∉Q := fun h => Nat.lt_irrefl _ (hmax p h)
    have hq : ∀ r∈Q,5≤r := fun r hr => hQ r (Finset.mem_insert_of_mem hr)
    obtain ⟨a,ha,hm,hr⟩ := ih hq
    let b := selbergSquare Q (selbergPrimeWeight Q x)
    refine ⟨buchstabStep p a b,buchstabStep_lower Q p hp a b ha (selbergPrimeWeight_upper hq hx),?_,?_⟩
    · rw [sieveMain_buchstabStep Q p hp,hm]
      simp only [upperMass]
      rw [sum_before_insert (fun S r => (2/(r:ℚ))*(1/selbergG2 S x)) hmax]
      change _-(2/(p:ℚ))*sieveMain Q (selbergSquare Q (selbergPrimeWeight Q x)) _=_
      rw [selbergPrimeSquare_main hq hx]; ring
    · rw [nontrivialSieveRemainder_buchstabStep Q p hp,upperRemainder,
        sum_before_insert (fun S _ => 2*(selbergQ6 S x/selbergG2 S x)^2) hmax]
      have h := selbergPrimeSquare_remainder hq hx
      change sieveRemainder Q b (fun _ => 2)≤_ at h
      unfold upperRemainder at hr; linarith only [hr,h]


end
end TwinJacobsthal.Pass110
