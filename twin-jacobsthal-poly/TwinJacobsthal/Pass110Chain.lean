import TwinJacobsthal.Pass110ChainCore
set_option maxHeartbeats 1000000
namespace TwinJacobsthal.Pass110
noncomputable section

theorem lower_interval (Q : Finset ℕ) (hprime : ∀ p∈Q,p.Prime) (hQ : ∀ p∈Q,5≤p)
    {x : ℝ} (hx : 1<x) (A : ℕ → Finset ℕ) (hc : ∀ p∈Q,∀ a∈A p,a<p)
    (hcard : ∀ p∈Q,(A p).card=2) (L : ℕ) :
    (L:ℚ)*(1-upperMass Q x)-upperRemainder Q x ≤
      (((Finset.range L).filter fun t => ∀ p∈Q,t%p∉A p).card:ℚ) := by
  obtain ⟨w,hw,hm,hr⟩ := chain_weights Q hQ hx
  have h := sieve_count_lower_nontrivial Q (intervalBadResidues L (fun _ => True) A) w hw
    (fun p => 2/(p:ℚ)) (fun _ => 2) (fun D hd => by
      simpa only [sieveInterval_true_card] using
        selbergPrime_interval_discrepancy hprime A hc hcard L (Finset.mem_of_mem_erase hd))
  rw [interval_survivors_card,hm] at h
  simp only [true_and,sieveInterval_true_card] at h
  linarith only [h,hr]

end
end TwinJacobsthal.Pass110
