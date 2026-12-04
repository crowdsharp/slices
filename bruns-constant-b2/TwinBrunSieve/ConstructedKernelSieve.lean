import TwinBrunSieve.SquarefreeKernelPackets
import TwinBrunSieve.TorusSieveDuality

/-! Counting with explicitly constructed primitive-frequency packets.
No unspecified L2 packet family occurs among the hypotheses. -/
namespace TwinBrunSieve
open MeasureTheory
open scoped BigOperators
local instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩

/-- A finite squarefree-modulus large sieve from continuous torus kernels.
The remaining analytic inputs are their support, energy, and integer samples. -/
theorem squarefree_sifted_card_from_kernels {κ : Type*} (t : Finset κ) (s : Finset ℤ)
    (Q : ℝ) (q : κ → ℕ) [∀ j, NeZero (q j)]
    {ι : κ → Type*} [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)]
    {p : ∀ j, ι j → ℕ} [∀ j i, Fact (p j i).Prime]
    (e : ∀ j, ZMod (q j) ≃+* ∀ i, ZMod (p j i))
    (K : ∀ j i, Finset (ZMod (p j i))) (hK : ∀ j i, (K j i).Nonempty)
    (f : κ → C(AddCircle (1 : ℝ), ℂ)) (cost : κ → ℝ)
    (hq : ∀ j ∈ t, (q j : ℝ) ≤ Q)
    (hdistinct : ∀ j ∈ t, ∀ k ∈ t, j ≠ k → q j ≠ q k)
    (hc : ∀ j ∈ t, 0 < cost j)
    (hD : 0 < ∑ j ∈ t, (∏ i, ((p j i : ℝ)/((K j i).card : ℝ)-1))/cost j)
    (hsupp : ∀ j ∈ t, ∀ x, x ∉ Metric.ball 0 (fareyRadiusStar Q (q j)) → f j x = 0)
    (henergy : ∀ j ∈ t, (∫ x, ‖f j x‖^2 ∂AddCircle.haarAddCircle) ≤ cost j)
    (hmajor : ∀ j ∈ t, ∀ n ∈ s, 1 ≤ (torusKernelSample (f j) n).re)
    (hsieve : ∀ j ∈ t, ∀ n ∈ s, (n : ZMod (q j)) ∈ crtFourierSet (e j) (K j)) :
    (s.card : ℝ) ≤
      1/(∑ j ∈ t, (∏ i, ((p j i : ℝ)/((K j i).card : ℝ)-1))/cost j) := by
  apply torus_sifted_card_of_packets t s
    (fun j => residueTorusPacket (crtFourierSet (e j) (K j)) (f j))
    (fun j => ∏ i, ((p j i : ℝ)/((K j i).card : ℝ)-1)) cost hc hD
  · intro j hj k hk hjk
    exact residueTorusPacket_cross_orthogonal _ _ _ _ (hq j hj) (hq k hk)
      (hdistinct j hj k hk hjk) (hsupp j hj) (hsupp k hk)
  · intro j hj
    apply crtTorusPacket_energy_bound (e j) (K j) (hK j) (f j) (hq j hj) (hsupp j hj)
    rw [torusKernelLp_norm_sq]
    exact henergy j hj
  · intro j hj
    exact crtTorusPacket_indicator_pairing (e j) (K j) (hK j) (f j) s
      (hsieve j hj) (hmajor j hj)

end TwinBrunSieve
