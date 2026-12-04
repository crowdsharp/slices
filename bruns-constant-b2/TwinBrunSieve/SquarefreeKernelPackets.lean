import TwinBrunSieve.TorusKernelPackets
import TwinBrunSieve.TorusKernelSamples
import TwinBrunSieve.FareyKernelGeometry

/-! Actual primitive-frequency packets. Their analytic requirements are now
support, a scalar kernel energy bound, and integer-sample majorization. -/
namespace TwinBrunSieve
open MeasureTheory
open scoped BigOperators
local instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩

noncomputable def residueTorusPacket {q : ℕ} [NeZero q] (K : Finset (ZMod q))
    (f : C(AddCircle (1 : ℝ), ℂ)) : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)) :=
  torusKernelPacket (Finset.univ.filter fun a : ZMod q => IsUnit a)
    (localCoeff K) ZMod.toAddCircle f

/-- Cross-modulus orthogonality is discharged by the actual primitive Farey geometry. -/
theorem residueTorusPacket_cross_orthogonal {Q : ℝ} {q r : ℕ} [NeZero q] [NeZero r]
    (K : Finset (ZMod q)) (J : Finset (ZMod r))
    (f g : C(AddCircle (1 : ℝ), ℂ))
    (hqQ : (q : ℝ) ≤ Q) (hrQ : (r : ℝ) ≤ Q) (hqr : q ≠ r)
    (hf : ∀ x, x ∉ Metric.ball 0 (fareyRadiusStar Q q) → f x = 0)
    (hg : ∀ x, x ∉ Metric.ball 0 (fareyRadiusStar Q r) → g x = 0) :
    inner (𝕜 := ℂ) (residueTorusPacket K f) (residueTorusPacket J g) = 0 := by
  apply torusKernelPacket_cross_orthogonal _ _ _ _ _ _ _ _ hf hg
  intro a ha b hb
  exact cross_modulus_primitive_farey_disjoint hqQ hrQ hqr a b
    (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2

/-- Exact squarefree packet energy, with no symmetry hypothesis on local sets. -/
theorem crtTorusPacket_energy {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q : ℝ} {q : ℕ} [NeZero q] {p : ι → ℕ} [∀ i, Fact (p i).Prime]
    (e : ZMod q ≃+* ∀ i, ZMod (p i))
    (K : ∀ i, Finset (ZMod (p i))) (hK : ∀ i, (K i).Nonempty)
    (f : C(AddCircle (1 : ℝ), ℂ)) (hqQ : (q : ℝ) ≤ Q)
    (hf : ∀ x, x ∉ Metric.ball 0 (fareyRadiusStar Q q) → f x = 0) :
    ‖residueTorusPacket (crtFourierSet e K) f‖^2 =
      (∏ i, ((p i : ℝ)/((K i).card : ℝ)-1))*‖torusKernelLp f‖^2 := by
  rw [residueTorusPacket,torusKernelPacket_energy _ _ _ _ hf
    (by intro a _ b _ hab; exact same_modulus_farey_disjoint hqQ a b hab)]
  have hc := crt_primitive_normSq_sum e K hK
  simp only [Complex.normSq_eq_norm_sq] at hc
  rw [hc]

theorem crtTorusPacket_energy_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q cost : ℝ} {q : ℕ} [NeZero q] {p : ι → ℕ} [∀ i, Fact (p i).Prime]
    (e : ZMod q ≃+* ∀ i, ZMod (p i))
    (K : ∀ i, Finset (ZMod (p i))) (hK : ∀ i, (K i).Nonempty)
    (f : C(AddCircle (1 : ℝ), ℂ)) (hqQ : (q : ℝ) ≤ Q)
    (hf : ∀ x, x ∉ Metric.ball 0 (fareyRadiusStar Q q) → f x = 0)
    (henergy : ‖torusKernelLp f‖^2 ≤ cost) :
    ‖residueTorusPacket (crtFourierSet e K) f‖^2 ≤
      (∏ i, ((p i : ℝ)/((K i).card : ℝ)-1))*cost := by
  rw [crtTorusPacket_energy e K hK f hqQ hf]
  exact mul_le_mul_of_nonneg_left henergy (squarefree_density_nonneg K hK)

/-- The pairing premise is obtained from the proved local identity and the
real parts of integer samples of the concrete kernel. -/
theorem crtTorusPacket_pairing_lower {ι : Type*} [Fintype ι] [DecidableEq ι]
    {q : ℕ} [NeZero q] {p : ι → ℕ} [∀ i, Fact (p i).Prime]
    (e : ZMod q ≃+* ∀ i, ZMod (p i))
    (K : ∀ i, Finset (ZMod (p i))) (hK : ∀ i, (K i).Nonempty)
    (f : C(AddCircle (1 : ℝ), ℂ)) (s : Finset ℤ) (u : ℤ → ℝ)
    (hu : ∀ n ∈ s, 0 ≤ u n)
    (hsupp : ∀ n ∈ s, u n ≠ 0 → (n : ZMod q) ∈ crtFourierSet e K)
    (hmajor : ∀ n ∈ s, u n ≠ 0 → 1 ≤ (torusKernelSample f n).re) :
    (∏ i, ((p i : ℝ)/((K i).card : ℝ)-1))*(∑ n ∈ s, u n) ≤
      (inner (𝕜 := ℂ) (residueTorusPacket (crtFourierSet e K) f)
        (sieveFourierVector s (fun n => (u n : ℂ)))).re := by
  apply torusKernelPacket_pairing_lower _ _ _ _ _ (squarefree_density_nonneg K hK)
  · intro x
    have h := crt_translated_torus_identity e K hK s (fun n => (u n : ℂ))
      (by intro n hn hv; exact hsupp n hn (fun hz => hv (by simp [hz]))) x
    convert h using 1
    push_cast
    rfl
  · exact torusKernelSample_majorizes f s u hu hmajor

/-- Indicator specialization with actual packet construction. -/
theorem crtTorusPacket_indicator_pairing {ι : Type*} [Fintype ι] [DecidableEq ι]
    {q : ℕ} [NeZero q] {p : ι → ℕ} [∀ i, Fact (p i).Prime]
    (e : ZMod q ≃+* ∀ i, ZMod (p i))
    (K : ∀ i, Finset (ZMod (p i))) (hK : ∀ i, (K i).Nonempty)
    (f : C(AddCircle (1 : ℝ), ℂ)) (s : Finset ℤ)
    (hsupp : ∀ n ∈ s, (n : ZMod q) ∈ crtFourierSet e K)
    (hmajor : ∀ n ∈ s, 1 ≤ (torusKernelSample f n).re) :
    (∏ i, ((p i : ℝ)/((K i).card : ℝ)-1))*(s.card : ℝ) ≤
      (inner (𝕜 := ℂ) (residueTorusPacket (crtFourierSet e K) f)
        (sieveFourierVector s (fun _ => 1))).re := by
  simpa using crtTorusPacket_pairing_lower e K hK f s (fun _ => 1)
    (by intros; norm_num) (by intro n hn _; exact hsupp n hn)
    (by intro n hn _; exact hmajor n hn)

end TwinBrunSieve
