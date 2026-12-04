import TwinJacobsthal.Condensation
import Mathlib.Data.Nat.Find

namespace TwinJacobsthal

/-- Least uniform interval length for an arbitrary predicate on the integers. -/
def IntervalExact (f : ℤ → Prop) (L : ℕ) : Prop :=
  IntervalBound f L ∧ ∀ K, IntervalBound f K → L ≤ K

theorem IntervalBound.positive {f : ℤ → Prop} {L : ℕ} (h : IntervalBound f L) : 0 < L := by
  obtain ⟨q, hq, hqL, _⟩ := h 0
  omega

theorem intervalExact_unique {f : ℤ → Prop} {L K : ℕ}
    (hL : IntervalExact f L) (hK : IntervalExact f K) : L = K :=
  Nat.le_antisymm (hL.2 K hK.1) (hK.2 L hL.1)

/-- Exact stretching needs no separately supplied endpoint-gap certificate. -/
theorem intervalExact_stretch {f : ℤ → Prop} {L d : ℕ} (hd : 0 < d)
    (c : ℤ) (he : IntervalExact f L) : IntervalExact (Stretch d c f) (d * L) := by
  classical
  refine ⟨intervalBound_stretch hd c he.1, ?_⟩
  intro K hK
  by_contra hKL
  have hL := he.1.positive
  have hn : ¬ IntervalBound f (L - 1) := by
    intro hh
    have := he.2 _ hh
    omega
  obtain ⟨a, ha⟩ := not_forall.mp hn
  obtain ⟨q, hq, hqK, k, hk, hf⟩ := hK (c + d * a)
  have hd' : (0 : ℤ) < d := by exact_mod_cast hd
  have hq' : (0 : ℤ) < q := by exact_mod_cast hq
  have hqLt : (q : ℤ) < (d : ℤ) * L := by
    exact_mod_cast (show q < d * L by omega)
  have hka : 0 < k - a := by nlinarith
  have hkaL : k - a < L := by nlinarith
  apply ha
  refine ⟨(k - a).toNat, by omega, by omega, ?_⟩
  convert hf using 1
  omega

/-- A minimum is used only when an existence theorem is supplied. -/
noncomputable def intervalLength (f : ℤ → Prop) : ℕ := by
  classical
  exact if h : ∃ L, IntervalBound f L then Nat.find h else 0

theorem intervalLength_exact {f : ℤ → Prop} (he : ∃ L, IntervalBound f L) :
    IntervalExact f (intervalLength f) := by
  classical
  unfold intervalLength
  rw [dif_pos he]
  exact ⟨Nat.find_spec he, fun _ hh => Nat.find_min' he hh⟩

theorem intervalLength_stretch {f : ℤ → Prop} (he : ∃ L, IntervalBound f L)
    {d : ℕ} (hd : 0 < d) (c : ℤ) :
    intervalLength (Stretch d c f) = d * intervalLength f := by
  have hst := intervalExact_stretch hd c (intervalLength_exact he)
  exact intervalExact_unique (intervalLength_exact ⟨_, hst.1⟩) hst

end TwinJacobsthal
