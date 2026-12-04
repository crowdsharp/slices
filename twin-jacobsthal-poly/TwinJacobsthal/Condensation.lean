import TwinJacobsthal.Basic

/-! The interval-stretching argument used for the factors 2, 3, and 6 in
Proposition 2.1. This is an abstract theorem: identifying a particular residue
sieve with `Stretch` is a separate obligation. -/
namespace TwinJacobsthal

/-- Every interval of L consecutive integer positions meets f. -/
def IntervalBound (f : ℤ → Prop) (L : ℕ) : Prop :=
  ∀ a : ℤ, ∃ q : ℕ, 1 ≤ q ∧ q ≤ L ∧ f (a + q)

/-- Put the surviving indices on one arithmetic progression. -/
def Stretch (d : ℕ) (c : ℤ) (f : ℤ → Prop) (x : ℤ) : Prop :=
  ∃ k : ℤ, x = c + d * k ∧ f k

/-- A gap is good at each endpoint and has no interior good position. -/
def IntervalGap (f : ℤ → Prop) (a : ℤ) (g : ℕ) : Prop :=
  0 < g ∧ f a ∧ f (a + g) ∧
  ∀ t : ℤ, 0 < t → t < g → ¬ f (a + t)

theorem intervalBound_stretch {f : ℤ → Prop} {L d : ℕ}
    (hd : 0 < d) (c : ℤ) (hb : IntervalBound f L) :
    IntervalBound (Stretch d c f) (d * L) := by
  intro a
  let r : ℤ := (a - c) % d
  let k : ℤ := (a - c) / d
  have hd' : (0 : ℤ) < d := by exact_mod_cast hd
  have hr0 : 0 ≤ r := Int.emod_nonneg _ (by omega)
  have hrd : r < d := Int.emod_lt_of_pos _ hd'
  have ha : a - c = (d : ℤ) * k + r := by
    dsimp [k, r]
    have he := Int.ediv_add_emod (a - c) (d : ℤ)
    nlinarith
  obtain ⟨u, hu, huL, hf⟩ := hb k
  have hu' : (1 : ℤ) ≤ u := by exact_mod_cast hu
  have huL' : (u : ℤ) ≤ L := by exact_mod_cast huL
  have hdu := mul_le_mul_of_nonneg_left hu' (le_of_lt hd')
  have hduL := mul_le_mul_of_nonneg_left huL' (le_of_lt hd')
  let q : ℤ := d * (u : ℤ) - r
  have hq : 0 < q := by dsimp [q]; nlinarith
  have hqL : q ≤ (d * L : ℕ) := by dsimp [q]; push_cast; nlinarith
  refine ⟨q.toNat, ?_, ?_, k + u, ?_, hf⟩
  · omega
  · exact_mod_cast (show (q.toNat : ℤ) ≤ (d * L : ℕ) by omega)
  · have hqcast : (q.toNat : ℤ) = q := Int.toNat_of_nonneg (le_of_lt hq)
    rw [hqcast]
    dsimp [q]
    nlinarith

theorem intervalBound_of_stretch {f : ℤ → Prop} {L d : ℕ}
    (hd : 0 < d) (c : ℤ)
    (hb : IntervalBound (Stretch d c f) (d * L)) : IntervalBound f L := by
  intro a
  have hd' : (0 : ℤ) < d := by exact_mod_cast hd
  obtain ⟨q, hq, hqL, k, hk, hf⟩ := hb (c + d * a)
  have hq' : (1 : ℤ) ≤ q := by exact_mod_cast hq
  have hqL' : (q : ℤ) ≤ (d : ℤ) * L := by exact_mod_cast hqL
  have hkpos : 0 < k - a := by nlinarith
  have hkL : k - a ≤ L := by nlinarith
  refine ⟨(k - a).toNat, ?_, ?_, ?_⟩
  · omega
  · omega
  · convert hf using 1
    omega

theorem intervalBound_stretch_iff {f : ℤ → Prop} {L d : ℕ}
    (hd : 0 < d) (c : ℤ) :
    IntervalBound (Stretch d c f) (d * L) ↔ IntervalBound f L :=
  ⟨intervalBound_of_stretch hd c, intervalBound_stretch hd c⟩

theorem intervalGap_stretch {f : ℤ → Prop} {a : ℤ} {g d : ℕ}
    (hd : 0 < d) (c : ℤ) (hg : IntervalGap f a g) :
    IntervalGap (Stretch d c f) (c + d * a) (d * g) := by
  rcases hg with ⟨hg0, hfa, hfb, hgap⟩
  have hd' : (0 : ℤ) < d := by exact_mod_cast hd
  refine ⟨Nat.mul_pos hd hg0, ⟨a, rfl, hfa⟩, ?_, ?_⟩
  · refine ⟨a + g, ?_, hfb⟩
    push_cast
    ring
  · intro t ht0 htg hbad
    obtain ⟨k, hk, hf⟩ := hbad
    have htg' : t < (d : ℤ) * g := by exact_mod_cast htg
    have hka0 : 0 < k - a := by nlinarith
    have hkag : k - a < g := by nlinarith
    apply hgap (k - a) hka0 hkag
    convert hf using 1
    omega

theorem IntervalGap.lower_bound {f : ℤ → Prop} {a : ℤ} {g L : ℕ}
    (hg : IntervalGap f a g) (hb : IntervalBound f L) : g ≤ L := by
  obtain ⟨q, hq, hqL, hf⟩ := hb a
  by_contra h
  apply hg.2.2.2 q (by exact_mod_cast hq) (by exact_mod_cast (show q < g by omega)) hf

/-- With a matching gap, the stretched bound is exactly optimal. -/
theorem exact_stretch_of_bound_and_gap {f : ℤ → Prop} {a : ℤ} {L d : ℕ}
    (hd : 0 < d) (c : ℤ) (hb : IntervalBound f L) (hg : IntervalGap f a L) :
    IntervalBound (Stretch d c f) (d * L) ∧
    ∀ K, IntervalBound (Stretch d c f) K → d * L ≤ K :=
  ⟨intervalBound_stretch hd c hb,
   fun _ hK => (intervalGap_stretch hd c hg).lower_bound hK⟩

end TwinJacobsthal
