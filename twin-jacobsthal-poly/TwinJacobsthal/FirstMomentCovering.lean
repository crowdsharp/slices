import TwinJacobsthal.FirstMomentSieve
import TwinJacobsthal.SurvivorCovering
import TwinJacobsthal.TwinMaximum
import Mathlib.Data.Rat.Floor

namespace TwinJacobsthal
open scoped BigOperators

/-- Surviving positions in the interval 1,...,M after translating a two-class sieve. -/
def firstMomentSurvivors (ps : List ℕ) (b : ℕ → ℕ) (a M : ℕ) : Finset ℕ :=
  (Finset.Icc 1 M).filter (fun x => ∀ p ∈ ps, (a+x)%p ≠ 0 ∧ (a+x)%p ≠ b p)

theorem exists_firstMomentSurvivors_le {ps : List ℕ} (hps : PrimeSupport ps)
    (b : ℕ → ℕ) (B M : ℕ) (hb : ∀ p ∈ ps, 0 < b p ∧ b p < p)
    (hbound : (M : ℚ)*twoResidueDensity ps.toFinset < (B : ℚ)+1) :
    ∃ a : ℕ, (firstMomentSurvivors ps b a M).card ≤ B := by
  have hpos : ∀ p ∈ ps.toFinset, 0 < p :=
    fun p hp => (hps.2 p (List.mem_toFinset.mp hp)).pos
  have hcop : Set.Pairwise (ps.toFinset : Set ℕ) Nat.Coprime := by
    intro p hp q hq hne
    exact (Nat.coprime_primes (hps.2 p (List.mem_toFinset.mp hp))
      (hps.2 q (List.mem_toFinset.mp hq))).mpr hne
  obtain ⟨a,_,hc⟩ := exists_sparse_twoResidue_sieve ps.toFinset (Finset.Icc 1 M) b B
    hpos hcop (fun p hp => hb p (List.mem_toFinset.mp hp)) (by simpa using hbound)
  exact ⟨a,by simpa [firstMomentSurvivors] using hc⟩

/-- Convert a translated natural residue hit to the corresponding integer class. -/
theorem firstMoment_translate_hit {a x p b : ℕ} (h : (a+x)%p = b%p) :
    (x : ℤ)%p = ((b : ℤ)-a)%p := by
  have he : Int.ModEq (p : ℤ) ((a : ℤ)+x) b := by
    change ((a : ℤ)+x)%(p : ℤ) = (b : ℤ)%(p : ℤ)
    exact_mod_cast h
  simpa only [add_sub_cancel_left] using he.sub_right (a : ℤ)

theorem PrimeSupport.append_disjoint {ps qs : List ℕ} (hps : PrimeSupport ps)
    (hqs : PrimeSupport qs) (hd : List.Disjoint ps qs) : PrimeSupport (ps++qs) := by
  refine ⟨List.nodup_append.mpr ⟨hps.1,hqs.1,hd⟩,?_⟩
  intro p hp
  exact (List.mem_append.mp hp).elim (hps.2 p) (hqs.2 p)

/-- The paired first-moment construction: each remaining prime covers two survivors. -/
theorem paired_firstMoment_coverable {ps qs : List ℕ} (hps : PrimeSupport ps)
    (hqs : PrimeSupport qs) (hd : List.Disjoint ps qs)
    (h5 : ∀ p ∈ ps++qs, 5 ≤ p) (M : ℕ)
    (hbound : (M : ℚ)*twoResidueDensity ps.toFinset < 2*(qs.length : ℚ)+1) :
    Coverable (ps++qs) M := by
  obtain ⟨a,ha⟩ := exists_firstMomentSurvivors_le hps (fun _ => 1) (2*qs.length) M
    (by intro p hp; dsimp; have := h5 p (List.mem_append_left qs hp); exact ⟨by decide,by omega⟩) (by simpa using hbound)
  let T := firstMomentSurvivors ps (fun _ => 1) a M
  obtain ⟨U,V,_,hc⟩ := natCoversOn_of_card_le hqs.1
    (fun p hp => (hqs.2 p hp).pos)
    (by intro hp; have := h5 2 (List.mem_append_right ps hp); omega) ha
  let u : ℕ → ℤ := fun p => if p ∈ ps then -(a : ℤ) else U p
  let v : ℕ → ℤ := fun p => if p ∈ ps then 1-(a : ℤ) else V p
  refine ⟨u,v,?_,?_⟩
  · intro h2
    have := h5 2 h2
    omega
  · intro x hx hxM
    by_cases ht : x ∈ T
    · obtain ⟨p,hp,hu | hv⟩ := hc x (Finset.mem_toList.mpr ht)
      · have hn : p ∉ ps := fun hh => List.disjoint_left.mp hd hh hp
        refine ⟨p,List.mem_append_right ps hp,Or.inl ?_⟩
        simp only [u,if_neg hn]
        exact_mod_cast hu
      · have hn : p ∉ ps := fun hh => List.disjoint_left.mp hd hh hp
        refine ⟨p,List.mem_append_right ps hp,Or.inr ?_⟩
        simp only [v,if_neg hn]
        exact_mod_cast hv
    · have hh : ¬ ∀ p ∈ ps, (a+x)%p ≠ 0 ∧ (a+x)%p ≠ 1 := by
        intro hn
        exact ht (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hx,hxM⟩,hn⟩)
      push_neg at hh
      obtain ⟨p,hp,himp⟩ := hh
      have he : (a+x)%p = 0 ∨ (a+x)%p = 1 := by
        by_cases hzero : (a+x)%p = 0
        · exact Or.inl hzero
        · exact Or.inr (himp hzero)
      rcases he with hzero | hone
      · refine ⟨p,List.mem_append_left qs hp,Or.inl ?_⟩
        simpa [u,hp] using (firstMoment_translate_hit (b := 0) (by simpa using hzero))
      · have hp1 : 1 < p := by have := h5 p (List.mem_append_left qs hp); omega
        refine ⟨p,List.mem_append_left qs hp,Or.inr ?_⟩
        simpa [v,hp] using (firstMoment_translate_hit (b := 1)
          (by simpa [Nat.mod_eq_of_lt hp1] using hone))

/-- Exact ceiling form of the paired first-moment lower bound, on arbitrary
split prime supports rather than only primorials. -/
theorem paired_firstMoment_lower {ps qs : List ℕ} (hps : PrimeSupport ps)
    (hqs : PrimeSupport qs) (hd : List.Disjoint ps qs)
    (h5 : ∀ p ∈ ps++qs, 5 ≤ p) :
    6*⌈(2*(qs.length : ℚ)+1)/twoResidueDensity ps.toFinset⌉₊ ≤
      pairedJacobsthal (6*(ps++qs).prod) := by
  have hfull := hps.append_disjoint hqs hd
  have h2 : 2 ∉ ps++qs := by intro h; have := h5 2 h; omega
  have h3 : 3 ∉ ps++qs := by intro h; have := h5 3 h; omega
  have hpos : 0 < twoResidueDensity ps.toFinset := twoResidueDensity_pos (by
    intro p hp; have := h5 p (List.mem_append_left qs (List.mem_toFinset.mp hp)); omega)
  have hratio : (2*(qs.length : ℚ)+1)/twoResidueDensity ps.toFinset ≤
      (maxCover (ps++qs)+1 : ℕ) := by
    apply (div_le_iff₀ hpos).mpr
    by_contra hn
    have hc := paired_firstMoment_coverable hps hqs hd h5 (maxCover (ps++qs)+1)
      (by push_cast; push_cast at hn; linarith)
    have := coverable_le_maxCover hfull hc
    omega
  have hceil : ⌈(2*(qs.length : ℚ)+1)/twoResidueDensity ps.toFinset⌉₊ ≤
      maxCover (ps++qs)+1 := Nat.ceil_le.mpr hratio
  rw [pairedJacobsthal_six hfull h2 h3]
  exact Nat.mul_le_mul_left 6 hceil

end TwinJacobsthal
