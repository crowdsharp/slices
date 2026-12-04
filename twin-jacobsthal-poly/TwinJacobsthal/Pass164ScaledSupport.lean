import TwinJacobsthal.Pass163HalfInterval
import TwinJacobsthal.Pass161OrderedSupport
import TwinJacobsthal.Pass159ShiftedSupport

namespace TwinJacobsthal.Pass164
open Pass127 Pass128 Pass139 Pass159 Pass161 Pass163 Pass102.DPMesh
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 15000

/-- Use the full-norm bound on a shorter interval by charging its
length ratio against the available main-term margin. -/
theorem count_of_half_valid_scaled_support {z : ℝ} {t : ℕ} {R : Row} {w : Weight}
    (h : HalfValid true R t z w) (Q : Finset ℕ) (hprime : ∀ p ∈ Q, p.Prime ∧ 5 ≤ p)
    (hcardQ : Q.card = (strictSievePrimes z).card) (B : ℕ → Finset ℕ)
    (hB : ∀ p ∈ Q, ∀ r ∈ B p, r < p) (hcard : ∀ p ∈ Q, (B p).card ≤ 2) (L : ℕ)
    (M : ℕ) (hL : z^((2*t:ℕ)/1024:ℝ) ≤ (M:ℝ)*(L:ℝ)) {c : ℝ} (hc0 : 0 ≤ c)
    (hc : c ≤ ((D:ℝ)-R.cost)/D-(M:ℝ)*(R.cost:ℝ)/10^18) :
      c*(L:ℝ)*sieveV z ≤ (((Finset.range L).filter fun x => ∀ p ∈ Q, x%p ∉ B p).card:ℝ) := by
  let P := strictSievePrimes z
  obtain ⟨e,he,hup⟩ := prime_support_embedding Q hprime hcardQ
  have hq (p : ℕ) (hp : p ∈ P) : (e p).Prime := by
    apply (hprime (e p) _).1
    rw [← he]
    exact Finset.mem_map.mpr ⟨p,hp,rfl⟩
  have hM : (D:ℝ)-R.cost ≤ scaledMain D z w := by
    have hs : (D:ℝ)-scaledMain D z w ≤ R.cost := h.main
    linarith only [hs]
  have hm := scaledMain_lower (by norm_num [D] : 0 < (D:ℝ)) w hM
  have hnon : (0:ℝ) ≤ ((D:ℝ)-R.cost)/D := by
    have hr : 0 ≤ (M:ℝ)*(R.cost:ℝ)/10^18 := by positivity
    linarith only [hc0,hc,hr]
  have hnon' : 0 ≤ sieveMain P w (fun p => 2/(p:ℚ)) := by
    exact_mod_cast (mul_nonneg (sieveV_pos z).le hnon).trans hm
  have hbase (p : ℕ) (hp : p ∈ P) : 5 ≤ p := (mem_strictSievePrimes z p |>.mp hp).2.1
  have hs := shifted_interval_count e P B w h.sign hq hbase hup (by rwa [he]) (by rwa [he]) hnon' L
  have hreal : (L:ℝ)*(sieveMain P w (fun p => 2/(p:ℚ)):ℝ)-fullNorm z w ≤
      (((Finset.range L).filter fun p => ∀ r ∈ P.map e, p%r ∉ B r).card:ℝ) := by
    unfold fullNorm
    exact_mod_cast hs
  rw [he] at hreal
  have hn : fullNorm z w ≤ (L:ℝ)*sieveV z*((M:ℝ)*(R.cost:ℝ)/10^18) := by
    refine h.norm.trans ?_
    calc
      _ = z^((2*t:ℕ)/1024:ℝ)*(sieveV z*((R.cost:ℝ)/10^18)) := by unfold halfScale; ring
      _ ≤ ((M:ℝ)*(L:ℝ))*(sieveV z*((R.cost:ℝ)/10^18)) :=
        mul_le_mul_of_nonneg_right hL (mul_nonneg (sieveV_pos z).le (by positivity))
      _ = _ := by ring
  have hmain := mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg L)
  have hc' := mul_le_mul_of_nonneg_right hc (mul_nonneg (Nat.cast_nonneg L) (sieveV_pos z).le)
  linarith only [hn,hmain,hc',hreal]

end
end TwinJacobsthal.Pass164
