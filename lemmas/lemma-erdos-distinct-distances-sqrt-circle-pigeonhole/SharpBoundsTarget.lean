import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring.RingNF

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_erdos_distinct_distances_sqrt_circle_pigeonhole/ -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Erdős's Elementary Concentric-Circle Distinct Distances Bound (|Δ(P)| ≥ √(n − 1) / 2) (`lemma-erdos-distinct-distances-sqrt-circle-pigeonhole`): Fixing p₁ ∈ P, if t = |Δ(P)|, all n − 1 points lie on ≤ t circles centered at p₁, so one circle holds ≥ (n − 1)/t points; fixing p₂ on that circle, each concentric circle around p₂ intersects the first circle in ≤ 2 points, giving (n − 1)/t ≤ 2t + 1. -/
def lemma_erdos_distinct_distances_sqrt_circle_pigeonhole_spec : Prop :=
  ∀ (n : ℕ) (P : Finset (ℝ × ℝ)),
    3 ≤ n → P.card = n →
    Real.sqrt ((n : ℝ) - 1) / 2 ≤
      ((P.offDiag.image (fun pq => (pq.1.1 - pq.2.1) ^ 2 + (pq.1.2 - pq.2.2) ^ 2)).card : ℝ)

private def edDist (p x : ℝ × ℝ) : ℝ := (p.1-x.1)^2 + (p.2-x.2)^2

private theorem edCircleLine (d e c R : ℝ) (hd : d ≠ 0)
    (x y z : ℝ × ℝ)
    (hx : d*x.1+e*x.2=c ∧ x.1^2+x.2^2=R)
    (hy : d*y.1+e*y.2=c ∧ y.1^2+y.2^2=R)
    (hz : d*z.1+e*z.2=c ∧ z.1^2+z.2^2=R) : x=y ∨ x=z ∨ y=z := by
  have hab {u v : ℝ × ℝ} (hu : d*u.1+e*u.2=c) (hv : d*v.1+e*v.2=c)
      (hh : u.2=v.2) : u=v := by
    apply Prod.ext _ hh
    apply mul_left_cancel₀ hd
    rw [hh] at hu
    exact add_right_cancel (hu.trans hv.symm)
  by_cases hxy : x.2 = y.2
  · exact .inl (hab hx.1 hy.1 hxy)
  by_cases hyz : y.2 = z.2
  · exact .inr (.inr (hab hy.1 hz.1 hyz))
  have hpoly (u : ℝ × ℝ) (hu : d*u.1+e*u.2=c ∧ u.1^2+u.2^2=R) :
      (d^2+e^2)*u.2^2-2*c*e*u.2+c^2 = d^2*R := by
    have he : c-e*u.2 = d*u.1 := by linarith only [hu.1]
    calc
      _ = (c-e*u.2)^2 + d^2*u.2^2 := by ring
      _ = d^2*(u.1^2+u.2^2) := by rw [he]; ring
      _ = _ := by rw [hu.2]
  have hdiff (u v : ℝ × ℝ) (hu : (d^2+e^2)*u.2^2-2*c*e*u.2+c^2 = d^2*R)
      (hv : (d^2+e^2)*v.2^2-2*c*e*v.2+c^2 = d^2*R) (huv : u.2 ≠ v.2) :
      (d^2+e^2)*(u.2+v.2)-2*c*e=0 := by
    have hp : (u.2-v.2)*((d^2+e^2)*(u.2+v.2)-2*c*e)=0 := by linear_combination hu-hv
    exact (mul_eq_zero.mp hp).resolve_left (sub_ne_zero.mpr huv)
  have h₁ := hdiff x y (hpoly x hx) (hpoly y hy) hxy
  have h₂ := hdiff y z (hpoly y hy) (hpoly z hz) hyz
  have hn : d^2+e^2 ≠ 0 := ne_of_gt (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hd) (sq_nonneg e))
  have hprod : (d^2+e^2)*(x.2-z.2)=0 := by linear_combination h₁-h₂
  exact .inr (.inl (hab hx.1 hz.1 (sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left hn))))

private theorem edTwoRadii (P : Finset (ℝ × ℝ)) (p q : ℝ × ℝ) (hpq : p ≠ q) (r s : ℝ) :
    (P.filter (fun x => edDist p x = r ∧ edDist q x = s)).card ≤ 2 := by
  by_contra! h
  obtain ⟨x,y,z,hx,hy,hz,hxy,hxz,hyz⟩ := Finset.two_lt_card_iff.mp h
  let d := q.1-p.1
  let e := q.2-p.2
  let c := (r-s+d^2+e^2)/2
  let w (x : ℝ × ℝ) : ℝ × ℝ := (x.1-p.1,x.2-p.2)
  have hw (x : ℝ × ℝ) (hh : edDist p x = r ∧ edDist q x = s) :
      d*(w x).1+e*(w x).2=c ∧ (w x).1^2+(w x).2^2=r := by
    constructor
    · dsimp only [d,e,c,w]
      unfold edDist at hh
      nlinarith only [hh.1,hh.2]
    · dsimp only [w]
      unfold edDist at hh
      nlinarith only [hh.1]
  have hwinj : Function.Injective w := by
    intro u v hh
    exact Prod.ext (sub_left_inj.mp (congrArg Prod.fst hh)) (sub_left_inj.mp (congrArg Prod.snd hh))
  have hx' := hw x (Finset.mem_filter.mp hx).2
  have hy' := hw y (Finset.mem_filter.mp hy).2
  have hz' := hw z (Finset.mem_filter.mp hz).2
  have heq : w x = w y ∨ w x = w z ∨ w y = w z := by
    by_cases hd : d ≠ 0
    · exact edCircleLine d e c r hd _ _ _ hx' hy' hz'
    · have he : e ≠ 0 := by
        intro hzero
        exact hpq (Prod.ext (sub_eq_zero.mp (not_not.mp hd)).symm (sub_eq_zero.mp hzero).symm)
      have hswap (v : ℝ × ℝ) (hv : d*v.1+e*v.2=c ∧ v.1^2+v.2^2=r) :
           e*v.swap.1+d*v.swap.2=c ∧ v.swap.1^2+v.swap.2^2=r := by
        simpa only [Prod.fst_swap, Prod.snd_swap, add_comm] using hv
      rcases edCircleLine e d c r he _ _ _ (hswap _ hx') (hswap _ hy') (hswap _ hz') with h₁ | h₂ | h₃
      · exact .inl (Prod.swap_injective h₁)
      · exact .inr (.inl (Prod.swap_injective h₂))
      · exact .inr (.inr (Prod.swap_injective h₃))
  rcases heq with h₁ | h₂ | h₃
  · exact hxy (hwinj h₁)
  · exact hxz (hwinj h₂)
  · exact hyz (hwinj h₃)

theorem target_lemma : lemma_erdos_distinct_distances_sqrt_circle_pigeonhole_spec := by
  intro n P hn hcard
  obtain ⟨p,q,hp,hq,hpq⟩ := Finset.one_lt_card_iff.mp (show 1 < P.card by omega)
  let D := P.offDiag.image (fun pq => edDist pq.1 pq.2)
  let U := (P.erase p).erase q
  let f (x : ℝ × ℝ) := (edDist p x, edDist q x)
  have hD {x y : ℝ × ℝ} (hx : x ∈ P) (hy : y ∈ P) (hne : x ≠ y) : edDist x y ∈ D :=
    Finset.mem_image.mpr ⟨(x,y), Finset.mem_offDiag.mpr ⟨hx,hy,hne⟩, rfl⟩
  have hm : (↑U : Set (ℝ × ℝ)).MapsTo f ↑(D ×ˢ D) := by
    intro x hx
    have hxq := Finset.mem_erase.mp (show x ∈ U from hx)
    have hxp := Finset.mem_erase.mp hxq.2
    exact Finset.mem_product.mpr ⟨hD hp hxp.2 hxp.1.symm, hD hq hxp.2 hxq.1.symm⟩
  have hU : U.card ≤ D.card*D.card*2 := by
    calc
      _ = ∑ z ∈ D ×ˢ D, (U.filter (fun x => f x = z)).card := Finset.card_eq_sum_card_fiberwise hm
      _ ≤ ∑ _z ∈ D ×ˢ D, (2:ℕ) := by
        apply Finset.sum_le_sum
        intro z _
        apply le_trans (Finset.card_le_card (t := U.filter (fun x => edDist p x = z.1 ∧ edDist q x = z.2)) _)
          (edTwoRadii U p q hpq z.1 z.2)
        intro x hx
        obtain ⟨hxu,he⟩ := Finset.mem_filter.mp hx
        exact Finset.mem_filter.mpr ⟨hxu, congrArg Prod.fst he, congrArg Prod.snd he⟩
      _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul,Finset.card_product]; rfl
  have hUC : U.card = n-1-1 := by
    dsimp only [U]
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hpq.symm,hq⟩), Finset.card_erase_of_mem hp, hcard]
  have hDn : 0 < D.card := Finset.card_pos.mpr ⟨_, hD hp hq hpq⟩
  have hnum : n ≤ D.card*D.card*2+2 := by omega
  have hnum' : (n:ℝ) ≤ (D.card:ℝ)*(D.card:ℝ)*2+2 := by exact_mod_cast hnum
  have hDn' : (1:ℝ) ≤ D.card := by exact_mod_cast hDn
  change Real.sqrt ((n:ℝ)-1)/2 ≤ D.card
  apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).2
  apply (Real.sqrt_le_iff).2
  exact ⟨by positivity, by nlinarith only [hnum',hDn',sq_nonneg ((D.card : ℝ)-1)]⟩

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
