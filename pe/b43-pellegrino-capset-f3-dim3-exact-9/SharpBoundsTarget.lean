import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

namespace SharpBounds

private abbrev F := ZMod 3
private abbrev Cube (n : ℕ) := Fin n → F
private instance : Fact (Nat.Prime 3) := ⟨by decide⟩

private theorem field_cases (a : F) : a = 0 ∨ a = 1 ∨ a = 2 := by decide +revert

private def Cap {n : ℕ} (A : Finset (Cube n)) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x + y + z = 0 → x = y ∧ y = z

private def dot {n : ℕ} (u : Cube n) : Cube n →ₗ[F] F :=
  ∑ i, u i • LinearMap.proj i

private theorem dot_apply {n : ℕ} (u x : Cube n) :
    dot u x = ∑ i, u i * x i := by simp [dot, smul_eq_mul]

private theorem dot_single {n : ℕ} (u : Cube n) (i : Fin n) (y : F) :
    dot u (Pi.single i y) = u i * y := by
  classical
  rw [dot_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · intro h
    exact (h (Finset.mem_univ i)).elim

private theorem dot_symm {n : ℕ} (u v : Cube n) : dot u v = dot v u := by
  simp only [dot_apply, mul_comm]

private theorem nonzero_coord {n : ℕ} {u : Cube n} (h : u ≠ 0) :
    ∃ i, u i ≠ 0 := by
  by_contra! hh
  exact h (funext hh)

private theorem dot_surjective {n : ℕ} {u : Cube n} (hu : u ≠ 0) :
    Function.Surjective (dot u) := by
  obtain ⟨i, hi⟩ := nonzero_coord hu
  intro x
  exact ⟨Pi.single i (x / u i), by rw [dot_single]; field_simp⟩

private theorem ker_card {n : ℕ} {V : Type} [AddCommGroup V] [Module F V] [DecidableEq V]
    (f : Cube n →ₗ[F] V) (hf : Function.Surjective f) :
    (Finset.univ.filter (fun u => f u = 0)).card = 3 ^ (n - Module.finrank F V) := by
  classical
  have h := f.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hf, finrank_top, Module.finrank_pi, Fintype.card_fin] at h
  letI : Fintype f.ker := Subtype.fintype (fun x => f x = 0)
  have hc := Module.card_eq_pow_finrank (K := F) (V := f.ker)
  rw [ZMod.card, show Module.finrank F f.ker = n - Module.finrank F V by omega] at hc
  exact (Fintype.card_subtype (fun u => f u = 0)).symm.trans hc

private theorem sub_dot {n : ℕ} (w x y : Cube n) :
    dot w (x - y) = dot x w - dot y w := by rw [map_sub, dot_symm w x, dot_symm w y]

private theorem count_pair {n : ℕ} {x y : Cube n} (hxy : x ≠ y) :
    (Finset.univ.filter (fun w => dot w x = dot w y)).card = 3 ^ (n - 1) := by
  have h := ker_card (dot (x - y)) (dot_surjective (sub_ne_zero.mpr hxy))
  simp only [Module.finrank_self] at h
  simpa only [dot_symm (x - y), sub_dot, sub_eq_zero, dot_symm x, dot_symm y] using h

private def sectionSet {n : ℕ} (A : Finset (Cube n)) (w : Cube n) (j : F) :=
  A.filter fun x => dot w x = j

private def cut {n : ℕ} (i : Fin (n+1)) (x : Cube (n+1)) : Cube n :=
  fun j => x (i.succAbove j)

private theorem cut_zero {n : ℕ} {w v : Cube (n+1)} {i : Fin (n+1)}
    (hw : w i ≠ 0) (hd : dot w v = 0) (hc : cut i v = 0) : v = 0 := by
  have hv (j : Fin (n+1)) (hj : j ≠ i) : v j = 0 := by
    obtain ⟨k, rfl⟩ := (Fin.exists_succAbove_eq_iff).2 hj
    exact congrFun hc k
  have hs : dot w v = w i * v i := by
    rw [dot_apply, Finset.sum_eq_single i]
    · intro j _ hj
      rw [hv j hj, mul_zero]
    · simp
  have hi : v i = 0 := by
    rw [hs] at hd
    exact (mul_eq_zero.mp hd).resolve_left hw
  ext j
  by_cases hj : j = i
  · rwa [hj]
  · exact hv j hj

private theorem section_card {n : ℕ} {m : ℕ}
    (lower : ∀ A : Finset (Cube n), Cap A → A.card ≤ m)
    {A : Finset (Cube (n+1))} (hA : Cap A) {w : Cube (n+1)} (hw : w ≠ 0) (j : F) :
    (sectionSet A w j).card ≤ m := by
  obtain ⟨i, hi⟩ := nonzero_coord hw
  let B := sectionSet A w j
  have hmem {x} (hx : x ∈ B) : x ∈ A ∧ dot w x = j := Finset.mem_filter.mp hx
  have hinj : Set.InjOn (cut i) B := by
    intro x hx y hy he
    apply sub_eq_zero.mp
    apply cut_zero hi
    · rw [map_sub, (hmem hx).2, (hmem hy).2, sub_self]
    · ext k
      exact sub_eq_zero.mpr (congrFun he k)
  rw [← Finset.card_image_of_injOn hinj]
  apply lower
  intro x hx y hy z hz he
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hz
  have h3 : j + j + j = 0 := by
    rcases field_cases j with hj | hj | hj <;> rw [hj] <;> decide
  have hz0 : a + b + c = 0 :=
    cut_zero hi (by rw [map_add, map_add, (hmem ha).2, (hmem hb).2, (hmem hc).2, h3])
      (by exact he)
  obtain ⟨rfl, rfl⟩ := hA a (hmem ha).1 b (hmem hb).1 c (hmem hc).1 hz0
  exact ⟨rfl, rfl⟩

private theorem section_total {n : ℕ} (A : Finset (Cube n)) (w : Cube n) :
    ∑ j : F, (sectionSet A w j).card = A.card := by
  exact (Finset.card_eq_sum_card_fiberwise (t := Finset.univ)
    (f := dot w) fun _ _ => Finset.mem_univ _).symm

private def mark (p : Prop) [Decidable p] : ℤ := if p then 1 else 0

private theorem card_mark {T : Type} (S : Finset T) (p : T → Prop) [DecidablePred p] :
    ((S.filter p).card : ℤ) = ∑ x ∈ S, mark (p x) := by
  rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
  simp [mark]

private theorem mark_pair {x y : F} :
    (∑ j : F, mark (x = j ∧ y = j)) = mark (x = y) := by
  by_cases h : x = y
  · subst y
    simp [mark, eq_comm]
  · rw [show mark (x = y) = 0 from if_neg h]
    exact Finset.sum_eq_zero fun j _ => if_neg (fun ⟨hx,hy⟩ => h (hx.trans hy.symm))

private theorem moment_pair_eq {n : ℕ} (A : Finset (Cube n)) (W : Finset (Cube n)) :
    (∑ w ∈ W, ∑ j : F, ((sectionSet A w j).card : ℤ)^2) =
      ∑ x ∈ A, ∑ y ∈ A, ((W.filter (fun w => dot w x = dot w y)).card : ℤ) := by
  have h (w : Cube n) (j : F) : ((sectionSet A w j).card : ℤ)^2 =
      ∑ x ∈ A, ∑ y ∈ A, mark (dot w x = j ∧ dot w y = j) := by
    rw [pow_two, sectionSet, card_mark, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    by_cases hx : dot w x = j <;> by_cases hy : dot w y = j <;> simp [mark,hx,hy]
  simp_rw [h]
  conv_lhs =>
    enter [2, w]
    rw [Finset.sum_comm]
    enter [2, x]
    rw [Finset.sum_comm]
    simp only [mark_pair]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ => (card_mark W _).symm

private theorem cube_card (n : ℕ) : Fintype.card (Cube n) = 3^n := by
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]

private def normals (n : ℕ) : Finset (Cube n) := Finset.univ.erase 0

private theorem normal_card {n : ℕ} (p : Cube n → Prop) [DecidablePred p] (h : p 0) :
    (((normals n).filter p).card : ℤ) = ((Finset.univ.filter p).card : ℤ) - 1 := by
  have he : (normals n).filter p = (Finset.univ.filter p).erase 0 := by
    ext x
    simp [normals, and_comm]
  have hp : (0 : Cube n) ∈ (Finset.univ.filter p) := by simp [h]
  rw [he, Finset.card_erase_of_mem hp, Nat.cast_sub (Finset.card_pos.mpr ⟨0,hp⟩), Nat.cast_one]

private theorem sum_diag {T : Type} [DecidableEq T] {A : Finset T} {x : T} (hx : x ∈ A) :
    ∑ y ∈ A, mark (x = y) = 1 := by simp [mark, hx]

private theorem moment_pair {n : ℕ} (A : Finset (Cube n)) :
    (∑ w ∈ normals n, ∑ j : F, ((sectionSet A w j).card : ℤ)^2) =
      (3^(n-1)-1) * (A.card : ℤ)^2 + (3^n-3^(n-1)) * (A.card : ℤ) := by
  rw [moment_pair_eq]
  have hc (x y : Cube n) :
      (((normals n).filter (fun w => dot w x = dot w y)).card : ℤ) =
        (3^(n-1)-1) + (3^n-3^(n-1)) * mark (x = y) := by
    rw [normal_card _ (by simp [dot])]
    by_cases he : x = y
    · subst y
      simp [cube_card, mark]
    · simp [count_pair he, he, mark]
  simp only [hc, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  have hh (x) (hx : x ∈ A) :
      ∑ y ∈ A, (3^n-3^(n-1)) * mark (x = y) = (3:ℤ)^n-3^(n-1) := by
    rw [← Finset.mul_sum, sum_diag hx, mul_one]
  rw [Finset.sum_congr rfl hh]
  simp only [Finset.sum_const, nsmul_eq_mul]
  ring

private theorem normal_size (n : ℕ) : ((normals n).card : ℤ) = 3^n-1 := by
  rw [normals, Finset.card_erase_of_mem (Finset.mem_univ _), Nat.cast_sub (by
    rw [Finset.card_univ, cube_card]
    exact Nat.one_le_pow n 3 (by decide)), Finset.card_univ, cube_card, Nat.cast_pow]
  rfl

private theorem sum_three (f : F → ℤ) : ∑ j : F, f j = f 0 + f 1 + f 2 := by
  rw [show (Finset.univ : Finset F) = {0,1,2} by decide]
  rw [Finset.sum_insert (by decide : (0 : F) ∉ ({1,2} : Finset F)),
    Finset.sum_insert (by decide : (1 : F) ∉ ({2} : Finset F)), Finset.sum_singleton]
  ring

private theorem cap_one (A : Finset (Cube 1)) (hA : Cap A) : A.card ≤ 2 := by
  by_contra! hh
  have hn : A.card = 3 := by
    have hc := A.card_le_univ
    rw [cube_card] at hc
    norm_num at hc
    omega
  have he : A = Finset.univ := Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by
    rw [Finset.card_univ, cube_card, hn]
    decide)
  subst A
  have h := hA (fun _ => 0) (Finset.mem_univ _) (fun _ => 1) (Finset.mem_univ _)
    (fun _ => 2) (Finset.mem_univ _) (by decide)
  have hn0 : (0:F) = 1 := congrFun h.1 0
  exact (by decide : (0:F) ≠ 1) hn0

private theorem cap_smaller {n m k : ℕ}
    (lower : ∀ A : Finset (Cube n), Cap A → A.card ≤ m)
    (hv : (3^(n+1)-1 : ℤ) * ((k:ℤ)^2-4*m*k+6*(m:ℤ)^2) <
      (3^n-1) * (k:ℤ)^2 + (3^(n+1)-3^n) * k)
    (A : Finset (Cube (n+1))) (hA : Cap A) :
    A.card < k := by
  by_contra! hn
  obtain ⟨B, hBA, hm⟩ := Finset.exists_subset_card_eq hn
  have hB : Cap B := fun x hx y hy z hz h =>
    hA x (hBA hx) y (hBA hy) z (hBA hz) h
  have hlimit (w : Cube (n+1)) (hw : w ∈ normals (n+1)) :
      (∑ j : F, ((sectionSet B w j).card : ℤ)^2) ≤ (k:ℤ)^2-4*m*k+6*(m:ℤ)^2 := by
    let x : F → ℤ := fun j => (sectionSet B w j).card
    have hx (j : F) : x j ≤ m := by
      change ((sectionSet B w j).card : ℤ) ≤ m
      exact_mod_cast section_card lower hB (Finset.mem_erase.mp hw).1 j
    have hsum : x 0 + x 1 + x 2 = k := by
      have hs : ∑ j, x j = (B.card:ℤ) := by
        change (∑ j, ((sectionSet B w j).card : ℤ)) = (B.card:ℤ)
        exact_mod_cast section_total B w
      rwa [sum_three, hm] at hs
    have hlo (a b c : ℤ) (ht : a + b + c = k) (hb : b ≤ m) (hc : c ≤ m) :
        (k:ℤ)-2*m ≤ a := by linarith
    have hsq (a : ℤ) (hlo : (k:ℤ)-2*m ≤ a) (hhi : a ≤ m) :
        a^2 ≤ ((k:ℤ)-m)*a - ((k:ℤ)-2*m)*m := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hlo) (sub_nonneg.mpr hhi)]
    have h0 := hsq (x 0) (hlo _ _ _ hsum (hx 1) (hx 2)) (hx 0)
    have h1 := hsq (x 1) (hlo _ _ _ (by linarith) (hx 0) (hx 2)) (hx 1)
    have h2 := hsq (x 2) (hlo _ _ _ (by linarith) (hx 0) (hx 1)) (hx 2)
    rw [sum_three]
    -- This bound is specialized below at k = 5, m = 2 and k = 10, m = 4.
    nlinarith [congrArg (fun v : ℤ => ((k:ℤ)-m)*v) hsum]
  have h := Finset.sum_le_sum hlimit
  rw [moment_pair, hm, Finset.sum_const, nsmul_eq_mul, normal_size, Nat.add_sub_cancel] at h
  exact (not_lt_of_ge h) hv

private theorem cap_two (A : Finset (Cube 2)) (hA : Cap A) : A.card ≤ 4 :=
  Nat.le_of_lt_succ (cap_smaller (k := 5) cap_one (by norm_num) A hA)

private theorem cap_three (A : Finset (Cube 3)) (hA : Cap A) : A.card ≤ 9 :=
  Nat.le_of_lt_succ (cap_smaller (k := 10) cap_two (by norm_num) A hA)

def target_pred (C : ℝ) : Prop :=
  ∃ A : Finset (ℕ × ℕ × ℕ), A ⊆ Finset.Icc 0 2 ×ˢ (Finset.Icc 0 2 ×ˢ Finset.Icc 0 2) ∧ (∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x ≠ y → y ≠ z → x ≠ z → ¬ ((x.1 + y.1 + z.1) % 3 = 0 ∧ (x.2.1 + y.2.1 + z.2.1) % 3 = 0 ∧ (x.2.2 + y.2.2 + z.2.2) % 3 = 0)) ∧ C ≤ ((A.card : ℕ) : ℝ)

private def paraboloid : Finset (ℕ × ℕ × ℕ) :=
  {(0,0,0), (0,1,1), (0,2,1), (1,0,1), (1,1,2), (1,2,2), (2,0,1), (2,1,2), (2,2,2)}

theorem vector_cap_upper (A : Finset (Fin 3 → ZMod 3))
    (hA : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x + y + z = 0 → x = y ∧ y = z) :
    A.card ≤ 9 := cap_three A hA

theorem target_bound : target_pred 9 := by
  refine ⟨paraboloid, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · have hc : paraboloid.card = 9 := by decide
    norm_num [hc]

end SharpBounds

#print axioms SharpBounds.target_bound
