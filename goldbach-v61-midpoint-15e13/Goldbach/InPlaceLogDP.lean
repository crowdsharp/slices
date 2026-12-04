import Goldbach.InPlaceSweep

/-! The finite array implementation refines the rounded functional DP.
The input list is processed left to right; rounding order is preserved. -/
set_option Elab.async false
open scoped BigOperators
namespace Goldbach
namespace InPlaceDP
open LogDP

def roundedStep (upper : Bool) (f : Factor) (a : ℕ → ℤ) (b : ℕ) : ℤ :=
  if upper then upperStep f a b else lowerStep f a b

def roundedBins (upper : Bool) (s : ℤ) (fs : List Factor) (b : ℕ) : ℤ :=
  if upper then upperBins s fs b else lowerBins s fs b

def initial (s : ℤ) (n : ℕ) : Buffer := Array.ofFn (fun i : Fin n => if i.val=0 then s else 0)

def sweep (upper : Bool) (f : Factor) (a : Buffer) : Buffer :=
  descend f.shift (roundedStep upper f) a.size a

def build (upper : Bool) (s : ℤ) (n : ℕ) : List Factor → Buffer
  | [] => initial s n
  | f::fs => sweep upper f (build upper s n fs)

def run (upper : Bool) (s : ℤ) (n : ℕ) (fs : List Factor) : Buffer :=
  fs.foldl (fun a f => sweep upper f a) (initial s n)

def prefixSum (a : Buffer) (B : ℕ) : ℤ := ∑ b ∈ Finset.range (B+1), read a b

theorem roundedStep_local (upper : Bool) (f : Factor) : Local (roundedStep upper f) := by
  intro a c b h
  have hb := h b le_rfl
  have hk := h (b-f.shift) (Nat.sub_le _ _)
  cases upper <;> simp [roundedStep,upperStep,lowerStep,hb,hk]

theorem roundedStep_below (upper : Bool) (f : Factor) (a : ℕ → ℤ) {b : ℕ}
    (hb : b < f.shift) : roundedStep upper f a b = a b := by
  cases upper <;> simp [roundedStep,upperStep,lowerStep,show ¬f.shift ≤ b by omega]

theorem roundedBins_cons (upper : Bool) (s : ℤ) (f : Factor) (fs : List Factor) (b : ℕ) :
    roundedBins upper s (f::fs) b = roundedStep upper f (roundedBins upper s fs) b := by
  cases upper <;> rfl

theorem initial_size (s : ℤ) (n : ℕ) : (initial s n).size = n := by simp [initial]

theorem initial_read (s : ℤ) {n b : ℕ} (hb : b < n) :
    read (initial s n) b = if b=0 then s else 0 := by
  simp [read,initial,Array.getElem?_ofFn,hb]

theorem sweep_size (upper : Bool) (f : Factor) (a : Buffer) :
    (sweep upper f a).size = a.size := descend_size _ _ _ _

theorem sweep_read (upper : Bool) (f : Factor) (a : Buffer) {b : ℕ} (hb : b < a.size) :
    read (sweep upper f a) b = roundedStep upper f (read a) b := by
  rw [sweep,descend_spec _ (roundedStep_local upper f) _ _ le_rfl]
  by_cases hk : f.shift ≤ b
  · simp [hk,hb]
  · simp [hk,roundedStep_below upper f (read a) (show b < f.shift by omega)]

theorem build_size (upper : Bool) (s : ℤ) (n : ℕ) (fs : List Factor) :
    (build upper s n fs).size = n := by
  induction fs with
  | nil => exact initial_size _ _
  | cons f fs ih => simpa only [build,sweep_size] using ih

theorem build_read (upper : Bool) (s : ℤ) (n : ℕ) (fs : List Factor) {b : ℕ} (hb : b < n) :
    read (build upper s n fs) b = roundedBins upper s fs b := by
  induction fs generalizing b with
  | nil =>
    rw [build,initial_read s hb]
    cases upper <;> rfl
  | cons f fs ih =>
    rw [build,sweep_read upper f _ (by simpa only [build_size] using hb),roundedBins_cons]
    apply roundedStep_local
    intro j hj
    exact ih (hj.trans_lt hb)

theorem build_eq_foldr (upper : Bool) (s : ℤ) (n : ℕ) (fs : List Factor) :
    build upper s n fs = fs.foldr (sweep upper) (initial s n) := by
  induction fs with
  | nil => rfl
  | cons f fs ih => simp only [build,List.foldr_cons,ih]

theorem run_eq_build_reverse (upper : Bool) (s : ℤ) (n : ℕ) (fs : List Factor) :
    run upper s n fs = build upper s n fs.reverse := by
  rw [build_eq_foldr,List.foldr_reverse]
  rfl

theorem run_size (upper : Bool) (s : ℤ) (n : ℕ) (fs : List Factor) :
    (run upper s n fs).size = n := by
  rw [run_eq_build_reverse,build_size]

theorem run_read (upper : Bool) (s : ℤ) (n : ℕ) (fs : List Factor) {b : ℕ} (hb : b < n) :
    read (run upper s n fs) b = roundedBins upper s fs.reverse b := by
  rw [run_eq_build_reverse,build_read upper s n fs.reverse hb]

theorem run_prefix (upper : Bool) (s : ℤ) (n : ℕ) (fs : List Factor) {B : ℕ} (hB : B < n) :
    prefixSum (run upper s n fs) B = ∑ b ∈ Finset.range (B+1), roundedBins upper s fs.reverse b := by
  unfold prefixSum
  apply Finset.sum_congr rfl
  intro b hb
  apply run_read
  have := Finset.mem_range.mp hb
  omega

end InPlaceDP
end Goldbach
