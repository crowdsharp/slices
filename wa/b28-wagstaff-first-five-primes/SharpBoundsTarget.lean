import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Primality.Lucas

set_option maxRecDepth 16384

/-- The Wagstaff number at exponent 1709. Each Lucas certificate below is checked in Lean. -/
private def wagstaff1709 : ℕ := 9619252724870106900591857521914969755994617926162485749828680263442652106934332647419115450350548509594113720023679578428867652599441500099408187466188831829627322561298620142064115434370067980896141705699219480691615366345077753886654052361984948213632109502554264973588138936426510951217614006613784979416372970841528398839021290713797778493018446941241754769857894878843499740605322478881600054025752566680081461168156277505142145985544055010083285836939763680507287209419644373726922686975212036857299070528171

private theorem prime38767 : Nat.Prime 38767 := by
  refine Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 5)
    (factorization := [(2, 1), (3, 1), (7, 1), (13, 1), (71, 1)]) ?_ (by decide +kernel)
  intro f h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime40583 : Nat.Prime 40583 := by
  refine Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 5)
    (factorization := [(2, 1), (103, 1), (197, 1)]) ?_ (by decide +kernel)
  intro f h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

private theorem prime41737 : Nat.Prime 41737 := by
  refine Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 5)
    (factorization := [(2, 3), (3, 1), (37, 1), (47, 1)]) ?_ (by decide +kernel)
  intro f h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime46261 : Nat.Prime 46261 := by
  refine Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 2)
    (factorization := [(2, 2), (3, 2), (5, 1), (257, 1)]) ?_ (by decide +kernel)
  intro f h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime49429 : Nat.Prime 49429 := by
  refine Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 2)
    (factorization := [(2, 2), (3, 2), (1373, 1)]) ?_ (by decide +kernel)
  intro f h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

private theorem prime59407 : Nat.Prime 59407 := by
  refine Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 3)
    (factorization := [(2, 1), (3, 1), (9901, 1)]) ?_ (by decide +kernel)
  intro f h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

private theorem prime63337 : Nat.Prime 63337 := by
  refine Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 5)
    (factorization := [(2, 3), (3, 1), (7, 1), (13, 1), (29, 1)]) ?_ (by decide +kernel)
  intro f h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime67433 : Nat.Prime 67433 := by
  refine Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 3)
    (factorization := [(2, 3), (8429, 1)]) ?_ (by decide +kernel)
  intro f h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · norm_num
  · norm_num

private theorem prime68881 : Nat.Prime 68881 := by
  refine Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 22)
    (factorization := [(2, 4), (3, 1), (5, 1), (7, 1), (41, 1)]) ?_ (by decide +kernel)
  intro f h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime81409 : Nat.Prime 81409 := by
  refine Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 7)
    (factorization := [(2, 9), (3, 1), (53, 1)]) ?_ (by decide +kernel)
  intro f h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

private theorem prime97379 : Nat.Prime 97379 := by
  refine Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 2)
    (factorization := [(2, 1), (181, 1), (269, 1)]) ?_ (by decide +kernel)
  intro f h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

private theorem prime209971 : Nat.Prime 209971 := by
  refine Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 2)
    (factorization := [(2, 1), (3, 2), (5, 1), (2333, 1)]) ?_ (by decide +kernel)
  intro f h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime213881 : Nat.Prime 213881 := by
  refine Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 3)
    (factorization := [(2, 3), (5, 1), (5347, 1)]) ?_ (by decide +kernel)
  intro f h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

private theorem prime253349 : Nat.Prime 253349 := by
  refine Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 2)
    (factorization := [(2, 2), (63337, 1)]) ?_ (by decide +kernel)
  intro f h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · norm_num
  · exact prime63337

private theorem prime319919 : Nat.Prime 319919 := by
  refine Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 13)
    (factorization := [(2, 1), (103, 1), (1553, 1)]) ?_ (by decide +kernel)
  intro f h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

private theorem prime413869 : Nat.Prime 413869 := by
  refine Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 2)
    (factorization := [(2, 2), (3, 1), (7, 1), (13, 1), (379, 1)]) ?_ (by decide +kernel)
  intro f h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime473191 : Nat.Prime 473191 := by
  refine Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 3)
    (factorization := [(2, 1), (3, 1), (5, 1), (15773, 1)]) ?_ (by decide +kernel)
  intro f h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime506699 : Nat.Prime 506699 := by
  refine Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 2)
    (factorization := [(2, 1), (253349, 1)]) ?_ (by decide +kernel)
  intro f h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · norm_num
  · exact prime253349

private theorem prime511087 : Nat.Prime 511087 := by
  refine Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 3)
    (factorization := [(2, 1), (3, 1), (103, 1), (827, 1)]) ?_ (by decide +kernel)
  intro f h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime520363 : Nat.Prime 520363 := by
  refine Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 2)
    (factorization := [(2, 1), (3, 2), (28909, 1)]) ?_ (by decide +kernel)
  intro f h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

private theorem prime629977 : Nat.Prime 629977 := by
  refine Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 10)
    (factorization := [(2, 3), (3, 1), (26249, 1)]) ?_ (by decide +kernel)
  intro f h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

private theorem prime793187 : Nat.Prime 793187 := by
  refine Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 2)
    (factorization := [(2, 1), (17, 1), (41, 1), (569, 1)]) ?_ (by decide +kernel)
  intro f h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime1013399 : Nat.Prime 1013399 := by
  refine Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 7)
    (factorization := [(2, 1), (506699, 1)]) ?_ (by decide +kernel)
  intro f h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · norm_num
  · exact prime506699

private theorem prime1190417 : Nat.Prime 1190417 := by
  refine Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 3)
    (factorization := [(2, 4), (47, 1), (1583, 1)]) ?_ (by decide +kernel)
  intro f h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

private theorem prime1506511 : Nat.Prime 1506511 := by
  refine Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 3)
    (factorization := [(2, 1), (3, 2), (5, 1), (19, 1), (881, 1)]) ?_ (by decide +kernel)
  intro f h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime1684409 : Nat.Prime 1684409 := by
  refine Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 3)
    (factorization := [(2, 3), (11, 1), (19141, 1)]) ?_ (by decide +kernel)
  intro f h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num

private theorem prime2353177 : Nat.Prime 2353177 := by
  refine Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 10)
    (factorization := [(2, 3), (3, 2), (7, 2), (23, 1), (29, 1)]) ?_ (by decide +kernel)
  intro f h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime3256361 : Nat.Prime 3256361 := by
  refine Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 3)
    (factorization := [(2, 3), (5, 1), (81409, 1)]) ?_ (by decide +kernel)
  intro f h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime81409

private theorem prime3456749 : Nat.Prime 3456749 := by
  refine Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 3)
    (factorization := [(2, 2), (31, 1), (61, 1), (457, 1)]) ?_ (by decide +kernel)
  intro f h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime4080931 : Nat.Prime 4080931 := by
  refine Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 22)
    (factorization := [(2, 1), (3, 1), (5, 1), (7, 1), (19433, 1)]) ?_ (by decide +kernel)
  intro f h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime4724339 : Nat.Prime 4724339 := by
  refine Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 2)
    (factorization := [(2, 1), (23, 1), (31, 1), (3313, 1)]) ?_ (by decide +kernel)
  intro f h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime5124001 : Nat.Prime 5124001 := by
  refine Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 31)
    (factorization := [(2, 5), (3, 1), (5, 3), (7, 1), (61, 1)]) ?_ (by decide +kernel)
  intro f h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime5327701 : Nat.Prime 5327701 := by
  refine Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 2)
    (factorization := [(2, 2), (3, 1), (5, 2), (7, 1), (43, 1), (59, 1)]) ?_ (by decide +kernel)
  intro f h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime5678293 : Nat.Prime 5678293 := by
  refine Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 5)
    (factorization := [(2, 2), (3, 1), (473191, 1)]) ?_ (by decide +kernel)
  intro f h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime473191

private theorem prime8138743 : Nat.Prime 8138743 := by
  refine Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 5)
    (factorization := [(2, 1), (3, 1), (37, 1), (61, 1), (601, 1)]) ?_ (by decide +kernel)
  intro f h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime8389489 : Nat.Prime 8389489 := by
  refine Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 7)
    (factorization := [(2, 4), (3, 1), (19, 1), (9199, 1)]) ?_ (by decide +kernel)
  intro f h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime10169069 : Nat.Prime 10169069 := by
  refine Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 2)
    (factorization := [(2, 2), (7, 2), (13, 2), (307, 1)]) ?_ (by decide +kernel)
  intro f h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime26050889 : Nat.Prime 26050889 := by
  refine Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 3)
    (factorization := [(2, 3), (3256361, 1)]) ?_ (by decide +kernel)
  intro f h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · norm_num
  · exact prime3256361

private theorem prime33282089 : Nat.Prime 33282089 := by
  refine Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 3)
    (factorization := [(2, 3), (7, 1), (61, 1), (9743, 1)]) ?_ (by decide +kernel)
  intro f h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime35982197 : Nat.Prime 35982197 := by
  refine Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 2)
    (factorization := [(2, 2), (31, 1), (439, 1), (661, 1)]) ?_ (by decide +kernel)
  intro f h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime47373853 : Nat.Prime 47373853 := by
  refine Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 2)
    (factorization := [(2, 2), (3, 1), (241, 1), (16381, 1)]) ?_ (by decide +kernel)
  intro f h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime53557417 : Nat.Prime 53557417 := by
  refine Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 10)
    (factorization := [(2, 3), (3, 3), (11, 1), (22541, 1)]) ?_ (by decide +kernel)
  intro f h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime192725399 : Nat.Prime 192725399 := by
  refine Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 11)
    (factorization := [(2, 1), (19, 1), (43, 1), (79, 1), (1493, 1)]) ?_ (by decide +kernel)
  intro f h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime254977871 : Nat.Prime 254977871 := by
  refine Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 7)
    (factorization := [(2, 1), (5, 1), (7, 2), (520363, 1)]) ?_ (by decide +kernel)
  intro f h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime520363

private theorem prime400699669 : Nat.Prime 400699669 := by
  refine Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 6)
    (factorization := [(2, 2), (3, 1), (2311, 1), (14449, 1)]) ?_ (by decide +kernel)
  intro f h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime462985223 : Nat.Prime 462985223 := by
  refine Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 5)
    (factorization := [(2, 1), (7, 2), (4724339, 1)]) ?_ (by decide +kernel)
  intro f h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime4724339

private theorem prime536266273 : Nat.Prime 536266273 := by
  refine Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 15)
    (factorization := [(2, 5), (3, 1), (31, 1), (367, 1), (491, 1)]) ?_ (by decide +kernel)
  intro f h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime537945703 : Nat.Prime 537945703 := by
  refine Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 5)
    (factorization := [(2, 1), (3, 1), (7, 1), (61, 1), (209971, 1)]) ?_ (by decide +kernel)
  intro f h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime209971

private theorem prime682895069 : Nat.Prime 682895069 := by
  refine Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 2)
    (factorization := [(2, 2), (271, 1), (629977, 1)]) ?_ (by decide +kernel)
  intro f h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime629977

private theorem prime726783791 : Nat.Prime 726783791 := by
  refine Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 13)
    (factorization := [(2, 1), (5, 1), (29, 2), (89, 1), (971, 1)]) ?_ (by decide +kernel)
  intro f h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime925970447 : Nat.Prime 925970447 := by
  refine Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 5)
    (factorization := [(2, 1), (462985223, 1)]) ?_ (by decide +kernel)
  intro f h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · norm_num
  · exact prime462985223

private theorem prime3491133103 : Nat.Prime 3491133103 := by
  refine Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 3)
    (factorization := [(2, 1), (3, 3), (1549, 1), (41737, 1)]) ?_ (by decide +kernel)
  intro f h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime41737

private theorem prime6303162421 : Nat.Prime 6303162421 := by
  refine Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 2)
    (factorization := [(2, 2), (3, 5), (5, 1), (17, 1), (23, 1), (31, 1), (107, 1)]) ?_ (by decide +kernel)
  intro f h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime15081155197 : Nat.Prime 15081155197 := by
  refine Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 5)
    (factorization := [(2, 2), (3, 1), (2459, 1), (511087, 1)]) ?_ (by decide +kernel)
  intro f h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime511087

private theorem prime57461778571 : Nat.Prime 57461778571 := by
  refine Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 3)
    (factorization := [(2, 1), (3, 1), (5, 1), (7, 1), (61, 1), (349, 1), (12853, 1)]) ?_ (by decide +kernel)
  intro f h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime60324620789 : Nat.Prime 60324620789 := by
  refine Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 2)
    (factorization := [(2, 2), (15081155197, 1)]) ?_ (by decide +kernel)
  intro f h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · norm_num
  · exact prime15081155197

private theorem prime117955793453 : Nat.Prime 117955793453 := by
  refine Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 3)
    (factorization := [(2, 2), (7, 1), (41, 1), (61, 1), (1684409, 1)]) ?_ (by decide +kernel)
  intro f h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime1684409

private theorem prime269311005871 : Nat.Prime 269311005871 := by
  refine Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 3)
    (factorization := [(2, 1), (3, 1), (5, 1), (1103, 1), (8138743, 1)]) ?_ (by decide +kernel)
  intro f h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime8138743

private theorem prime368140581013 : Nat.Prime 368140581013 := by
  refine Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 6)
    (factorization := [(2, 2), (3, 1), (61, 1), (12973, 1), (38767, 1)]) ?_ (by decide +kernel)
  intro f h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime38767

private theorem prime667055378149 : Nat.Prime 667055378149 := by
  refine Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 6)
    (factorization := [(2, 2), (3, 1), (61, 1), (251, 1), (1049, 1), (3461, 1)]) ?_ (by decide +kernel)
  intro f h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime181415551780373 : Nat.Prime 181415551780373 := by
  refine Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 3)
    (factorization := [(2, 2), (7, 1), (13, 1), (59407, 1), (8389489, 1)]) ?_ (by decide +kernel)
  intro f h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime59407
  · exact prime8389489

private theorem prime205592828435671 : Nat.Prime 205592828435671 := by
  refine Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 3)
    (factorization := [(2, 1), (3, 1), (5, 1), (13, 1), (151, 1), (3491133103, 1)]) ?_ (by decide +kernel)
  intro f h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime3491133103

private theorem prime1233556970614027 : Nat.Prime 1233556970614027 := by
  refine Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 2)
    (factorization := [(2, 1), (3, 1), (205592828435671, 1)]) ?_ (by decide +kernel)
  intro f h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime205592828435671

private theorem prime4129098002478469 : Nat.Prime 4129098002478469 := by
  refine Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 2)
    (factorization := [(2, 2), (3, 2), (213881, 1), (536266273, 1)]) ?_ (by decide +kernel)
  intro f h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime213881
  · exact prime536266273

private theorem prime150952534945008101 : Nat.Prime 150952534945008101 := by
  refine Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 2)
    (factorization := [(2, 2), (5, 2), (193, 1), (40583, 1), (192725399, 1)]) ?_ (by decide +kernel)
  intro f h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime40583
  · exact prime192725399

private theorem prime768614336404564651 : Nat.Prime 768614336404564651 := by
  refine Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 3)
    (factorization := [(2, 1), (3, 1), (5, 2), (7, 1), (11, 1), (13, 1), (31, 1), (41, 1), (61, 1), (151, 1), (331, 1), (1321, 1)]) ?_ (by decide +kernel)
  intro f h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime837572496846237547 : Nat.Prime 837572496846237547 := by
  refine Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 2)
    (factorization := [(2, 1), (3, 1), (3259, 1), (1190417, 1), (35982197, 1)]) ?_ (by decide +kernel)
  intro f h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime1190417
  · exact prime35982197

private theorem prime1251199874184129049 : Nat.Prime 1251199874184129049 := by
  refine Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 7)
    (factorization := [(2, 3), (3, 1), (41, 1), (83, 1), (1506511, 1), (10169069, 1)]) ?_ (by decide +kernel)
  intro f h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime1506511
  · exact prime10169069

private theorem prime2305843009213693951 : Nat.Prime 2305843009213693951 := by
  refine Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 37)
    (factorization := [(2, 1), (3, 2), (5, 2), (7, 1), (11, 1), (13, 1), (31, 1), (41, 1), (61, 1), (151, 1), (331, 1), (1321, 1)]) ?_ (by decide +kernel)
  intro f h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem prime105857925181796387581 : Nat.Prime 105857925181796387581 := by
  refine Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 13)
    (factorization := [(2, 2), (3, 1), (5, 1), (13763, 1), (319919, 1), (400699669, 1)]) ?_ (by decide +kernel)
  intro f h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime319919
  · exact prime400699669

private theorem prime256706022814086417731 : Nat.Prime 256706022814086417731 := by
  refine Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 2)
    (factorization := [(2, 1), (5, 1), (6217, 1), (4129098002478469, 1)]) ?_ (by decide +kernel)
  intro f h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime4129098002478469

private theorem prime27610708023890651203183 : Nat.Prime 27610708023890651203183 := by
  refine Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 5)
    (factorization := [(2, 1), (3, 4), (46261, 1), (67433, 1), (68881, 1), (793187, 1)]) ?_ (by decide +kernel)
  intro f h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime46261
  · exact prime67433
  · exact prime68881
  · exact prime793187

private theorem prime406927938325767068295577 : Nat.Prime 406927938325767068295577 := by
  refine Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 5)
    (factorization := [(2, 3), (3, 2), (413869, 1), (53557417, 1), (254977871, 1)]) ?_ (by decide +kernel)
  intro f h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime413869
  · exact prime53557417
  · exact prime254977871

private theorem prime488081469443440966811609 : Nat.Prime 488081469443440966811609 := by
  refine Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 3)
    (factorization := [(2, 3), (11, 1), (31, 1), (7417, 1), (26050889, 1), (925970447, 1)]) ?_ (by decide +kernel)
  intro f h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime26050889
  · exact prime925970447

private theorem prime979820955482707363449737 : Nat.Prime 979820955482707363449737 := by
  refine Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 5)
    (factorization := [(2, 3), (13, 1), (89, 1), (105857925181796387581, 1)]) ?_ (by decide +kernel)
  intro f h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime105857925181796387581

private theorem prime1286107462301499088611236017 : Nat.Prime 1286107462301499088611236017 := by
  refine Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 5)
    (factorization := [(2, 4), (3, 1), (7, 1), (19, 2), (83, 1), (197, 1), (1627, 1), (6607, 1), (60324620789, 1)]) ?_ (by decide +kernel)
  intro f h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime60324620789

private theorem prime18443062416309825827020647673 : Nat.Prime 18443062416309825827020647673 := by
  refine Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 5)
    (factorization := [(2, 3), (3, 3), (29, 1), (2353177, 1), (1251199874184129049, 1)]) ?_ (by decide +kernel)
  intro f h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime2353177
  · exact prime1251199874184129049

private theorem prime844772633693772615371978758153 : Nat.Prime 844772633693772615371978758153 := by
  refine Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 5)
    (factorization := [(2, 3), (3, 3), (7, 1), (1373, 1), (406927938325767068295577, 1)]) ?_ (by decide +kernel)
  intro f h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime406927938325767068295577

private theorem prime133547743724178680727997792227571 : Nat.Prime 133547743724178680727997792227571 := by
  refine Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 2)
    (factorization := [(2, 1), (3, 3), (5, 1), (1013399, 1), (488081469443440966811609, 1)]) ?_ (by decide +kernel)
  intro f h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime1013399
  · exact prime488081469443440966811609

private theorem prime801286462345072084367986753365427 : Nat.Prime 801286462345072084367986753365427 := by
  refine Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 2)
    (factorization := [(2, 1), (3, 1), (133547743724178680727997792227571, 1)]) ?_ (by decide +kernel)
  intro f h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime133547743724178680727997792227571

private theorem prime1340235308854811506044205739394787 : Nat.Prime 1340235308854811506044205739394787 := by
  refine Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 5)
    (factorization := [(2, 1), (3, 1), (7, 1), (61, 1), (563, 1), (2447, 1), (2621, 1), (537945703, 1), (269311005871, 1)]) ?_ (by decide +kernel)
  intro f h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime537945703
  · exact prime269311005871

private theorem prime58173423339751902869230813472914416283229 : Nat.Prime 58173423339751902869230813472914416283229 := by
  refine Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 3)
    (factorization := [(2, 2), (7, 1), (61, 1), (1233556970614027, 1), (27610708023890651203183, 1)]) ?_ (by decide +kernel)
  intro f h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime1233556970614027
  · exact prime27610708023890651203183

private theorem prime30669120530010215512868292472873753475278691 : Nat.Prime 30669120530010215512868292472873753475278691 := by
  refine Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 2)
    (factorization := [(2, 1), (5, 1), (719, 1), (47373853, 1), (682895069, 1), (726783791, 1), (181415551780373, 1)]) ?_ (by decide +kernel)
  intro f h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime47373853
  · exact prime682895069
  · exact prime726783791
  · exact prime181415551780373

private theorem prime7008531058606134366351354208075730417605687061 : Nat.Prime 7008531058606134366351354208075730417605687061 := by
  refine Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 10)
    (factorization := [(2, 2), (5, 1), (7, 1), (61, 1), (837572496846237547, 1), (979820955482707363449737, 1)]) ?_ (by decide +kernel)
  intro f h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime837572496846237547
  · exact prime979820955482707363449737

private theorem prime4337164459554189228512446723299955772556035600216861 : Nat.Prime 4337164459554189228512446723299955772556035600216861 := by
  refine Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 2)
    (factorization := [(2, 2), (5, 1), (256706022814086417731, 1), (844772633693772615371978758153, 1)]) ?_ (by decide +kernel)
  intro f h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact prime256706022814086417731
  · exact prime844772633693772615371978758153

private theorem prime37039384484592776011496295016981622297628544025851992941 : Nat.Prime 37039384484592776011496295016981622297628544025851992941 := by
  refine Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 3)
    (factorization := [(2, 2), (5, 1), (7, 1), (61, 1), (4337164459554189228512446723299955772556035600216861, 1)]) ?_ (by decide +kernel)
  intro f h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime4337164459554189228512446723299955772556035600216861

private theorem prime755329623338365767690003976874558819319370593128035091773 : Nat.Prime 755329623338365767690003976874558819319370593128035091773 := by
  refine Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 11)
    (factorization := [(2, 2), (3, 2), (7, 1), (61, 1), (23017, 1), (49429, 1), (5327701, 1), (6303162421, 1), (1286107462301499088611236017, 1)]) ?_ (by decide +kernel)
  intro f h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime49429
  · exact prime5327701
  · exact prime6303162421
  · exact prime1286107462301499088611236017

private theorem prime45388918821243922076531264049185505868800192485507712713181818563 : Nat.Prime 45388918821243922076531264049185505868800192485507712713181818563 := by
  refine Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 5)
    (factorization := [(2, 1), (3, 1), (7, 1), (61, 1), (67, 1), (239, 1), (97379, 1), (4080931, 1), (150952534945008101, 1), (18443062416309825827020647673, 1)]) ?_ (by decide +kernel)
  intro f h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime97379
  · exact prime4080931
  · exact prime150952534945008101
  · exact prime18443062416309825827020647673

private theorem prime35560193412972319062061768261639727517478499914167548496031688280584977077562191671059223282469465959 : Nat.Prime 35560193412972319062061768261639727517478499914167548496031688280584977077562191671059223282469465959 := by
  refine Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 7)
    (factorization := [(2, 1), (7, 2), (17, 1), (61, 1), (127, 1), (389, 1), (3617, 1), (14033, 1), (5678293, 1), (801286462345072084367986753365427, 1), (30669120530010215512868292472873753475278691, 1)]) ?_ (by decide +kernel)
  intro f h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime5678293
  · exact prime801286462345072084367986753365427
  · exact prime30669120530010215512868292472873753475278691

set_option maxHeartbeats 3200000 in
private theorem wagstaff1709Prime : Nat.Prime wagstaff1709 := by
  refine Mathlib.Tactic.Primality.prime_of_lucasCheck (a := 7)
    (factorization := [(2, 1), (5, 1), (29, 1), (43, 1), (113, 1), (127, 1), (733, 1), (1709, 1), (3456749, 1), (5124001, 1), (33282089, 1), (57461778571, 1), (117955793453, 1), (368140581013, 1), (667055378149, 1), (768614336404564651, 1), (2305843009213693951, 1), (1340235308854811506044205739394787, 1), (58173423339751902869230813472914416283229, 1), (7008531058606134366351354208075730417605687061, 1), (37039384484592776011496295016981622297628544025851992941, 1), (755329623338365767690003976874558819319370593128035091773, 1), (45388918821243922076531264049185505868800192485507712713181818563, 1), (35560193412972319062061768261639727517478499914167548496031688280584977077562191671059223282469465959, 1)]) ?_ (by decide +kernel)
  intro f h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime3456749
  · exact prime5124001
  · exact prime33282089
  · exact prime57461778571
  · exact prime117955793453
  · exact prime368140581013
  · exact prime667055378149
  · exact prime768614336404564651
  · exact prime2305843009213693951
  · exact prime1340235308854811506044205739394787
  · exact prime58173423339751902869230813472914416283229
  · exact prime7008531058606134366351354208075730417605687061
  · exact prime37039384484592776011496295016981622297628544025851992941
  · exact prime755329623338365767690003976874558819319370593128035091773
  · exact prime45388918821243922076531264049185505868800192485507712713181818563
  · exact prime35560193412972319062061768261639727517478499914167548496031688280584977077562191671059223282469465959

namespace SharpBounds

/-- Largest odd prime exponent `p ≥ C` certified in Lean 4 for which the Wagstaff number `(2^p + 1) / 3`
    is prime (`p = 23` gives `2,796,203`, higher primes `p = 31, 43, 61, 79, ...` advance the record). -/
def target_pred (C : ℝ) : Prop :=
  ∃ p : ℕ, Nat.Prime p ∧ 3 ≤ p ∧ C ≤ (p : ℝ) ∧ Nat.Prime ((2 ^ p + 1) / 3)

theorem target_bound : target_pred (1709 : ℝ) := by
  refine ⟨1709, by norm_num, by norm_num, le_rfl, ?_⟩
  rw [show ((2 ^ 1709 + 1) / 3 : ℕ) = wagstaff1709 by decide +kernel]
  exact wagstaff1709Prime

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
