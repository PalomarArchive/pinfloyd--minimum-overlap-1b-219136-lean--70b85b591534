module

public import Overlap.Arithmetic
public import Overlap.Inputs
import Overlap.Mass

@[expose] public section

namespace Complete
open Erdos36UpperBound InputRows
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 256

theorem collapse (B m : Nat) (rows : List (List Nat)) (h : ∀ xs ∈ rows, xs.length = m) :
    polyEval (B ^ m) (rows.map (polyEval B)) = polyEval B rows.flatten := by
  induction rows with
  | nil => rfl
  | cons x xs ih =>
    have hx := h x (List.mem_cons_self ..)
    have ht : ∀ ys ∈ xs, ys.length = m := fun y hy => h y (List.mem_cons_of_mem _ hy)
    rw [List.map_cons, List.flatten_cons, polyEval_append, polyEval, hx, ih ht]

theorem packedFront (xs : List Nat) : front xs = polyEval (2 ^ 126) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change x + (front xs <<< 126) = _
    rw [polyEval, Nat.shiftLeft_eq, ih, Nat.mul_comm (polyEval _ xs)]

def complement (x : Nat) := 9007199254740992 - x

theorem packedBack (xs : List Nat) :
    back xs = front (xs.reverse.map complement) := by
  unfold front back
  rw [List.foldl_eq_foldr_reverse, List.foldr_map]
  rfl

theorem evalRows (rs : List (List Nat)) (h : ∀ xs ∈ rs, xs.length = 2048) :
    polyEval (2 ^ (126 * 2 ^ 11)) (rs.map front) = polyEval (2 ^ 126) rs.flatten := by
  have he : front = polyEval (2^126) := funext packedFront
  rw [he, Nat.pow_mul]
  exact collapse _ 2048 rs h

theorem evalFn {N : Nat} (q : Fin N → Nat) (B : Nat) :
    polyEval B (List.ofFn q) = ∑ i : Fin N, q i * B ^ i.val := by
  rw [polyEval_eq_sum_getD, List.length_ofFn,
    ← Fin.sum_univ_eq_sum_range (fun i => (List.ofFn q).getD i 0 * B^i) N]
  apply Finset.sum_congr rfl
  intro i _
  have h : i.val < (List.ofFn q).length := by simpa using i.isLt
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, List.getElem_ofFn, Option.getD_some]

theorem revList {N : Nat} (q : Fin N → Nat) :
    (List.ofFn q).reverse.map complement = List.ofFn (revQ 9007199254740992 q) := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    rw [List.getElem_map, List.getElem_reverse, List.getElem_ofFn, List.getElem_ofFn]
    simp only [complement, revQ, List.length_ofFn]

theorem inputs {N : Nat} (q : Fin N → Nat) (rs : List (List Nat))
    (hflat : List.ofFn q = rs.flatten)
    (hlength : rs.map List.length = List.replicate 107 2048) :
    polyEval (2 ^ (126 * 2 ^ 11)) (rs.map front) =
       ∑ i : Fin N, q i * (2 ^ 126) ^ i.val ∧
    polyEval (2 ^ (126 * 2 ^ 11)) (rs.map back).reverse =
       ∑ j : Fin N, revQ 9007199254740992 q j * (2 ^ 126) ^ j.val := by
  have hs : ∀ xs ∈ rs, xs.length = 2048 := by
    intro xs hx
    have hm := List.mem_map_of_mem (f := List.length) hx
    rw [hlength] at hm
    exact (List.mem_replicate.mp hm).2
  constructor
  · rw [evalRows rs hs, ← hflat, evalFn]
  · let flipRow : List Nat → List Nat := fun xs => xs.reverse.map complement
    have hrev : ∀ xs ∈ (rs.map flipRow).reverse, xs.length = 2048 := by
      intro xs hx
      rw [List.mem_reverse, List.mem_map] at hx
      obtain ⟨ys, hm, rfl⟩ := hx
      simpa only [flipRow, List.length_map, List.length_reverse] using hs ys hm
    have hb : (rs.map back).reverse = (rs.map flipRow).reverse.map front := by
      rw [List.map_reverse, List.map_map]
      exact congrArg List.reverse (congrArg (fun f => rs.map f) (show back = front ∘ flipRow from funext packedBack))
    have hfl : (rs.map flipRow).reverse.flatten = (rs.flatten.reverse.map complement) := by
      rw [List.reverse_flatten, List.map_flatten, List.map_reverse, List.map_map]
      rfl
    rw [hb, evalRows _ hrev, hfl, ← hflat, revList, evalFn]
end Complete
