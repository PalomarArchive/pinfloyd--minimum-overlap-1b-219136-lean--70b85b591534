module

public import Overlap.Arithmetic
public import Overlap.Packed

@[expose] public section
noncomputable section
namespace InputRows
open Erdos36UpperBound Coefficients

set_option maxHeartbeats 10000000

/-- Decode the low coefficients first, in the order of the cells. -/
def unpack : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, a => a % (2 ^ 126) :: unpack n (a >>> 126)

def pieces (a : Nat) : List (List Nat) :=
  (List.range 16).map fun j => unpack 128 ((a >>> (16128 * j)) % (2 ^ 16128))

def row (a : Nat) := (pieces a).flatten
def rows := A.map row

def front (xs : List Nat) := polyEval (2 ^ 126) xs
def complement (v : Nat) := 9007199254740992 - v
def back (xs : List Nat) := front (xs.reverse.map complement)

structure Summary where
  count : Nat
  valid : Bool
  mass : Nat
  left : Nat
  right : Nat
  deriving DecidableEq

def summarize (xs : List Nat) : Summary :=
  ⟨xs.length, xs.all (fun v => decide (v ≤ 9007199254740992)), xs.sum, front xs, back xs⟩

def merge (p q : Summary) : Summary :=
  ⟨p.count + q.count, p.valid && q.valid, p.mass + q.mass,
   p.left + (q.left <<< (126 * p.count)), q.right + (p.right <<< (126 * q.count))⟩

theorem front_append (xs ys : List Nat) :
    front (xs ++ ys) = front xs + (front ys <<< (126 * xs.length)) := by
  unfold front
  rw [polyEval_append, Nat.shiftLeft_eq, Nat.pow_mul, Nat.mul_comm (polyEval _ ys)]

theorem summarize_append (xs ys : List Nat) :
    summarize (xs ++ ys) = merge (summarize xs) (summarize ys) := by
  simp only [summarize, merge, List.length_append, List.all_append, List.sum_append,
    back, List.reverse_append, List.map_append, front_append, List.length_map, List.length_reverse]

def collect (rs : List (List Nat)) : Summary :=
  (rs.map summarize).foldr merge (summarize [])

theorem collect_eq (rs : List (List Nat)) : summarize rs.flatten = collect rs := by
  induction rs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatten_cons, summarize_append, ih]
    rfl

theorem certified (a b s : Nat)
    (cert : collect (pieces a) = ⟨2048, true, s, a, b⟩) :
    summarize (row a) = ⟨2048, true, s, a, b⟩ :=
  (collect_eq _).trans cert

end InputRows
