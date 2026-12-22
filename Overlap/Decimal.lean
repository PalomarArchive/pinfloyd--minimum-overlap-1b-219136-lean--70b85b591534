module

public import Lean

@[expose] public section

namespace DecimalProof
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

def digits (xs : List Nat) : List Char :=
  xs.flatMap fun a => Nat.toDigits 10 a ++ ['\n']

theorem render (xs : List Nat) :
    String.join (xs.map (fun a => toString a ++ "\n")) = String.ofList (digits xs) := by
  induction xs with
  | nil => simp [digits]
  | cons n ns ih =>
    rw [List.map_cons, String.join_cons, ih, Nat.toString_eq_ofList_toDigits]
    change (String.ofList (Nat.toDigits 10 n) ++ "\n") ++
      String.ofList (digits ns) = String.ofList ((Nat.toDigits 10 n ++ ['\n']) ++ digits ns)
    rw [String.ofList_append, String.ofList_append]

theorem bind {n : Nat} (xs : List Nat) (text : String)
    (size : xs.length = n) (cert : String.ofList (digits xs) = text) :
    ∃ q : Fin n → Nat, List.ofFn q = xs ∧
      String.join ((List.ofFn q).map (fun a => toString a ++ "\n")) = text := by
  subst n
  refine ⟨fun i : Fin xs.length => xs[i.val], List.ofFn_getElem, ?_⟩
  rw [List.ofFn_getElem, render, cert]
end DecimalProof


open Lean Elab Tactic Meta
/-- Ask Lean's kernel to check an ordinary Eq.refl term, without unfolding the two sides in the elaborator. -/
elab "check_refl" : tactic => withMainContext do
  let goal ← getMainGoal
  let ty ← goal.getType
  let some (_, lhs, _) := ty.eq? | throwError "expected equality"
  let pf ← mkEqRefl lhs
  let lemmaName ← withOptions (Elab.async.set · false) do
    mkAuxLemma [] ty pf
  goal.assign (mkConst lemmaName)
  replaceMainGoal []

open Lean Elab Term
namespace DecimalProof

/-- Generate constructors. Each generated list is checked by the kernel below. -/
elab "append_chars% " s:str : term => do
  let ty := mkApp (mkConst ``List [.zero]) (mkConst ``Char)
  let con := mkApp (mkConst ``List.cons [.zero]) (mkConst ``Char)
  let lut := (Array.range 128).map fun i => mkApp con (mkApp (mkConst ``Char.ofNat) (mkRawNatLit i))
  let mut e := mkBVar 0
  for ch in s.getString.toList.reverse do
    if ch.toNat >= 128 then throwError "expected ASCII"
    e := mkApp lut[ch.toNat]! e
  return mkLambda `tail .default ty e

elab "heights% " s:str : term => do
  let con := mkApp (mkConst ``List.cons [.zero]) (mkConst ``Nat)
  let mut e := mkApp (mkConst ``List.nil [.zero]) (mkConst ``Nat)
  for num in (s.getString.splitOn " ").reverse do
    let some n := num.toNat? | throwError "bad decimal"
    e := mkApp2 con (mkRawNatLit n) e
  return e

def Good (xs : List Nat) (f : List Char → List Char) (n : Nat) : Prop :=
  xs.length = n ∧ (fun t => digits xs ++ t) = f

theorem pair {xs ys : List Nat} {a b : List Char → List Char} {n m : Nat}
    (p : Good xs a n) (q : Good ys b m) :
    Good (xs ++ ys) (fun t => a (b t)) (n+m) := by
  obtain ⟨px, rfl⟩ := p
  obtain ⟨qy, rfl⟩ := q
  exact ⟨by rw [List.length_append, px, qy], by funext; simp [digits]⟩

theorem finish {xs : List Nat} {a : List Char → List Char} {n : Nat} {text : String}
    (p : Good xs a n) (q : String.ofList (a []) = text) :
    ∃ v : Fin n → Nat, List.ofFn v = xs ∧
      String.join ((List.ofFn v).map (fun x => toString x ++ "\n")) = text := by
  apply bind xs text p.1
  rw [← p.2] at q
  simpa only [List.append_nil] using q
end DecimalProof
