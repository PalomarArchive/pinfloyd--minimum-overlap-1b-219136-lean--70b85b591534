module

public import Overlap.Inputs
public import Overlap.Statements

@[expose] public section

noncomputable section
namespace InputRows

theorem lengthRows (rs : List (List Nat)) (h : rs.map List.length = List.replicate 107 2048) :
    rs.flatten.length = 219136 := by
  rw [List.length_flatten, h]
  decide +kernel

theorem total_length : rows.flatten.length = 219136 := lengthRows rows lengths

/-- Read consecutive cells in the order of the certified rows. -/
def indexed {n : Nat} (xs : List Nat) (h : xs.length = n) : Fin n → Nat :=
  fun i => xs[i.val]'(by rw [h]; exact i.isLt)

theorem indexed_eq {n : Nat} (xs : List Nat) (h : xs.length = n) :
    List.ofFn (indexed xs h) = xs := by
  subst n
  exact List.ofFn_getElem

noncomputable def witness : Fin 219136 → Nat := @indexed 219136 rows.flatten total_length

theorem witness_eq : List.ofFn witness = rows.flatten :=
  @indexed_eq 219136 rows.flatten total_length

theorem validMass (rs : List (List Nat)) :
    (rs.flatten.all (fun v => decide (v ≤ 9007199254740992)) = true) ↔
      (rs.map summarize).all Summary.valid = true := by
  induction rs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatten_cons, List.all_append, Bool.and_eq_true, List.map_cons,
      List.all_cons, ih]
    rfl

theorem sumRows (rs : List (List Nat)) :
    rs.flatten.sum = ((rs.map summarize).map Summary.mass).sum := by
  induction rs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatten_cons, List.sum_append, ih]
    rfl

theorem validInput {n : Nat} (v : Fin n → Nat) (rs : List (List Nat)) (totals : List Summary)
    (hv : List.ofFn v = rs.flatten) (ht : rs.map summarize = totals)
    (ha : totals.all Summary.valid = true)
    (hm : 2 * (totals.map Summary.mass).sum = n * 9007199254740992) :
    (∀ i, v i ≤ 9007199254740992) ∧ 2 * ∑ i, v i = n * 9007199254740992 := by
  constructor
  · have hall : (List.ofFn v).all (fun a => decide (a ≤ 9007199254740992)) = true := by
      rw [hv, validMass, ht]
      exact ha
    intro i
    have hi : v i ∈ List.ofFn v := List.mem_ofFn.mpr ⟨i,rfl⟩
    exact of_decide_eq_true (List.all_eq_true.mp hall (v i) hi)
  · rw [← Fin.sum_ofFn, hv, sumRows, ht]
    exact hm

theorem input_ok :
    (∀ i, witness i ≤ 9007199254740992) ∧
    2 * ∑ i, witness i = 219136 * 9007199254740992 :=
  @validInput 219136 witness rows table witness_eq summaries (by decide +kernel) (by decide +kernel)

end InputRows
