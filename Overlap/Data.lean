module

public import Overlap.Rows
public import Overlap.Mass
public import Overlap.All
public import Overlap.Statements

@[expose] public section

namespace Complete
open Erdos36UpperBound Erdos36UB InputRows Coefficients Coefficient79
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem data :
    let q := InputRows.witness
    (∀ i, q i ≤ 9007199254740992) ∧
    2 * ∑ i, q i = 219136 * 9007199254740992 ∧
    (∀ k : ℤ, -(219136 : ℤ) < k → k < 219136 → total 9007199254740992 q k ≤ cap) ∧
    total 9007199254740992 q 56832 = cap := by
  let q := InputRows.witness
  obtain ⟨hq, mass⟩ := InputRows.input_ok
  refine ⟨hq, mass, ?_⟩
  have hpoly := inputs q rows witness_eq lengths
  rw [a_ok, b_ok] at hpoly
  have co := coefficient 219136 9007199254740992 (2 ^ 126)
    (by decide +kernel) (by decide +kernel) q hq _ _ hpoly.1 hpoly.2
  have all := outputLimb 126 11 107 (by decide) A B
    (by decide +kernel) (by decide +kernel) cap slices
  constructor
  · intro k lo hi
    exact ((total_eq _ _ _ k).trans (co k ⟨lo, hi⟩)).le.trans (all.1 _)
  · have point := all.2 79 (by decide) 511 (by decide)
    have pick := co 56832 (by decide)
    exact (total_eq _ _ _ 56832).trans (pick.trans (point.trans Coefficient79.block79.2))

end Complete
