module

public import Overlap.Packed
public import Erdos36UpperBound.DirectConvZip
import Overlap.Rows

@[expose] public section

-- The block containing the claimed maximum. The imported definitions and soundness
-- lemmas are J. P. Samar's, Apache-2.0, commit 57b2c92af632a1754383cea0808d40269a74fb44.
open Erdos36UpperBound Erdos36UpperBound.Direct Coefficients
namespace Coefficient79
set_option maxHeartbeats 1000000000
set_option maxRecDepth 100000
def cap : Nat := 3385499465470243300449635963235296453
noncomputable def value : Nat := sliceBlock (2 ^ (126 * 2 ^ 11)) A B 79

theorem coordinates :
    (219136 - 1 - 56832 : Nat) = 79 * 2048 + 511 ∧
    (2 * 8889212221811624900044209715624804352 : Nat) =
      219136 * 9007199254740992 ^ 2 := by decide +kernel

theorem test79 :
    checkTree (sliceBlockZip 258048 A B 79) 126 cap 11 = true ∧
    limb (2^126) (sliceBlockZip 258048 A B 79) 511 = cap := by
  decide +kernel

theorem block79 :
    (∀ i : Nat, i < 2048 → limb (2^126) value i ≤ cap) ∧
    limb (2^126) value 511 = cap := by
  have h : checkTree value 126 cap 11 = true :=
    checkSliceZip_sound 258048 126 cap 11 A B 79 rfl test79.1
  refine ⟨(checkTree_sound 126 cap 11 value h).2, ?_⟩
  have e := test79.2
  rw [sliceBlockZip_eq] at e
  exact e

end Coefficient79
