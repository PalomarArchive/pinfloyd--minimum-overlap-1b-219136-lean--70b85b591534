module

public import Overlap.Batch070

@[expose] public section
noncomputable section
namespace InputRows
open Coefficients
set_option maxHeartbeats 1000000000
set_option Elab.async false
set_option maxRecDepth 12000

theorem checked80 : summarize (row a80) = ⟨2048, true, 6708539976238168064, a80, b26⟩ :=
  certified a80 b26 6708539976238168064 (by decide +kernel)

theorem checked81 : summarize (row a81) = ⟨2048, true, 18446744073704028992, a81, b25⟩ :=
  certified a81 b25 18446744073704028992 (by decide +kernel)

theorem checked82 : summarize (row a82) = ⟨2048, true, 18022579345528814113, a82, b24⟩ :=
  certified a82 b24 18022579345528814113 (by decide +kernel)

theorem checked83 : summarize (row a83) = ⟨2048, true, 7698223771141207100, a83, b23⟩ :=
  certified a83 b23 7698223771141207100 (by decide +kernel)

theorem checked84 : summarize (row a84) = ⟨2048, true, 40287462986492171, a84, b22⟩ :=
  certified a84 b22 40287462986492171 (by decide +kernel)

theorem checked85 : summarize (row a85) = ⟨2048, true, 297465441223128696, a85, b21⟩ :=
  certified a85 b21 297465441223128696 (by decide +kernel)

theorem checked86 : summarize (row a86) = ⟨2048, true, 303722053019656603, a86, b20⟩ :=
  certified a86 b20 303722053019656603 (by decide +kernel)

theorem checked87 : summarize (row a87) = ⟨2048, true, 3452852723248553286, a87, b19⟩ :=
  certified a87 b19 3452852723248553286 (by decide +kernel)

theorem checked88 : summarize (row a88) = ⟨2048, true, 12813338285948500549, a88, b18⟩ :=
  certified a88 b18 12813338285948500549 (by decide +kernel)

theorem checked89 : summarize (row a89) = ⟨2048, true, 14575484980843372510, a89, b17⟩ :=
  certified a89 b17 14575484980843372510 (by decide +kernel)

end InputRows
