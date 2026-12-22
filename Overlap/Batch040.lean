module

public import Overlap.Batch030

@[expose] public section
noncomputable section
namespace InputRows
open Coefficients
set_option maxHeartbeats 1000000000
set_option Elab.async false
set_option maxRecDepth 12000

theorem checked40 : summarize (row a40) = ⟨2048, true, 13766610352032712977, a40, b66⟩ :=
  certified a40 b66 13766610352032712977 (by decide +kernel)

theorem checked41 : summarize (row a41) = ⟨2048, true, 15816363741396298270, a41, b65⟩ :=
  certified a41 b65 15816363741396298270 (by decide +kernel)

theorem checked42 : summarize (row a42) = ⟨2048, true, 12842348500553046944, a42, b64⟩ :=
  certified a42 b64 12842348500553046944 (by decide +kernel)

theorem checked43 : summarize (row a43) = ⟨2048, true, 12221445716231468084, a43, b63⟩ :=
  certified a43 b63 12221445716231468084 (by decide +kernel)

theorem checked44 : summarize (row a44) = ⟨2048, true, 16169856287455706625, a44, b62⟩ :=
  certified a44 b62 16169856287455706625 (by decide +kernel)

theorem checked45 : summarize (row a45) = ⟨2048, true, 15424704914005046624, a45, b61⟩ :=
  certified a45 b61 15424704914005046624 (by decide +kernel)

theorem checked46 : summarize (row a46) = ⟨2048, true, 9508055902490232484, a46, b60⟩ :=
  certified a46 b60 9508055902490232484 (by decide +kernel)

theorem checked47 : summarize (row a47) = ⟨2048, true, 17650415610699384754, a47, b59⟩ :=
  certified a47 b59 17650415610699384754 (by decide +kernel)

theorem checked48 : summarize (row a48) = ⟨2048, true, 18265828368415279132, a48, b58⟩ :=
  certified a48 b58 18265828368415279132 (by decide +kernel)

theorem checked49 : summarize (row a49) = ⟨2048, true, 18391330554003479673, a49, b57⟩ :=
  certified a49 b57 18391330554003479673 (by decide +kernel)

end InputRows
