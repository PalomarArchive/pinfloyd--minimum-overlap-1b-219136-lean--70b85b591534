module

public import Overlap.Batch040

@[expose] public section
noncomputable section
namespace InputRows
open Coefficients
set_option maxHeartbeats 1000000000
set_option Elab.async false
set_option maxRecDepth 12000

theorem checked50 : summarize (row a50) = ⟨2048, true, 16503376481731450078, a50, b56⟩ :=
  certified a50 b56 16503376481731450078 (by decide +kernel)

theorem checked51 : summarize (row a51) = ⟨2048, true, 18446744073705926612, a51, b55⟩ :=
  certified a51 b55 18446744073705926612 (by decide +kernel)

theorem checked52 : summarize (row a52) = ⟨2048, true, 18446744073708510629, a52, b54⟩ :=
  certified a52 b54 18446744073708510629 (by decide +kernel)

theorem checked53 : summarize (row a53) = ⟨2048, true, 18446743716773969695, a53, b53⟩ :=
  certified a53 b53 18446743716773969695 (by decide +kernel)

theorem checked54 : summarize (row a54) = ⟨2048, true, 18446744073708858942, a54, b52⟩ :=
  certified a54 b52 18446744073708858942 (by decide +kernel)

theorem checked55 : summarize (row a55) = ⟨2048, true, 18446744073707262246, a55, b51⟩ :=
  certified a55 b51 18446744073707262246 (by decide +kernel)

theorem checked56 : summarize (row a56) = ⟨2048, true, 11047351846759725828, a56, b50⟩ :=
  certified a56 b50 11047351846759725828 (by decide +kernel)

theorem checked57 : summarize (row a57) = ⟨2048, true, 15116545041688318418, a57, b49⟩ :=
  certified a57 b49 15116545041688318418 (by decide +kernel)

theorem checked58 : summarize (row a58) = ⟨2048, true, 18323697325237221699, a58, b48⟩ :=
  certified a58 b48 18323697325237221699 (by decide +kernel)

theorem checked59 : summarize (row a59) = ⟨2048, true, 16883281665548210385, a59, b47⟩ :=
  certified a59 b47 16883281665548210385 (by decide +kernel)

end InputRows
