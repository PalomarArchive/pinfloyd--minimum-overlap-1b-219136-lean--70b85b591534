module

public import Overlap.Data
public import Overlap.Foundation

/-! pinfloyd used UMC, their verification system, to check the mathematical result. -/

@[expose] public section

open MeasureTheory Set Complete Coefficient79
open scoped BigOperators
set_option maxHeartbeats 6000000
set_option maxRecDepth 80000

namespace Complete
noncomputable def ratio : ℝ :=
  3385499465470243300449635963235296453 / 8889212221811624900044209715624804352

theorem scale_eq :
    2 * (cap : ℝ) / (((219136:ℕ) : ℝ) * ((9007199254740992:ℕ) : ℝ)^2) = ratio := by
  norm_num [cap, ratio]

theorem scale_le (n : Nat) (h : n ≤ cap) :
    2 * (n : ℝ) / (((219136:ℕ) : ℝ) * ((9007199254740992:ℕ) : ℝ)^2) ≤ ratio := by
  rw [← scale_eq]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr h) (by norm_num)) (by positivity)

theorem outside (f g : ℝ → ℝ) (hg : ∀ t ∉ Set.Icc (-1:ℝ) 1, f t = 0 ∧ g t = 0)
    (x : ℝ) (hx : x ∉ Set.Icc (-2:ℝ) 2) :
    (∫ t in Set.Icc (-1:ℝ) 1, f t * g (t + x)) = 0 := by
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro t ht
  have htx : t + x ∉ Set.Icc (-1:ℝ) 1 := by
    intro hi
    exact hx ⟨by linarith [hi.1,ht.2], by linarith [hi.2,ht.1]⟩
  exact mul_eq_zero_of_right _ (hg _ htx).2
end Complete

theorem erdos_1b_witness_upper : WitnessUpper := by
  unfold WitnessUpper
  intro N D M
  obtain ⟨q, txt, hq, hmass, ht, _⟩ := Complete.data
  refine ⟨q, txt, hq, hmass, ?_⟩
  intro h cell f g I X admissible H bounds C
  have hn : 0 < N := by decide
  have hd : 0 < D := by decide
  have ok : admissible f g := erdos_1b_grid_admissible N D hn hd q hq hmass
  have reg := erdos_1b_registry_upper f g ok
  have val := erdos_1b_grid_value N D hn hd q hq hmass
  obtain ⟨k, lo, hi, top⟩ := erdos_1b_grid_max N D hn hd q hq hmass
  have peakBound : H f g ((k : ℝ) * h) ≤ M :=
    (val k lo hi).le.trans (scale_le (total D q k) (ht k lo hi))
  have every (x : ℝ) : H f g x ≤ M := by
    by_cases hx : x ∈ X
    · exact (top x hx).trans peakBound
    · have hz : H f g x = 0 := Complete.outside f g ok.2.1 x hx
      exact hz.le.trans (show (0:ℝ) ≤ ratio by unfold ratio; positivity)
  have ne : (H f g '' X).Nonempty :=
    ⟨H f g 0, 0, (show (0:ℝ) ∈ Set.Icc (-2:ℝ) 2 by norm_num), rfl⟩
  have ub : sSup (H f g '' X) ≤ M := by
    refine csSup_le ne ?_
    rintro _ ⟨x, _, rfl⟩
    exact every x
  refine ⟨ok, every, reg.1, reg.2.1, ub, reg.2.1.trans ub, ?_⟩
  change ratio < _
  norm_num [ratio]

theorem erdos_1b_witness_peak : WitnessPeak := by
  unfold WitnessPeak
  intro N D M
  obtain ⟨q, txt, hq, hmass, _, hit⟩ := Complete.data
  refine ⟨q, txt, hq, hmass, ?_⟩
  intro h cell f g I H
  have val := erdos_1b_grid_value N D (by decide) (by decide) q hq hmass
  have he : H f g ((↑(56832:ℤ) : ℝ) * h) =
      2 * (total D q 56832 : ℝ) / ((N:ℝ) * (D:ℝ)^2) :=
    val 56832 (by decide) (by decide)
  rw [show ((56832:ℤ):ℝ) = 56832 by norm_num, show total D q 56832 = cap from hit] at he
  exact he.trans scale_eq
