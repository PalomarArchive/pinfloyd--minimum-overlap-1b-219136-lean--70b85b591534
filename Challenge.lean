module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! pinfloyd used UMC, their verification system, to check the mathematical result. -/

@[expose] public section

open MeasureTheory Set
open scoped BigOperators
noncomputable section

/-- Decimal heights from the published witness, one per line with a final LF. -/
def publishedHeights : String := include_str "heights.txt"

/-- A witness for the registry upper bound, with the overlap bounded on the real line. -/
def WitnessUpper : Prop :=
  let N : ℕ := 219136
  let D : ℕ := 9007199254740992
  let M : ℝ :=
    3385499465470243300449635963235296453 /
    8889212221811624900044209715624804352
  ∃ q : Fin N → ℕ,
    String.join ((List.ofFn q).map (fun a => toString a ++ "\n")) = publishedHeights ∧
    (∀ i, q i ≤ D) ∧
    2 * ∑ i, q i = N * D ∧
    let h : ℝ := 2 / (N : ℝ)
    let cell : Fin N → Set ℝ := fun i =>
      let a := -1 + (i.val : ℝ) * h
      if i.val + 1 = N then Set.Icc a 1 else Set.Ico a (a + h)
    let f : ℝ → ℝ := fun t =>
      ∑ i, (cell i).indicator (fun _ => (q i : ℝ) / D) t
    let g : ℝ → ℝ := fun t =>
      ∑ i, (cell i).indicator (fun _ => 1 - (q i : ℝ) / D) t
    let I := Set.Icc (-1 : ℝ) 1
    let X := Set.Icc (-2 : ℝ) 2

    let admissible : (ℝ → ℝ) → (ℝ → ℝ) → Prop :=
      fun u v =>
        (∀ t ∈ I,
          0 ≤ u t ∧ u t ≤ 1 ∧
          0 ≤ v t ∧ v t ≤ 1 ∧
          u t + v t = 1) ∧
        (∀ t ∉ I, u t = 0 ∧ v t = 0) ∧
        (∫ t : ℝ, u t) = 1

    let H : (ℝ → ℝ) → (ℝ → ℝ) → ℝ → ℝ :=
      fun u v x =>
        ∫ t in I, u t * v (t + x)

    let bounds : Set ℝ :=
      {c : ℝ | ∀ u v : ℝ → ℝ,
        admissible u v →
        c ≤ sSup (H u v '' X)}

    let C : ℝ := sSup bounds
    admissible f g ∧
    (∀ x : ℝ, H f g x ≤ M) ∧
    IsGreatest bounds C ∧
    C ≤ sSup (H f g '' X) ∧
    sSup (H f g '' X) ≤ M ∧
    C ≤ M ∧
    M < (380854836288324906 : ℝ) / 1000000000000000000

/-- The same file gives equality at the positive grid index 56832. -/
def WitnessPeak : Prop :=
  let N : ℕ := 219136
  let D : ℕ := 9007199254740992
  let M : ℝ :=
    3385499465470243300449635963235296453 /
    8889212221811624900044209715624804352
  ∃ q : Fin N → ℕ,
    String.join ((List.ofFn q).map (fun a => toString a ++ "\n")) = publishedHeights ∧
    (∀ i, q i ≤ D) ∧
    2 * ∑ i, q i = N * D ∧
    let h : ℝ := 2 / (N : ℝ)
    let cell : Fin N → Set ℝ := fun i =>
      let a := -1 + (i.val : ℝ) * h
      if i.val + 1 = N then Set.Icc a 1 else Set.Ico a (a + h)
    let f : ℝ → ℝ := fun t =>
      ∑ i, (cell i).indicator (fun _ => (q i : ℝ) / D) t
    let g : ℝ → ℝ := fun t =>
      ∑ i, (cell i).indicator (fun _ => 1 - (q i : ℝ) / D) t
    let I := Set.Icc (-1 : ℝ) 1
    let H : (ℝ → ℝ) → (ℝ → ℝ) → ℝ → ℝ :=
      fun u v x =>
        ∫ t in I, u t * v (t + x)
    H f g ((56832 : ℝ) * h) = M

end

/-- The registry constant is bounded by the exact fraction for this witness. -/
theorem erdos_1b_witness_upper : WitnessUpper := by sorry

/-- The witness reaches that fraction at the specified shift. -/
theorem erdos_1b_witness_peak : WitnessPeak := by sorry
