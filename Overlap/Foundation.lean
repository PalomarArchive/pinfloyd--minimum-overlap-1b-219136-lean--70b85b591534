module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.LinearCombination

@[expose] public section

open MeasureTheory Set Filter
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1500000
set_option linter.unusedVariables false

namespace Grid
def tile {N : ℕ} (h : ℝ) (i : Fin N) : Set ℝ :=
  let a := -1 + (i.val : ℝ) * h
  if i.val + 1 = N then Icc a 1 else Ico a (a+h)

def tent (h y : ℝ) : ℝ := max (h - |y|) 0

lemma length_eq (a b h x : ℝ) :
    max (min (a+h) (b+h-x) - max a (b-x)) 0 = tent h (b-a-x) := by
  unfold tent
  rcases le_total a (b-x) with e|e
  · rw [max_eq_right e, min_eq_left (by linarith : a+h ≤ b+h-x),
        abs_of_nonneg (by linarith : 0 ≤ b-a-x)]
    congr 1
    ring
  · rw [max_eq_left e, min_eq_right (by linarith : b+h-x ≤ a+h),
        abs_of_nonpos (by linarith : b-a-x ≤ 0)]
    congr 1
    ring

lemma tile_ae {N : ℕ} (h : ℝ) (nh : (N:ℝ)*h = 2) (i : Fin N) (x : ℝ) :
    ∀ᵐ t : ℝ ∂volume, t+x ∈ tile h i ↔
      -1 + (i.val:ℝ)*h ≤ t+x ∧ t+x < -1 + (i.val:ℝ)*h+h := by
  filter_upwards [Measure.ae_ne (volume : Measure ℝ) (1-x)] with t ht
  unfold tile
  dsimp only
  split_ifs with e
  · have hi : (i.val:ℝ) + 1 = N := by exact_mod_cast e
    have he : -1 + (i.val:ℝ)*h+h = 1 := by rw [← hi] at nh; linarith
    rw [he, mem_Icc]
    exact and_congr_right fun _ => ⟨fun u => lt_of_le_of_ne u (by intro eq; apply ht; linarith), le_of_lt⟩
  · exact Iff.rfl

def piece {N : ℕ} (h x : ℝ) (i j : Fin N) (A B : ℝ) (t : ℝ) : ℝ :=
  (tile h i).indicator (fun _ => A) t * (tile h j).indicator (fun _ => B) (t+x)

lemma evalPiece {N : ℕ} {h : ℝ} (hp : 0 < h) (nh : (N:ℝ)*h = 2)
    (x : ℝ) (i j : Fin N) (A B : ℝ) :
    IntegrableOn (piece h x i j A B) (Icc (-1:ℝ) 1) ∧
    (∫ t in Icc (-1:ℝ) 1, piece h x i j A B t) =
      tent h ((((j.val:ℤ) - (i.val:ℤ) : ℤ) : ℝ)*h-x) * (A*B) := by
  let a := -1+(i.val:ℝ)*h
  let b := -1+(j.val:ℝ)*h
  let S := Ico (max a (b-x)) (min (a+h) (b+h-x))
  have lo : -1 ≤ a := by dsimp [a]; exact le_add_of_nonneg_right (by positivity)
  have hi : a+h ≤ 1 := by
    have hv : (i.val:ℝ)+1 ≤ N := by exact_mod_cast (show i.val+1 ≤ N by omega)
    have := mul_le_mul_of_nonneg_right hv hp.le
    dsimp [a]
    linarith
  have sub : S ⊆ Icc (-1:ℝ) 1 := by
    intro t ht
    exact ⟨le_trans lo (le_trans (le_max_left _ _) ht.1),
      le_trans (le_trans ht.2.le (min_le_left _ _)) hi⟩
  have eq : piece h x i j A B =ᵐ[volume.restrict (Icc (-1:ℝ) 1)]
      S.indicator (fun _ => A*B) := by
    apply ae_restrict_of_ae
    filter_upwards [tile_ae h nh i 0, tile_ae h nh j x] with t hi' hj'
    rw [add_zero] at hi'
    have mem : t ∈ S ↔ t ∈ tile h i ∧ t+x ∈ tile h j := by
      rw [hi', hj']
      simp only [S, mem_Ico, max_le_iff, lt_min_iff, sub_le_iff_le_add, lt_sub_iff_add_lt]
      exact ⟨fun z => ⟨⟨z.1.1,z.2.1⟩,⟨z.1.2,z.2.2⟩⟩,
        fun z => ⟨⟨z.1.1,z.2.1⟩,⟨z.1.2,z.2.2⟩⟩⟩
    by_cases u : t ∈ tile h i <;> by_cases v : t+x ∈ tile h j <;>
      simp [piece, indicator, mem, u, v]
  have ms : MeasurableSet S := measurableSet_Ico
  constructor
  · have hc : IntegrableOn (fun _ : ℝ => A*B) (Icc (-1:ℝ) 1) volume :=
      integrableOn_const (measure_Icc_lt_top.ne)
    exact (hc.indicator ms).congr eq.symm
  · rw [integral_congr_ae eq, setIntegral_indicator ms, inter_eq_self_of_subset_right sub,
        setIntegral_const, smul_eq_mul]
    unfold S
    rw [Real.volume_real_Ico, length_eq]
    have v : b-a-x = ((((j.val:ℤ) - (i.val:ℤ) : ℤ) : ℝ)*h-x) := by
      dsimp [a,b]; push_cast; ring
    rw [v]

def total {N : ℕ} (h : ℝ) (A B : Fin N → ℝ) (x : ℝ) : ℝ :=
  ∑ i : Fin N, ∑ j : Fin N,
    tent h ((((j.val:ℤ)-(i.val:ℤ) : ℤ) : ℝ)*h-x) * (A i * B j)

lemma expand {N : ℕ} {h : ℝ} (hp : 0 < h) (nh : (N:ℝ)*h = 2)
    (A B : Fin N → ℝ) (x : ℝ) :
    (∫ t in Icc (-1:ℝ) 1,
      (∑ i, (tile h i).indicator (fun _ => A i) t) *
      (∑ j, (tile h j).indicator (fun _ => B j) (t+x))) = total h A B x := by
  let U := Icc (-1:ℝ) 1
  let P := fun (i j : Fin N) => piece h x i j (A i) (B j)
  have hpij (i j : Fin N) : Integrable (P i j) (volume.restrict U) :=
    (evalPiece hp nh x i j (A i) (B j)).1
  have hpi (i : Fin N) : Integrable (fun t => ∑ j, P i j t) (volume.restrict U) :=
    integrable_finsetSum _ (fun j _ => hpij i j)
  simp only [Finset.sum_mul]
  simp only [Finset.mul_sum]
  change (∫ t in U, ∑ i, ∑ j, P i j t) = _
  rw [integral_finsetSum _ (fun i _ => hpi i)]
  unfold total
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ => hpij i j)]
  exact Finset.sum_congr rfl fun j _ => (evalPiece hp nh x i j (A i) (B j)).2

lemma atNode {h : ℝ} (hp : 0 < h) (d k : ℤ) :
    tent h ((d:ℝ)*h - (k:ℝ)*h) = if d = k then h else 0 := by
  unfold tent
  split_ifs with e
  · simp [e, max_eq_left hp.le]
  apply max_eq_right
  rcases lt_or_gt_of_ne e with hd|hd
  · have he : (d:ℝ)+1 ≤ k := by exact_mod_cast (show d+1 ≤ k by omega)
    have := mul_le_mul_of_nonneg_right he hp.le
    linarith [neg_le_abs ((d:ℝ)*h - (k:ℝ)*h)]
  · have he : (k:ℝ)+1 ≤ d := by exact_mod_cast (show k+1 ≤ d by omega)
    have := mul_le_mul_of_nonneg_right he hp.le
    linarith [le_abs_self ((d:ℝ)*h - (k:ℝ)*h)]

end Grid
open Grid

theorem erdos_1b_grid_value
    (N D : ℕ) (hN : 0 < N) (hD : 0 < D)
    (q : Fin N → ℕ) (hq : ∀ i, q i ≤ D)
    (hmass : 2 * ∑ i, q i = N * D) :
    let h : ℝ := 2 / (N : ℝ)
    let cell : Fin N → Set ℝ := fun i =>
      let a := -1 + (i.val : ℝ) * h
      if i.val + 1 = N then Set.Icc a 1 else Set.Ico a (a + h)
    let f : ℝ → ℝ := fun t =>
      ∑ i, (cell i).indicator (fun _ => (q i : ℝ) / D) t
    let g : ℝ → ℝ := fun t =>
      ∑ i, (cell i).indicator (fun _ => 1 - (q i : ℝ) / D) t
    let H : ℝ → ℝ := fun x =>
      ∫ t in Set.Icc (-1 : ℝ) 1, f t * g (t + x)
    let b : ℤ → ℕ := fun j =>
      ∑ r : Fin N, if (r.val : ℤ) = j then D - q r else 0
    let T : ℤ → ℕ := fun k =>
      ∑ i : Fin N, q i * b ((i.val : ℤ) + k)
    ∀ k : ℤ, -(N : ℤ) < k → k < (N : ℤ) →
      H ((k : ℝ) * h) = 2 * (T k : ℝ) / ((N : ℝ) * (D : ℝ)^2)
  := by
  intro h cell f g H
  let A : Fin N → ℝ := fun i => (q i : ℝ) / D
  let B : Fin N → ℝ := fun i => 1 - (q i : ℝ) / D
  have npos : (0:ℝ) < N := by exact_mod_cast hN
  have dpos : (0:ℝ) < D := by exact_mod_cast hD
  have hp : 0 < h := by unfold h; positivity
  have nh : (N:ℝ)*h = 2 := by unfold h; field_simp
  have hx (x : ℝ) : H x = total h A B x := expand hp nh A B x
  intro b T k _ _
  rw [hx]
  have scale : 2 * (T k : ℝ) / ((N:ℝ) * (D:ℝ)^2) =
      ∑ i : Fin N, ∑ j : Fin N,
        (2 / ((N:ℝ) * (D:ℝ)^2)) *
        ((q i : ℝ) * (if (j.val:ℤ) = (i.val:ℤ)+k then (D:ℝ)-(q j:ℝ) else 0)) := by
    rw [show 2 * (T k : ℝ) / ((N:ℝ) * (D:ℝ)^2) =
      (2 / ((N:ℝ) * (D:ℝ)^2)) * (T k : ℝ) by ring]
    unfold T b
    simp only [Nat.cast_sum, Nat.cast_mul, Nat.cast_ite, Nat.cast_zero, Nat.cast_sub (hq _),
      Finset.mul_sum]
  rw [scale]
  unfold total
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [atNode hp]
  dsimp [A, B]
  by_cases hj : (j.val:ℤ) = (i.val:ℤ)+k
  · rw [ite_eq_left (by omega : (j.val:ℤ)-(i.val:ℤ) = k), ite_eq_left hj]
    unfold h
    field_simp
  · rw [ite_eq_right (by omega : (j.val:ℤ)-(i.val:ℤ) ≠ k), ite_eq_right hj]
    ring


theorem erdos_1b_grid_max
    (N D : ℕ) (hN : 0 < N) (hD : 0 < D)
    (q : Fin N → ℕ) (hq : ∀ i, q i ≤ D)
    (hmass : 2 * ∑ i, q i = N * D) :
    let h : ℝ := 2 / (N : ℝ)
    let cell : Fin N → Set ℝ := fun i =>
      let a := -1 + (i.val : ℝ) * h
      if i.val + 1 = N then Set.Icc a 1 else Set.Ico a (a + h)
    let f : ℝ → ℝ := fun t =>
      ∑ i, (cell i).indicator (fun _ => (q i : ℝ) / D) t
    let g : ℝ → ℝ := fun t =>
      ∑ i, (cell i).indicator (fun _ => 1 - (q i : ℝ) / D) t
    let H : ℝ → ℝ := fun x =>
      ∫ t in Set.Icc (-1 : ℝ) 1, f t * g (t + x)
    ∃ k : ℤ, -(N : ℤ) < k ∧ k < (N : ℤ) ∧
      ∀ x ∈ Set.Icc (-2 : ℝ) 2, H x ≤ H ((k : ℝ) * h)
  := by
  intro h cell f g H
  let A : Fin N → ℝ := fun i => (q i : ℝ) / D
  let B : Fin N → ℝ := fun i => 1 - (q i : ℝ) / D
  have npos : (0:ℝ) < N := by exact_mod_cast hN
  have dpos : (0:ℝ) < D := by exact_mod_cast hD
  have hp : 0 < h := by unfold h; positivity
  have nh : (N:ℝ)*h = 2 := by unfold h; field_simp
  have hx (x : ℝ) : H x = total h A B x := expand hp nh A B x
  let S := Finset.Ioo (-(N:ℤ)) (N:ℤ)
  have sne : S.Nonempty := ⟨0, Finset.mem_Ioo.mpr (by omega)⟩
  obtain ⟨best, ok, optimal⟩ := Finset.exists_max_image S (fun k : ℤ => H ((k:ℝ)*h)) sne
  obtain ⟨l,r⟩ := Finset.mem_Ioo.mp ok
  refine ⟨best,l,r,?_⟩
  have nonneg : 0 ≤ H ((best:ℝ)*h) := by
    rw [hx]; unfold total
    refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
    have bi : 0 ≤ B j := sub_nonneg.mpr ((div_le_one dpos).mpr (by exact_mod_cast hq j))
    exact mul_nonneg (le_max_right _ _) (mul_nonneg (div_nonneg (Nat.cast_nonneg _) dpos.le) bi)
  have upper (k : ℤ) : H ((k:ℝ)*h) ≤ H ((best:ℝ)*h) := by
    by_cases hk : k ∈ S
    · exact optimal k hk
    have z : H ((k:ℝ)*h) = 0 := by
      rw [hx]; unfold total
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
      have ne : (j.val:ℤ)-(i.val:ℤ) ≠ k := by
        intro eq
        exact hk (Finset.mem_Ioo.mpr (by omega))
      rw [atNode hp, ite_eq_right ne, zero_mul]
    exact z.le.trans nonneg
  intro x _
  let k : ℤ := ⌊x/h⌋
  let u := x/h - (k:ℝ)
  have hu : 0 ≤ u := sub_nonneg.mpr (Int.floor_le _)
  have hv : u ≤ 1 := by
    have hf : x/h < (k:ℝ)+1 := Int.lt_floor_add_one _
    dsimp [u]; linarith
  have ex : x = (k:ℝ)*h + u*h := by
    dsimp [u]; field_simp; ring
  have interp (d : ℤ) :
      tent h ((d:ℝ)*h-x) =
        (1-u)*tent h ((d:ℝ)*h - (k:ℝ)*h) +
        u*tent h ((d:ℝ)*h - ((k+1:ℤ):ℝ)*h) := by
    rw [atNode hp, atNode hp]
    unfold tent
    have up := mul_le_mul_of_nonneg_right hv hp.le
    have low := mul_nonneg hu hp.le
    by_cases e : d = k
    · subst d
      rw [ite_eq_left rfl, ite_eq_right (by omega : k ≠ k+1)]
      rw [abs_of_nonpos (by linarith : (k:ℝ)*h-x ≤ 0), max_eq_left (by linarith)]
      linarith
    by_cases f' : d = k+1
    · subst d
      rw [ite_eq_right e, ite_eq_left rfl]
      push_cast
      rw [abs_of_nonneg (by linarith : 0 ≤ ((k:ℝ)+1)*h-x), max_eq_left (by linarith)]
      linarith
    rw [ite_eq_right e, ite_eq_right f', mul_zero, mul_zero, add_zero]
    apply max_eq_right
    by_cases ord : d < k
    · have a : (d:ℝ)+1 ≤ k := by exact_mod_cast (show d+1 ≤ k by omega)
      have := mul_le_mul_of_nonneg_right a hp.le
      linarith [neg_le_abs ((d:ℝ)*h-x)]
    · have a : (k:ℝ)+2 ≤ d := by exact_mod_cast (show k+2 ≤ d by omega)
      have := mul_le_mul_of_nonneg_right a hp.le
      linarith [le_abs_self ((d:ℝ)*h-x)]
  calc
    H x = (1-u)*H ((k:ℝ)*h) + u*H (((k+1:ℤ):ℝ)*h) := by
      simp only [hx, total, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [interp]
      ring
    _ ≤ (1-u)*H ((best:ℝ)*h) + u*H ((best:ℝ)*h) :=
      add_le_add (mul_le_mul_of_nonneg_left (upper k) (sub_nonneg.mpr hv))
        (mul_le_mul_of_nonneg_left (upper (k+1)) hu)
    _ = _ := by ring


theorem erdos_1b_registry_upper
    (f g : ℝ → ℝ) :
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

    admissible f g →
      IsGreatest bounds C ∧
      C ≤ sSup (H f g '' X) ∧
      ∀ M : ℝ,
        IsGreatest (H f g '' X) M →
        C ≤ M
  := by
  intro I X admissible H bounds C ok
  have zero : (0 : ℝ) ∈ bounds := by
    intro u v huv
    have limits (t : ℝ) : 0 ≤ u t ∧ u t ≤ 1 ∧ 0 ≤ v t ∧ v t ≤ 1 := by
      by_cases ht : t ∈ I
      · obtain ⟨a,b,c,d,_⟩ := huv.1 t ht
        exact ⟨a,b,c,d⟩
      · obtain ⟨a,b⟩ := huv.2.1 t ht
        simp [a,b]
    have pos (t x : ℝ) : 0 ≤ u t * v (t+x) :=
      mul_nonneg (limits t).1 (limits (t+x)).2.2.1
    have bound : BddAbove (H u v '' X) := by
      refine ⟨∫ _t in I, (1 : ℝ), ?_⟩
      rintro y ⟨x, _, rfl⟩
      apply setIntegral_mono_of_nonneg (fun t _ => pos t x)
      · intro t _
        calc
          u t * v (t+x) ≤ 1 * v (t+x) :=
            mul_le_mul_of_nonneg_right (limits t).2.1 (limits (t+x)).2.2.1
          _ ≤ 1 := by rw [one_mul]; exact (limits (t+x)).2.2.2
      · exact integrableOn_const (measure_Icc_lt_top.ne)
    have atZero : 0 ≤ H u v 0 := integral_nonneg (fun t => pos t 0)
    exact atZero.trans (le_csSup bound ⟨0, by norm_num [X], rfl⟩)
  have least (u v : ℝ → ℝ) (h : admissible u v) : C ≤ sSup (H u v '' X) :=
    csSup_le ⟨0, zero⟩ (fun _ hb => hb u v h)
  have bb : BddAbove bounds := ⟨sSup (H f g '' X), fun _ hb => hb f g ok⟩
  refine ⟨⟨least, fun _ hb => le_csSup bb hb⟩, least f g ok, ?_⟩
  intro M hM
  exact (least f g ok).trans (csSup_le ⟨M, hM.1⟩ hM.2)


theorem erdos_1b_grid_admissible
    (N D : ℕ) (hN : 0 < N) (hD : 0 < D)
    (q : Fin N → ℕ) (hq : ∀ i, q i ≤ D)
    (hmass : 2 * ∑ i, q i = N * D) :
    let h : ℝ := 2 / (N : ℝ)
    let cell : Fin N → Set ℝ := fun i =>
      let a := -1 + (i.val : ℝ) * h
      if i.val + 1 = N then Set.Icc a 1 else Set.Ico a (a + h)
    let f : ℝ → ℝ := fun t =>
      ∑ i, (cell i).indicator (fun _ => (q i : ℝ) / D) t
    let g : ℝ → ℝ := fun t =>
      ∑ i, (cell i).indicator (fun _ => 1 - (q i : ℝ) / D) t
    let I := Set.Icc (-1 : ℝ) 1
    let admissible : (ℝ → ℝ) → (ℝ → ℝ) → Prop :=
      fun u v =>
        (∀ t ∈ I,
          0 ≤ u t ∧ u t ≤ 1 ∧
          0 ≤ v t ∧ v t ≤ 1 ∧
          u t + v t = 1) ∧
        (∀ t ∉ I, u t = 0 ∧ v t = 0) ∧
        (∫ t : ℝ, u t) = 1
    admissible f g
  := by
  classical
  intro h cell f g I admissible
  have npos : (0:ℝ) < N := by exact_mod_cast hN
  have dpos : (0:ℝ) < D := by exact_mod_cast hD
  have hp : 0 < h := by unfold h; positivity
  have nh : (N:ℝ)*h = 2 := by unfold h; field_simp
  let a (i : Fin N) := -1 + (i.val:ℝ)*h
  have last (i : Fin N) (hi : i.val + 1 = N) : a i + h = 1 := by
    have e : (i.val:ℝ) + 1 = N := by exact_mod_cast hi
    rw [← e] at nh
    unfold a
    linarith
  have encl (i : Fin N) : cell i ⊆ I := by
    have hv : (i.val:ℝ) + 1 ≤ N := by exact_mod_cast (show i.val+1 ≤ N by omega)
    have lo : -1 ≤ a i := le_add_of_nonneg_right (by positivity)
    have hi : a i + h ≤ 1 := by
      have := mul_le_mul_of_nonneg_right hv hp.le
      unfold a
      linarith
    intro t ht
    change t ∈ (if i.val + 1 = N then Icc (a i) 1 else Ico (a i) (a i + h)) at ht
    split_ifs at ht
    · exact ⟨lo.trans ht.1, ht.2⟩
    · exact ⟨lo.trans ht.1, ht.2.le.trans hi⟩
  have cover (t : ℝ) (ht : t ∈ I) : ∃ i, t ∈ cell i := by
    let good := Finset.univ.filter (fun i : Fin N => a i ≤ t)
    have ne : good.Nonempty := by
      refine ⟨⟨0,hN⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      simpa [a] using (show -1 ≤ t from ht.1)
    let i := good.max' ne
    have lo : a i ≤ t := (Finset.mem_filter.mp (good.max'_mem ne)).2
    refine ⟨i, ?_⟩
    change t ∈ (if i.val + 1 = N then Icc (a i) 1 else Ico (a i) (a i + h))
    split_ifs with e
    · exact ⟨lo,ht.2⟩
    · refine ⟨lo, lt_of_not_ge ?_⟩
      intro bad
      let j : Fin N := ⟨i.val+1, by omega⟩
      have next : a j = a i + h := by dsimp [a,j]; push_cast; ring
      have mem : j ∈ good :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ j, next.trans_le bad⟩
      have le : j ≤ i := Finset.le_max' good j mem
      exact (Nat.not_succ_le_self i.val) le
  have sep (i j : Fin N) (hij : i.val < j.val)
      (t : ℝ) (hi : t ∈ cell i) (hj : t ∈ cell j) : False := by
    have e : i.val + 1 ≠ N := by omega
    have u : t < a i + h := by
      change t ∈ (if i.val + 1 = N then Icc (a i) 1 else Ico (a i) (a i + h)) at hi
      rw [ite_eq_right e] at hi
      exact hi.2
    have v : a j ≤ t := by
      change t ∈ (if j.val + 1 = N then Icc (a j) 1 else Ico (a j) (a j + h)) at hj
      split_ifs at hj <;> exact hj.1
    have ij : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val from hij)
    have := mul_le_mul_of_nonneg_right ij hp.le
    unfold a at u v
    linarith
  have meas (i : Fin N) : MeasurableSet (cell i) := by
    unfold cell
    dsimp only
    split_ifs
    · exact measurableSet_Icc
    · exact measurableSet_Ico
  have len (i : Fin N) : volume.real (cell i) = h := by
    change volume.real (if i.val + 1 = N then Icc (a i) 1 else Ico (a i) (a i + h)) = h
    split_ifs with e
    · rw [Real.volume_real_Icc, show 1 - a i = h by linarith [last i e], max_eq_left hp.le]
    · rw [Real.volume_real_Ico, add_sub_cancel_left, max_eq_left hp.le]
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨i, hi⟩ := cover t ht
    have off (j : Fin N) (hne : j ≠ i) : t ∉ cell j := by
      intro hj
      rcases lt_or_gt_of_ne hne with lt|gt
      · exact sep j i lt t hj hi
      · exact sep i j gt t hi hj
    have point (b : Fin N → ℝ) :
        (∑ j, (cell j).indicator (fun _ => b j) t) = b i := by
      rw [Finset.sum_eq_single i]
      · exact indicator_of_mem hi _
      · exact fun j _ hj => indicator_of_notMem (off j hj) _
      · simp
    have bound : (q i : ℝ) / D ≤ 1 := (div_le_one dpos).mpr (by exact_mod_cast hq i)
    have nn : 0 ≤ (q i : ℝ) / D := by positivity
    unfold f g
    rw [point (fun j => (q j : ℝ) / D), point (fun j => 1 - (q j : ℝ) / D)]
    exact ⟨nn,bound,sub_nonneg.mpr bound,by linarith,by ring⟩
  · intro t ht
    have off (i : Fin N) : t ∉ cell i := fun hi => ht (encl i hi)
    constructor
    · exact Finset.sum_eq_zero fun i _ => indicator_of_notMem (off i) _
    · exact Finset.sum_eq_zero fun i _ => indicator_of_notMem (off i) _
  · have int (i : Fin N) : Integrable ((cell i).indicator (fun _ => (q i : ℝ) / D)) volume :=
      (integrable_indicator_iff (meas i)).mpr
        (integrableOn_const (ne_of_lt (lt_of_le_of_lt (measure_mono (encl i)) measure_Icc_lt_top)))
    unfold f
    rw [integral_finsetSum _ (fun i _ => int i)]
    calc
      _ = ∑ i : Fin N, h * ((q i : ℝ) / D) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [integral_indicator (meas i), setIntegral_const, smul_eq_mul, len i]
      _ = 1 := by
        have mass : 2 * (∑ i, (q i : ℝ)) = (N:ℝ) * D := by exact_mod_cast hmass
        rw [← Finset.mul_sum, ← Finset.sum_div]
        unfold h
        field_simp
        linarith

theorem registry_grid_application
    (N D : ℕ) (hN : 0 < N) (hD : 0 < D)
    (q : Fin N → ℕ) (hq : ∀ i, q i ≤ D)
    (hmass : 2 * ∑ i, q i = N * D) :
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

    let b : ℤ → ℕ := fun j =>
      ∑ r : Fin N, if (r.val : ℤ) = j then D - q r else 0
    let T : ℤ → ℕ := fun k =>
      ∑ i : Fin N, q i * b ((i.val : ℤ) + k)
    admissible f g ∧ IsGreatest bounds C ∧
    (∀ j : ℤ, -(N : ℤ) < j → j < (N : ℤ) →
      H f g ((j : ℝ) * h) = 2 * (T j : ℝ) / ((N : ℝ) * (D : ℝ)^2)) ∧
    ∃ k : ℤ, -(N : ℤ) < k ∧ k < (N : ℤ) ∧
      IsGreatest (H f g '' X) (2 * (T k : ℝ) / ((N : ℝ) * (D : ℝ)^2)) ∧
      C ≤ 2 * (T k : ℝ) / ((N : ℝ) * (D : ℝ)^2) := by
  intro h cell f g I X admissible H bounds C b T
  have ok : admissible f g := erdos_1b_grid_admissible N D hN hD q hq hmass
  have reg := erdos_1b_registry_upper f g ok
  have val := erdos_1b_grid_value N D hN hD q hq hmass
  obtain ⟨k,lo,hi,mx⟩ := erdos_1b_grid_max N D hN hD q hq hmass
  have hp : 0 < h := by unfold h; positivity
  have nh : (N:ℝ) * h = 2 := by
    have npos : (0:ℝ) < N := by exact_mod_cast hN
    unfold h
    field_simp
  have inside : (k : ℝ) * h ∈ X := by
    have l : -(N : ℝ) < k := by exact_mod_cast lo
    have r : (k : ℝ) < N := by exact_mod_cast hi
    exact ⟨by linarith [mul_lt_mul_of_pos_right l hp],
           by linarith [mul_lt_mul_of_pos_right r hp]⟩
  have peak : IsGreatest (H f g '' X) (H f g ((k:ℝ)*h)) := by
    refine ⟨⟨_,inside,rfl⟩, ?_⟩
    rintro _ ⟨x,hx,rfl⟩
    exact mx x hx
  refine ⟨ok, reg.1, val, k, lo, hi, ?_⟩
  have eq : H f g ((k:ℝ)*h) = 2 * (T k : ℝ) / ((N : ℝ) * (D : ℝ)^2) := val k lo hi
  rw [← eq]
  exact ⟨peak, reg.2.2 _ peak⟩
