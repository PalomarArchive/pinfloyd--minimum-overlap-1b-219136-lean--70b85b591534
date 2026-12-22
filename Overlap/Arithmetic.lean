module

public import Erdos36UpperBound.DirectConvZip

@[expose] public section

/-
Portions Copyright 2026 J. P. Samar. Apache-2.0. License in the root LICENSE.
Modified for the 219136-cell construction. DirectConv.lean (57b2c92af632a1754383cea0808d40269a74fb44)
lines 309-344 and 475-520 are adapted below. The input polynomials are
now given by the published rows. The selected coefficient remains an equality.
-/

namespace Complete
open Erdos36UpperBound Erdos36UB
set_option maxHeartbeats 4000000

def revQ {n : Nat} (d : Nat) (q : Fin n → Nat) (j : Fin n) : Nat :=
  d - q ⟨n - 1 - j.val, by omega⟩

theorem coefficient (N D B : Nat) (hB_pos : 0 < B) (hno_carry : N * (D*D) < B)
    (q : Fin N → Nat) (hq_le : ∀ i, q i ≤ D) (P Q : Nat)
    (hP_eq : P = ∑ i : Fin N, q i * B ^ i.val)
    (hQ_eq : Q = ∑ j : Fin N, revQ D q j * B ^ j.val)
    (k : ℤ) (hk : -(N:ℤ) < k ∧ k < (N:ℤ)) :
    discreteOverlap N D q k = limb B (P*Q) (((N:ℤ) - 1 - k).toNat) := by
  let qrev : Fin N → Nat := fun j => D - q ⟨N - 1 - j.val, by omega⟩
  change Q = ∑ j : Fin N, qrev j * B ^ j.val at hQ_eq
  let t := ((N - 1 : ℤ) - k).toNat
  have ht_lt : t < 2 * N := by omega
  have ht_eq : (t : ℤ) = (N - 1 : ℤ) - k := by omega
  let c : Nat → Nat := fun s =>
    ∑ i : Fin N, ∑ j : Fin N, if i.val + j.val = s then q i * qrev j else 0
  have hc_lt : ∀ s < 2 * N, c s < B := by
    intro s _
    have hbound : c s ≤ N * (D * D) := by
      have hrow : ∀ i : Fin N, (∑ j : Fin N, if i.val + j.val = s then q i * qrev j else 0) ≤ D * D := by
        intro i
        by_cases hs : i.val ≤ s ∧ s - i.val < N
        · let j0 : Fin N := ⟨s - i.val, hs.2⟩
          rw [Finset.sum_eq_single j0]
          · simp only [j0, Nat.add_sub_of_le hs.1, ↓reduceIte]
            exact Nat.mul_le_mul (hq_le i) (Nat.sub_le D _)
          · intro j _ hne
            have : i.val + j.val ≠ s := by
              intro heq; apply hne; ext; dsimp only [j0]; omega
            simp [this]
          · intro h; exact absurd (Finset.mem_univ j0) h
        · have : ∀ j : Fin N, i.val + j.val ≠ s := by intro j heq; exact hs ⟨by omega, by omega⟩
          simp [this]
      calc c s ≤ ∑ _i : Fin N, (D * D) := Finset.sum_le_sum (fun i _ => hrow i)
        _ = N * (D * D) := by simp
    exact Nat.lt_of_le_of_lt hbound hno_carry
  have hPQ_sum : P * Q = ∑ s ∈ Finset.range (2 * N), c s * B ^ s := by
    rw [hP_eq, hQ_eq, poly_mul_eq_conv_sum]
  have hct_eq : c t = limb B (P * Q) t := by
    rw [hPQ_sum, limb_sum_eq B (2 * N) hB_pos c hc_lt t ht_lt]
  have hdisc_eq : discreteOverlap N D q k = c t := by
    unfold discreteOverlap
    apply Finset.sum_congr rfl; intro i _
    refine Finset.sum_bij (fun j _ => ⟨N - 1 - j.val, by omega⟩) ?_ ?_ ?_ ?_
    · intro j _; exact Finset.mem_univ _
    · intro j1 _ j2 _ heq
      have hval : N - 1 - j1.val = N - 1 - j2.val := congrArg Fin.val heq
      ext; omega
    · intro j _
      exact ⟨⟨N - 1 - j.val, by omega⟩, Finset.mem_univ _, by ext; simp; omega⟩
    · intro j _
      have hcond : ((j.val : ℤ) - (i.val : ℤ) = k) ↔ (i.val + (N - 1 - j.val) = t) := by omega
      have hqrev_val : qrev ⟨N - 1 - j.val, by omega⟩ = D - q j := by
        simp only [qrev]; congr 2; ext; simp; omega
      rw [hqrev_val]
      by_cases h1 : (j.val : ℤ) - (i.val : ℤ) = k
      · have h2 : i.val + (N - 1 - j.val) = t := hcond.mp h1
        simp only [h1, h2, ↓reduceIte]
      · have h2 : ¬ (i.val + (N - 1 - j.val) = t) := fun h => h1 (hcond.mpr h)
        simp only [h1, h2, ↓reduceIte]
  exact hdisc_eq.trans hct_eq

theorem outputLimb (b d R : Nat) (hR : 0 < R)
    (As Bs : List Nat) (hAs_len : As.length = R) (hBs_len : Bs.length = R)
    (cap : Nat)
    (hslices : ∀ t < 2*R, checkTree (sliceBlock (2 ^ (b * 2 ^ d)) As Bs t) b cap d = true) :
    let X := 2 ^ (b * 2 ^ d)
    let Z := polyEval X As * polyEval X Bs
    (∀ t, limb (2^b) Z t ≤ cap) ∧
    ∀ r < 2*R, ∀ k < 2^d, limb (2^b) Z (r * 2^d + k) = limb (2^b) (sliceBlock X As Bs r) k := by
  intro X Z
  let B := 2 ^ b
  let M := 2 ^ d
  have hB_pos : 0 < B := Nat.pow_pos (by omega)
  have hX_eq : B ^ M = X := by
    show (2 ^ b) ^ (2 ^ d) = 2 ^ (b * 2 ^ d); rw [← Nat.pow_mul]
  have hlimb_poly : ∀ (cs : List Nat), (∀ c ∈ cs, c < X) →
      ∀ (r k : Nat) (hr : r < cs.length) (hk : k < M),
        limb B (polyEval X cs) (r * M + k) = limb B (cs[r]'hr) k := by
    intro cs hcs
    induction cs with
    | nil => intro r k hr; simp at hr
    | cons c rest ih =>
      intro r k hr hk
      have hc_lt : c < X := hcs c (List.mem_cons_self ..)
      have hrest_lt : ∀ x ∈ rest, x < X := fun x hx => hcs x (List.mem_cons_of_mem c hx)
      cases r with
      | zero =>
        simp only [Nat.zero_mul, Nat.zero_add, polyEval, List.getElem_cons_zero, limb]
        have hbk_le : b * (k + 1) ≤ b * M := Nat.mul_le_mul_left b hk
        let q' := B * 2 ^ (b * M - b * (k + 1))
        have hX_split : X = B ^ k * q' := by
          show 2 ^ (b * M) = (2 ^ b) ^ k * (2 ^ b * 2 ^ (b * M - b * (k + 1)))
          rw [← Nat.pow_mul, ← Nat.pow_add, ← Nat.pow_add]; congr 1
          have hms : b * (k + 1) = b * k + b := Nat.mul_succ b k; omega
        let Rest := polyEval X rest
        have hdiv : (c + X * Rest) / B ^ k = c / B ^ k + q' * Rest := by
          rw [hX_split, Nat.mul_assoc, Nat.add_mul_div_left _ _ (Nat.pow_pos hB_pos)]
        change (c + X * Rest) / B ^ k % B = c / B ^ k % B
        rw [hdiv]
        have hq_div : B ∣ q' := ⟨2 ^ (b * M - b * (k + 1)), rfl⟩
        rcases hq_div with ⟨t, ht⟩
        rw [ht, Nat.mul_assoc, Nat.add_mul_mod_self_left]
      | succ r =>
        simp only [polyEval, List.getElem_cons_succ]
        have hidx : (r + 1) * M + k = M + (r * M + k) := by rw [Nat.succ_mul]; omega
        rw [hidx]
        simp only [limb]
        rw [Nat.pow_add, ← Nat.div_div_eq_div_mul, hX_eq,
            Nat.add_mul_div_left _ _ (Nat.pow_pos (by omega)),
            Nat.div_eq_of_lt hc_lt, Nat.zero_add]
        exact ih hrest_lt r k (by simpa using hr) hk
  let slices := List.ofFn (fun u : Fin (2*R) => sliceBlock X As Bs u.val)
  have hss : ∀ s ∈ slices, checkTree s b cap d = true := by
    intro s hs
    obtain ⟨t,rfl⟩ := List.mem_ofFn.mp hs
    exact hslices t.val t.isLt
  have he : Z = polyEval X slices :=
    (polyEval_sliceBlocks X R hR As Bs hAs_len hBs_len).symm
  rw [he]
  constructor
  · exact checkAllBlocks_sound b cap d slices hss
  · intro r hr k hk
    have hlt : ∀ s ∈ slices, s < X := fun s h => (checkTree_sound b cap d s (hss s h)).1
    have hr' : r < slices.length := by simpa only [slices, List.length_ofFn] using hr
    rw [hlimb_poly slices hlt r k hr' hk]
    simp only [slices, List.getElem_ofFn, B]

-- The sum as stated by erdos_1b_grid_value.
def total {N : Nat} (D : Nat) (q : Fin N → Nat) (k : ℤ) : Nat :=
  ∑ i : Fin N, q i * ∑ j : Fin N, if (j.val : ℤ) = (i.val : ℤ) + k then D - q j else 0

theorem total_eq (N D : Nat) (q : Fin N → Nat) (k : ℤ) :
    total D q k = discreteOverlap N D q k := by
  unfold total discreteOverlap
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  by_cases he : (j.val : ℤ) - (i.val : ℤ) = k
  · rw [ite_eq_left he, ite_eq_left (show (j.val : ℤ) = (i.val : ℤ) + k by omega)]
  · rw [ite_eq_right he, ite_eq_right (show (j.val : ℤ) ≠ (i.val : ℤ) + k by omega), Nat.mul_zero]
end Complete
