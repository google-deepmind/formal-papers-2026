/-
Copyright 2026 Caius Folkerts.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Caius Folkerts, The Heine–Shephard problem.
   Zenodo v2, 25 December 2026. https://doi.org/10.5281/zenodo.25635213
   CC BY 4.0, without warranties. https://creativecommons.org/licenses/by/4.0/
   Adapted from the author's Lean project at caiusdfolkerts/research,
   4b455f80df437627864bbf3b44ccd44e03a92de8. See README.md for changes and credit.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Order.Fin.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

namespace Papers.HeineShephard

/-! # Ordered Gram data and weighted states

We use the two chains of §3.1, with the upper chain already reversed and
complemented. A state carries **half** the slope gap. Consequently no
normalization of total weight is needed in the intermediate representation.
The final conversion normalizes the weights and rescales the states together.
-/

@[expose] public section Gram
noncomputable section
open Finset
namespace Planar

/-- Real vector with one coordinate for each index. -/
abbrev Vec (n : ℕ) := Fin n → ℝ
/-- Real square matrix on the n labels. -/
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

/-- Number of slots for the two chains in Theorem 3.1. -/
def N (n : ℕ) : ℕ := (n + 1).choose 2 + n - 1

/-- Number of common oriented edge directions in Theorem 3.1. -/
def R (r : ℕ) : ℕ := (r + 2).choose 2

theorem N_add_two {n : ℕ} (hn : 0 < n) : N n + 2 = R n := by
  unfold N R
  rw [Nat.choose_succ_succ (n + 1) 1, Nat.choose_one_right]
  simp only [Nat.succ_eq_add_one, show (1 : ℕ) + 1 = 2 from rfl]
  omega

theorem R_mono : Monotone R := by
  intro i j h
  exact Nat.choose_le_choose 2 (Nat.add_le_add_right h 2)

theorem N_mono : Monotone N := by
  intro i j h
  unfold N
  exact Nat.sub_le_sub_right (Nat.add_le_add
    (Nat.choose_le_choose 2 (Nat.add_le_add_right h 1)) h) 1

theorem N_pos {n : ℕ} (hn : 0 < n) : 0 < N n := by
  exact lt_of_lt_of_le (show 0 < N 1 by decide) (N_mono hn)

/-- The ordered Gram system (3.1)–(3.2), including the row box, normalization,
the two consecutive blocks (possibly empty), and the scalar mean equation. -/
def OrderedGram {n : ℕ} (B : Mat n) : Prop :=
  ∃ split : Fin (N n + 1), ∃ m : Vec n, ∃ h : Vec (N n), ∃ v : Fin (N n) → Vec n,
    ∃ δ : ℝ,
    (∀ i, 0 ≤ m i) ∧ (∀ k, 0 ≤ h k) ∧ -1 ≤ δ ∧ δ ≤ 1 ∧
    (∑ k, h k ^ 2) = 1 ∧
    (∀ k i, -h k * m i ≤ v k i ∧ v k i ≤ h k * m i) ∧
    (∀ k l : Fin (N n), k < l → (k.val < split.val ↔ l.val < split.val) →
      ∀ i, h l * v k i ≤ h k * v l i) ∧
    (∀ i j, 4 * B i j = m i * m j - ∑ k, v k i * v k j) ∧
    (∀ i, (∑ k, h k * v k i) = δ * m i)

variable {n k : ℕ} {B : Mat n}

/-- Twice the symmetric polarization of H_m(z). -/
def H (m z : Vec n) (i j : Fin n) : ℝ :=
  z i * (m j - z j) + z j * (m i - z i)

/-- Unnormalized positive states with a single split. -/
structure States (B : Mat n) (k : ℕ) where
  /-- Coordinatewise upper bound for the states and direction of their weighted mean. -/
  m : Vec n
  /-- State vectors in the width box, ordered within each of the two blocks. -/
  z : Fin k → Vec n
  /-- Strictly positive weights in the mixed-area decomposition. -/
  w : Vec k
  /-- Scalar relating the weighted state sum to the vector of widths. -/
  c : ℝ
  /-- Number of states in the first ordered block. -/
  split : ℕ
  split_le : split ≤ k
  nonneg : ∀ i, 0 ≤ m i
  pos : ∀ u, 0 < w u
  box : ∀ u i, 0 ≤ z u i ∧ z u i ≤ m i
  inc : ∀ u v : Fin k, u < v → (u.val < split ↔ v.val < split) → ∀ i, z u i ≤ z v i
  mean : ∀ i, (∑ u, w u * z u i) = c * m i
  energy : ∀ i j, 2 * B i j = ∑ u, w u * H m (z u) i j

theorem H_symm (m z : Vec n) (i j : Fin n) : H m z i j = H m z j i := add_comm _ _

theorem States.symm (D : States B k) (i j : Fin n) : B i j = B j i := by
  have hi := D.energy i j
  simp_rw [H_symm D.m _ i j] at hi
  linarith [D.energy j i]

theorem States.entry_nonneg (D : States B k) (i j : Fin n) : 0 ≤ B i j := by
  have hs : 0 ≤ 2 * B i j := by
    rw [D.energy]
    exact sum_nonneg fun u _ => mul_nonneg (D.pos u).le (add_nonneg
      (mul_nonneg (D.box u i).1 (sub_nonneg.mpr (D.box u j).2))
      (mul_nonneg (D.box u j).1 (sub_nonneg.mpr (D.box u i).2)))
  linarith

theorem States.exists_width (D : States B k) (hne : B ≠ 0) : ∃ i, 0 < D.m i := by
  by_contra! h
  apply hne
  ext i j
  have hm (i : Fin n) : D.m i = 0 := le_antisymm (h i) (D.nonneg i)
  have hz (u : Fin k) (i : Fin n) : D.z u i = 0 :=
    le_antisymm ((D.box u i).2.trans (h i)) (D.box u i).1
  simpa [H, hm, hz] using D.energy i j

theorem States.exists_slot (D : States B k) (hne : B ≠ 0) : 0 < k := by
  by_contra! h
  have : k = 0 := by omega
  subst k
  apply hne
  ext i j
  simpa using D.energy i j

theorem States.mean_bounds (D : States B k) (hne : B ≠ 0) :
    0 ≤ D.c ∧ D.c ≤ ∑ u, D.w u := by
  obtain ⟨i, hi⟩ := D.exists_width hne
  constructor
  · apply nonneg_of_mul_nonneg_left _ hi
    rw [← D.mean]
    exact sum_nonneg fun u _ => mul_nonneg (D.pos u).le (D.box u i).1
  · apply le_of_mul_le_mul_right _ hi
    rw [← D.mean, Finset.sum_mul]
    exact sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (D.box u i).2 (D.pos u).le

/-- Intersecting a split with an increasing subsequence yields a split. -/
theorem split_subsequence {l k : ℕ} (split : ℕ) (e : Fin l ↪o Fin k) :
    ∃ d ≤ l, ∀ u : Fin l, u.val < d ↔ (e u).val < split := by
  let S := univ.filter (fun u : Fin l => split ≤ (e u).val)
  by_cases hs : S.Nonempty
  · let b := S.min' hs
    have hb : split ≤ (e b).val := (mem_filter.mp (S.min'_mem hs)).2
    refine ⟨b.val, b.isLt.le, fun u => ?_⟩
    constructor
    · intro hu
      by_contra! h
      have := S.min'_le u (mem_filter.mpr ⟨mem_univ _, h⟩)
      exact (not_le_of_gt (show u < b from hu)) this
    · intro h
      exact (show u < b from e.lt_iff_lt.mp (Fin.mk_lt_mk.mpr (lt_of_lt_of_le h hb)))
  · refine ⟨l, le_rfl, fun u => iff_of_true u.isLt ?_⟩
    by_contra! h
    exact hs ⟨u, mem_filter.mpr ⟨mem_univ _, h⟩⟩

/-- Restrict to the strictly positive entries before renumbering the states.
The zero entries of the original Gram system do not constrain the order. -/
theorem states_of_nonnegative (m : Vec n) (z : Fin k → Vec n) (w : Vec k)
    (c : ℝ) (split : ℕ)
    (hm : ∀ i, 0 ≤ m i) (hw : ∀ u, 0 ≤ w u)
    (hbox : ∀ u, 0 < w u → ∀ i, 0 ≤ z u i ∧ z u i ≤ m i)
    (hinc : ∀ u v : Fin k, 0 < w u → 0 < w v → u < v →
      (u.val < split ↔ v.val < split) → ∀ i, z u i ≤ z v i)
    (hmean : ∀ i, (∑ u, w u * z u i) = c * m i)
    (henergy : ∀ i j, 2 * B i j = ∑ u, w u * H m (z u) i j) :
    Nonempty (States B (univ.filter (fun u => 0 < w u)).card) := by
  let S := univ.filter (fun u => 0 < w u)
  let e := S.orderEmbOfFin rfl
  obtain ⟨d, hd, hd'⟩ := split_subsequence split e
  have hp (t : Fin S.card) : 0 < w (e t) :=
    (mem_filter.mp (S.orderEmbOfFin_mem rfl t)).2
  have hsum (f : Fin k → ℝ) : ∑ t, w (e t) * f (e t) = ∑ u, w u * f u := by
    calc
      _ = ∑ u ∈ S, w u * f u := by
        simpa only [e, S.map_orderEmbOfFin_univ rfl, RelEmbedding.coe_toEmbedding] using
          (sum_map univ e.toEmbedding (fun u => w u * f u)).symm
      _ = _ := by
        apply sum_subset (subset_univ _)
        intro u _ hu
        have hw0 : w u = 0 := le_antisymm (not_lt.mp
          (fun h => hu (mem_filter.mpr ⟨mem_univ _, h⟩))) (hw u)
        rw [hw0, zero_mul]
  refine ⟨⟨m, fun t => z (e t), fun t => w (e t), c, d, hd, hm, hp,
    fun t => hbox (e t) (hp t), ?_, ?_, ?_⟩⟩
  · intro t u htu hs i
    exact hinc (e t) (e u) (hp t) (hp u) (e.strictMono htu)
      ((hd' t).symm.trans (hs.trans (hd' u))) i
  · intro i
    exact (hsum (fun u => z u i)).trans (hmean i)
  · intro i j
    exact (henergy i j).trans (hsum (fun u => H m (z u) i j)).symm

/-- The factorisation of Theorem 3.1 with exactly k columns. The positivity of h
makes both orders genuine comparisons of quotients. The split may be 0 or k. -/
def PositiveGram (B : Mat n) (k : ℕ) : Prop :=
  ∃ split : Fin (k + 1), ∃ m : Vec n, ∃ h : Vec k, ∃ v : Fin k → Vec n, ∃ δ : ℝ,
    (∀ i, 0 ≤ m i) ∧ (∀ u, 0 < h u) ∧ -1 ≤ δ ∧ δ ≤ 1 ∧
    (∑ u, h u ^ 2) = 1 ∧
    (∀ u i, -h u * m i ≤ v u i ∧ v u i ≤ h u * m i) ∧
    (∀ u t : Fin k, u < t → (u.val < split.val ↔ t.val < split.val) →
      ∀ i, v u i / h u ≤ v t i / h t) ∧
    (∀ i j, 4 * B i j = m i * m j - ∑ u, v u i * v u j) ∧
    (∀ i, (∑ u, h u * v u i) = δ * m i)

/-- Recover the chains from (3.1) and (3.2). This also works for the padded
semialgebraic system. Columns of weight zero give zero entries by the box condition. -/
private theorem states_of_columns (split : Fin (k + 1)) (m : Vec n)
    (h : Vec k) (v : Fin k → Vec n) (δ : ℝ) (hm : ∀ i, 0 ≤ m i)
    (hh : ∀ u, 0 ≤ h u) (hnorm : (∑ u, h u ^ 2) = 1)
    (hbox : ∀ u i, -h u * m i ≤ v u i ∧ v u i ≤ h u * m i)
    (hord : ∀ u t : Fin k, u < t → (u.val < split.val ↔ t.val < split.val) →
      ∀ i, h t * v u i ≤ h u * v t i)
    (hgram : ∀ i j, 4 * B i j = m i * m j - ∑ u, v u i * v u j)
    (hmean : ∀ i, (∑ u, h u * v u i) = δ * m i) :
    ∃ l ≤ k, Nonempty (States B l) := by
  let z (u : Fin k) (i : Fin n) := (m i + v u i / h u) / 2
  have hz (u : Fin k) (i : Fin n) : h u * z u i = (h u * m i + v u i) / 2 := by
    by_cases hu : h u = 0
    · have hv := hbox u i
      simp only [hu, neg_zero, zero_mul] at hv
      simp [hu, le_antisymm hv.2 hv.1]
    · unfold z
      field_simp
  refine ⟨(univ.filter (fun u => 0 < h u ^ 2)).card,
    (card_filter_le _ _).trans (by simp), ?_⟩
  apply states_of_nonnegative m z (fun u => h u ^ 2) ((1 + δ) / 2) split.val hm
    (fun u => sq_nonneg _)
  · intro u hu i
    have hu' : 0 < h u := (hh u).lt_of_ne (by
      intro he
      simp [← he] at hu)
    constructor
    · apply nonneg_of_mul_nonneg_right _ hu'
      rw [hz]
      linarith [(hbox u i).1]
    · apply le_of_mul_le_mul_left _ hu'
      rw [hz]
      linarith [(hbox u i).2]
  · intro u t hu ht hut hs i
    have hu' : 0 < h u := (hh u).lt_of_ne (by intro he; simp [← he] at hu)
    have ht' : 0 < h t := (hh t).lt_of_ne (by intro he; simp [← he] at ht)
    apply le_of_mul_le_mul_left _ (mul_pos hu' ht')
    calc
      _ = h t * (h u * z u i) := by ring
      _ ≤ h u * (h t * z t i) := by rw [hz, hz]; linarith [hord u t hut hs i]
      _ = _ := by ring
  · intro i
    calc
      _ = ∑ u, (h u ^ 2 * m i + h u * v u i) / 2 := by
        apply sum_congr rfl
        intro u _
        rw [pow_two, mul_assoc, hz]
        ring
      _ = _ := by
        simp_rw [div_eq_mul_inv]
        rw [← sum_mul, sum_add_distrib, ← sum_mul, hnorm, hmean]
        ring
  · intro i j
    calc
      _ = (∑ u, (h u ^ 2 * (m i * m j) - v u i * v u j)) / 2 := by
        rw [sum_sub_distrib, ← sum_mul, hnorm]
        linarith [hgram i j]
      _ = _ := by
        rw [div_eq_mul_inv, sum_mul]
        apply sum_congr rfl
        intro u _
        have h1 : v u i = 2 * h u * z u i - h u * m i := by linarith [hz u i]
        have h2 : v u j = 2 * h u * z u j - h u * m j := by linarith [hz u j]
        rw [h1, h2]
        unfold H
        ring

theorem OrderedGram.states (hg : OrderedGram B) :
    ∃ k ≤ N n, Nonempty (States B k) := by
  obtain ⟨split, m, h, v, δ, hm, hh, _, _, hnorm, hbox, hord, hgram, hmean⟩ := hg
  exact states_of_columns split m h v δ hm hh hnorm hbox hord hgram hmean

theorem PositiveGram.states (hg : PositiveGram B k) :
    ∃ l ≤ k, Nonempty (States B l) := by
  obtain ⟨split, m, h, v, δ, hm, hh, _, _, hnorm, hbox, hord, hgram, hmean⟩ := hg
  refine states_of_columns split m h v δ hm (fun u => (hh u).le) hnorm hbox ?_ hgram hmean
  intro u t hut hs i
  simpa only [mul_comm] using (div_le_div_iff₀ (hh u) (hh t)).mp (hord u t hut hs i)

theorem orderedGram_zero (hn : 0 < n) : OrderedGram (0 : Mat n) := by
  let u : Fin (N n) := ⟨0, N_pos hn⟩
  refine ⟨0, 0, fun t => if t = u then 1 else 0, 0, 0, by simp, ?_,
    by norm_num, by norm_num, ?_, by simp, by simp, by simp, by simp⟩
  · intro t
    by_cases ht : t = u <;> simp [ht]
  · simp

/-- Pad a solution indexed by a shorter initial segment with zero columns. -/
theorem orderedGram_pad (hk : k ≤ N n) (split : ℕ) (hs : split ≤ k)
    (m : Vec n) (h : Vec k) (v : Fin k → Vec n) (δ : ℝ)
    (hm : ∀ i, 0 ≤ m i) (hh : ∀ u, 0 ≤ h u)
    (hlo : -1 ≤ δ) (hhi : δ ≤ 1) (hnorm : (∑ u, h u ^ 2) = 1)
    (hbox : ∀ u i, -h u * m i ≤ v u i ∧ v u i ≤ h u * m i)
    (hord : ∀ u t : Fin k, u < t → (u.val < split ↔ t.val < split) →
      ∀ i, h t * v u i ≤ h u * v t i)
    (hgram : ∀ i j, 4 * B i j = m i * m j - ∑ u, v u i * v u j)
    (hmean : ∀ i, (∑ u, h u * v u i) = δ * m i) :
    OrderedGram B := by
  let a : Vec (N n) := fun u => if hu : u.val < k then h ⟨u, hu⟩ else 0
  let z : Fin (N n) → Vec n := fun u => if hu : u.val < k then v ⟨u, hu⟩ else 0
  have sums (f : ℝ → Vec n → ℝ) (hzero : f 0 0 = 0) :
      (∑ u, f (a u) (z u)) = ∑ u, f (h u) (v u) := by
    symm
    apply Fintype.sum_of_injective (Fin.castLE hk) (Fin.castLE_injective hk)
    · intro u hu
      have hnot : ¬u.val < k := fun h' => hu ⟨⟨u.val, h'⟩, rfl⟩
      simp [a, z, hnot, hzero]
    · intro u
      simp [a, z, u.isLt]
  refine ⟨⟨split, Nat.lt_succ_of_le (hs.trans hk)⟩, m, a, z, δ, hm, ?_, hlo, hhi,
    (sums (fun x _ => x ^ 2) (by simp)).trans hnorm, ?_, ?_, ?_, ?_⟩
  · intro u
    unfold a
    split
    · apply hh
    · exact le_rfl
  · intro u i
    by_cases hu : u.val < k
    · simpa only [a, z, dite_eq_left hu] using hbox ⟨u, hu⟩ i
    · simp [a, z, hu]
  · intro u t hut hsplit i
    by_cases ht : t.val < k
    · have hu := lt_trans (show u.val < t.val from hut) ht
      simpa only [a, z, dite_eq_left ht, dite_eq_left hu] using
        hord ⟨u, hu⟩ ⟨t, ht⟩ hut hsplit i
    · simp [a, z, ht]
  · intro i j
    rw [sums (fun _ p => p i * p j) (by simp), hgram]
  · intro i
    exact (sums (fun x p => x * p i) (by simp)).trans (hmean i)

/-- Normalise the positive weights first, before padding any unused slots.
The scale of the states is multiplied by the square root of the total weight. -/
theorem States.positiveGram (D : States B k) (hne : B ≠ 0) : PositiveGram B k := by
  let W := ∑ u, D.w u
  let L := Real.sqrt W
  have hW : 0 < W := sum_pos (fun u _ => D.pos u)
    ⟨⟨0, D.exists_slot hne⟩, mem_univ _⟩
  have hL : 0 < L := Real.sqrt_pos.mpr hW
  have hL2 : L ^ 2 = W := Real.sq_sqrt hW.le
  let a (u : Fin k) := Real.sqrt (D.w u)
  have ha (u : Fin k) : 0 ≤ a u := Real.sqrt_nonneg _
  have ha2 (u : Fin k) : a u ^ 2 = D.w u := Real.sq_sqrt (D.pos u).le
  obtain ⟨hlo, hhi⟩ := D.mean_bounds hne
  change D.c ≤ W at hhi
  have hp (u : Fin k) : 0 < a u / L := div_pos (Real.sqrt_pos.mpr (D.pos u)) hL
  refine ⟨⟨D.split, Nat.lt_succ_of_le D.split_le⟩, fun i => L * D.m i,
    fun u => a u / L, fun u i => a u * (2 * D.z u i - D.m i),
    (2 * D.c - W) / W, fun i => mul_nonneg hL.le (D.nonneg i), hp, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [le_div_iff₀ hW]
    linarith
  · rw [div_le_iff₀ hW]
    linarith
  · simp_rw [div_pow, hL2, ha2, div_eq_mul_inv]
    rw [← sum_mul]
    exact mul_inv_cancel₀ hW.ne'
  · intro u i
    rw [neg_mul, div_mul_eq_mul_div, ← mul_assoc, mul_assoc (a u) L,
      mul_left_comm (a u) L, mul_div_cancel_left₀ _ hL.ne']
    constructor
    · rw [← mul_neg]
      exact mul_le_mul_of_nonneg_left (by linarith [(D.box u i).1]) (ha u)
    · exact mul_le_mul_of_nonneg_left (by linarith [(D.box u i).2]) (ha u)
  · intro u t hut hs i
    apply (div_le_div_iff₀ (hp u) (hp t)).mpr
    calc
      _ = a u * a t / L * (2 * D.z u i - D.m i) := by ring
      _ ≤ a u * a t / L * (2 * D.z t i - D.m i) :=
        mul_le_mul_of_nonneg_left (by linarith [D.inc u t hut hs i])
          (div_nonneg (mul_nonneg (ha u) (ha t)) hL.le)
      _ = _ := by ring
  · intro i j
    have hv : (∑ u, a u * (2 * D.z u i - D.m i) * (a u * (2 * D.z u j - D.m j))) =
        W * (D.m i * D.m j) - 2 * (2 * B i j) := by
      rw [D.energy, mul_sum, show W = ∑ u, D.w u from rfl, sum_mul, ← sum_sub_distrib]
      apply sum_congr rfl
      intro u _
      rw [← ha2]
      unfold H
      ring
    rw [hv, ← hL2]
    ring
  · intro i
    calc
      _ = (2 * (∑ u, D.w u * D.z u i) - (∑ u, D.w u) * D.m i) / L := by
        rw [mul_sum, sum_mul, ← sum_sub_distrib, div_eq_mul_inv, sum_mul]
        apply sum_congr rfl
        intro u _
        rw [← ha2]
        ring
      _ = (2 * D.c - W) / W * (L * D.m i) := by
        rw [D.mean, show (∑ u, D.w u) = W from rfl, ← hL2]
        field_simp

theorem States.orderedGram (D : States B k) (hn : 0 < n) (hk : k ≤ N n) :
    OrderedGram B := by
  by_cases hne : B = 0
  · rw [hne]
    exact orderedGram_zero hn
  obtain ⟨split, m, h, v, δ, hm, hh, lo, hi, hnorm, hbox, hord, hgram, hmean⟩ :=
    D.positiveGram hne
  refine orderedGram_pad hk split.val (Nat.le_of_lt_succ split.isLt)
    m h v δ hm (fun u => (hh u).le) lo hi hnorm hbox ?_ hgram hmean
  intro u t hut hs i
  simpa only [mul_comm] using (div_le_div_iff₀ (hh u) (hh t)).mp (hord u t hut hs i)

end Planar

end
end Gram

/-! # Ordered slopes and their gaps

A track consists of horizontal lengths and slopes in increasing order.
On the upper track we measure horizontal lengths to the left. Thus
both tracks run in boundary order and both cumulative lengths increase.
The cut after edge u has state the total length through u.
-/

@[expose] public section Tracks
noncomputable section
open Finset
namespace Planar

variable {n l : ℕ} {m : Vec n}

/-- Nonnegative horizontal lengths of total width m with a common nondecreasing slope list. -/
structure Track (m : Vec n) (l : ℕ) where
  /-- Horizontal lengths of all polygons in each slot. -/
  a : Fin (l+1) → Vec n
  /-- Nondecreasing slopes of the track. -/
  r : Vec (l+1)
  nonneg : ∀ u i, 0 ≤ a u i
  total : ∀ i, ∑ u, a u i = m i
  mono : Monotone r

namespace Track

/-- Difference of consecutive slopes at cut u. -/
def gap (r : Vec (l + 1)) (u : Fin l) := r u.succ - r u.castSucc

/-- Sum of weights at or beyond the specified cut. -/
def tailMass (w : Vec l) (i : Fin (l + 1)) :=
  ∑ u, if i ≤ u.castSucc then w u else 0

theorem tailMass_last (w : Vec l) : tailMass w (Fin.last l) = 0 := by
  apply sum_eq_zero
  intro u _
  rw [ite_eq_right (show ¬Fin.last l ≤ u.castSucc from not_le.mpr (Fin.castSucc_lt_last u))]

theorem tailMass_step (w : Vec l) (u : Fin l) :
    tailMass w u.castSucc - tailMass w u.succ = w u := by
  unfold tailMass
  rw [← sum_sub_distrib, Fintype.sum_eq_single u]
  · simp
  · intro t ht
    rcases lt_or_gt_of_ne ht with h | h
    · simp [h.not_ge, h.not_gt]
    · simp [h.le, h]

theorem tailMass_gap (r : Vec (l + 1)) (i : Fin (l + 1)) :
    tailMass (gap r) i = r (Fin.last l) - r i := by
  induction i using Fin.reverseInduction with
  | last => rw [tailMass_last, sub_self]
  | cast u ih =>
    have h := tailMass_step (gap r) u
    rw [ih, gap] at h
    linarith

/-- The distance between two slopes counts exactly the gaps separating them. -/
theorem abs_sub_eq_sum_cuts (r : Vec (l + 1)) (hr : Monotone r)
    (i j : Fin (l + 1)) :
    |r i - r j| = ∑ u : Fin l, gap r u *
      ((if i ≤ u.castSucc then (1 : ℝ) else 0) * (if j ≤ u.castSucc then 0 else 1) +
       (if j ≤ u.castSucc then 1 else 0) * (if i ≤ u.castSucc then 0 else 1)) := by
  rcases le_total i j with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr (hr h))]
    calc
      _ = tailMass (gap r) i - tailMass (gap r) j := by rw [tailMass_gap, tailMass_gap]; ring
      _ = _ := by
        unfold tailMass
        rw [← sum_sub_distrib]
        apply sum_congr rfl
        intro u _
        by_cases hj : j ≤ u.castSucc
        · simp [hj, h.trans hj]
        · by_cases hi : i ≤ u.castSucc <;> simp [hj, hi]
  · rw [abs_of_nonneg (sub_nonneg.mpr (hr h))]
    calc
      _ = tailMass (gap r) j - tailMass (gap r) i := by rw [tailMass_gap, tailMass_gap]; ring
      _ = _ := by
        unfold tailMass
        rw [← sum_sub_distrib]
        apply sum_congr rfl
        intro u _
        by_cases hi : i ≤ u.castSucc
        · simp [hi, h.trans hi]
        · by_cases hj : j ≤ u.castSucc <;> simp [hj, hi]

variable (T : Track m l)

/-- Horizontal width accumulated up to the indicated slot of polygon i. -/
def cum (u : Fin l) (i : Fin n) : ℝ := ∑ j, if j ≤ u.castSucc then T.a j i else 0

/-- Half the gap between consecutive slopes. -/
def weight (u : Fin l) : ℝ := gap T.r u / 2

/-- Signed vertical displacement of polygon i along the track. -/
def rise (i : Fin n) : ℝ := ∑ j, T.a j i * T.r j

/-- Sum of pairwise slope distances weighted by the two lists of edge widths. -/
def distanceSum (i j : Fin n) : ℝ := ∑ u, ∑ v, T.a u i * T.a v j * |T.r u - T.r v|

theorem weight_nonneg (u : Fin l) : 0 ≤ T.weight u :=
  div_nonneg (sub_nonneg.mpr (T.mono (Fin.castSucc_le_succ u))) (by norm_num)

theorem cum_box (u : Fin l) (i : Fin n) : 0 ≤ T.cum u i ∧ T.cum u i ≤ m i := by
  constructor
  · apply sum_nonneg
    intro j _
    split
    · apply T.nonneg
    · exact le_rfl
  · rw [← T.total i]
    apply sum_le_sum
    intro j _
    split
    · exact le_rfl
    · apply T.nonneg

theorem cum_inc {u v : Fin l} (h : u < v) (i : Fin n) : T.cum u i ≤ T.cum v i := by
  apply sum_le_sum
  intro j _
  by_cases hu : j ≤ u.castSucc
  · simp [hu, hu.trans (Fin.castSucc_le_castSucc_iff.mpr h.le)]
  · by_cases hv : j ≤ v.castSucc <;> simp [hu, hv, T.nonneg]

theorem rise_eq (i : Fin n) :
    T.rise i = T.r (Fin.last l) * m i - 2 * ∑ u, T.weight u * T.cum u i := by
  unfold rise
  calc
    _ = ∑ j, (T.r (Fin.last l) * T.a j i - T.a j i * tailMass (gap T.r) j) := by
      apply sum_congr rfl
      intro j _
      rw [tailMass_gap]
      ring
    _ = _ := by
      rw [sum_sub_distrib, ← mul_sum, T.total]
      congr 1
      unfold tailMass
      simp_rw [mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro u _
      unfold weight cum
      rw [← mul_assoc, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), mul_sum]
      apply sum_congr rfl
      intro j _
      split <;> ring

private theorem H_cum (u : Fin l) (i j : Fin n) :
    H m (T.cum u) i j =
      ∑ a, ∑ b, T.a a i * T.a b j *
      ((if a ≤ u.castSucc then (1 : ℝ) else 0) * (if b ≤ u.castSucc then 0 else 1) +
       (if b ≤ u.castSucc then 1 else 0) * (if a ≤ u.castSucc then 0 else 1)) := by
  unfold H cum
  rw [← T.total i, ← T.total j, ← sum_sub_distrib, ← sum_sub_distrib,
    mul_comm (∑ x, if x ≤ u.castSucc then T.a x j else 0), sum_mul, sum_mul, ← sum_add_distrib]
  apply sum_congr rfl
  intro a _
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro b _
  split_ifs <;> ring

/-- The cumulative-length formula for one track with finite slope gaps. -/
theorem distanceSum_eq (i j : Fin n) :
    T.distanceSum i j = 2 * ∑ u, T.weight u * H m (T.cum u) i j := by
  unfold distanceSum
  simp_rw [abs_sub_eq_sum_cuts T.r T.mono, mul_sum]
  conv_lhs =>
    arg 2
    ext a
    rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro u _
  rw [T.H_cum]
  simp_rw [mul_sum]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  unfold weight
  ring

/-- Realize one monotone list as a track. The endpoint slopes of the two
tracks will be chosen to ensure the vertical components balance. -/
theorem ofStates (hm : ∀ i, 0 ≤ m i) (z : Fin l → Vec n) (w : Vec l) (C : ℝ)
    (hw : ∀ u, 0 ≤ w u) (hbox : ∀ u i, 0 ≤ z u i ∧ z u i ≤ m i)
    (hinc : ∀ u v, u < v → ∀ i, z u i ≤ z v i) :
    ∃ T : Track m l, T.weight = w ∧ T.cum = z ∧ T.r (Fin.last l) = C := by
  let top : Fin (l+1) → Vec n := Fin.snoc z m
  let bot : Fin (l+1) → Vec n := Fin.cons 0 z
  let a (u : Fin (l+1)) (i : Fin n) := top u i - bot u i
  let r (u : Fin (l+1)) := C - 2 * tailMass w u
  have ha (u : Fin (l+1)) (i : Fin n) : 0 ≤ a u i := by
    apply sub_nonneg.mpr
    cases u using Fin.cases with
    | zero =>
      have h (v : Fin (l+1)) : 0 ≤ top v i := by
        cases v using Fin.lastCases with
        | last => simpa only [top, Fin.snoc_last] using hm i
        | cast v => simpa only [top, Fin.snoc_castSucc] using (hbox v i).1
      simpa [bot] using h 0
    | succ u =>
      have h (v : Fin (l+1)) (huv : u.castSucc < v) : z u i ≤ top v i := by
        cases v using Fin.lastCases with
        | last => simpa only [top, Fin.snoc_last] using (hbox u i).2
        | cast v => simpa only [top,
          Fin.snoc_castSucc] using hinc u v (Fin.castSucc_lt_castSucc_iff.mp huv) i
      simpa only [bot, Fin.cons_succ] using h u.succ Fin.castSucc_lt_succ
  have htot (i : Fin n) : ∑ u, a u i = m i := by
    unfold a
    rw [sum_sub_distrib, Fin.sum_univ_castSucc,
      Fin.sum_univ_succ (fun u => bot u i)]
    simp [top, bot]
  have hr (u : Fin l) : gap r u = 2 * w u := by
    unfold gap r
    linarith [tailMass_step w u]
  have hmono : Monotone r := by
    apply Fin.monotone_iff_le_succ.mpr
    intro u
    have h := hr u
    unfold gap at h
    linarith [hw u]
  refine ⟨⟨a, r, ha, htot, hmono⟩, ?_, ?_, ?_⟩
  · funext u
    change gap r u / 2 = w u
    rw [hr]
    ring
  · funext u i
    change (∑ j, if j ≤ u.castSucc then a j i else 0) = z u i
    have iteSub (P : Prop) [Decidable P] (a b : ℝ) :
        (if P then a-b else 0) = (if P then a else 0) - (if P then b else 0) := by
      split <;> simp
    simp_rw [a, iteSub]
    rw [sum_sub_distrib, Fin.sum_univ_castSucc,
      Fin.sum_univ_succ (fun j => if j ≤ u.castSucc then bot j i else 0)]
    simp only [top, bot, Fin.snoc_castSucc, Fin.castSucc_le_castSucc_iff,
      Fin.snoc_last, ite_eq_right (not_le.mpr (Fin.castSucc_lt_last u)),
      Fin.cons_zero, Pi.zero_apply, ite_self, Fin.cons_succ,
      Fin.succ_le_castSucc_iff, add_zero, zero_add]
    rw [← sum_sub_distrib, Fintype.sum_eq_single u]
    · simp
    · intro t ht
      rcases lt_or_gt_of_ne ht with h | h
      · simp [h, h.le]
      · simp [h.not_ge, h.not_gt]
  · change C - 2 * tailMass w (Fin.last l) = C
    rw [tailMass_last, mul_zero, sub_zero]

end Track
end Planar

end
end Tracks

/-! # Conic reduction with indices retained

The two orders matter for (3.2), so the output assigns new nonnegative
weights to the original indices. No new points of the ambient space are used.
-/

@[expose] public section Conic
noncomputable section
open Finset Module
namespace Planar

variable {ι E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private theorem positive_relation (s : Finset ι) (x : ι → E)
    (h : ¬LinearIndepOn ℝ x (s : Set ι)) :
    ∃ g : ι → ℝ, (∑ i ∈ s, g i • x i) = 0 ∧ ∃ i ∈ s, 0 < g i := by
  rw [linearIndepOn_finset_iff] at h
  push Not at h
  obtain ⟨g, hg, i, hi, hn⟩ := h
  rcases lt_or_gt_of_ne hn with hlt | hgt
  · exact ⟨fun j => -(g j), by simp [neg_smul, hg], i, hi, neg_pos.mpr hlt⟩
  · exact ⟨g, hg, i, hi, hgt⟩

/-- The conic Carathéodory bound in the finite-support case. -/
theorem conic_reduce [Fintype ι] (x : ι → E) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ∃ v : ι → ℝ, (∀ i, 0 ≤ v i) ∧
      (univ.filter (fun i => 0 < v i)).card ≤ finrank ℝ E ∧
      (∑ i, v i • x i) = ∑ i, w i • x i := by
  classical
  suffices aux : ∀ s : Finset ι, ∀ a : ι → ℝ, (∀ i ∈ s, 0 ≤ a i) →
      ∃ v : ι → ℝ, (∀ i, 0 ≤ v i) ∧
        (univ.filter (fun i => 0 < v i)).card ≤ finrank ℝ E ∧
        (∑ i, v i • x i) = ∑ i ∈ s, a i • x i from aux univ w (fun i _ => hw i)
  intro s
  induction s using Finset.strongInduction with
  | H s ih =>
    intro a ha
    by_cases h : LinearIndepOn ℝ x (s : Set ι)
    · refine ⟨fun i => if i ∈ s then a i else 0, ?_, ?_, ?_⟩
      · intro i
        by_cases hi : i ∈ s
        · simpa only [ite_eq_left hi] using ha i hi
        · simp [hi]
      · have sub : univ.filter (fun i => 0 < if i ∈ s then a i else 0) ⊆ s := by
          intro i hi
          by_contra hn
          simp [hn] at hi
        exact (card_le_card sub).trans (by simpa using h.fintype_card_le_finrank)
      · simp only [ite_smul, zero_smul, ← sum_filter, filter_mem_eq_inter, univ_inter]
    obtain ⟨g, hrel, j, hj, hgj⟩ := positive_relation s x h
    let t := s.filter (fun i => 0 < g i)
    obtain ⟨i, hi, hiMin⟩ := t.exists_min_image (fun i => a i / g i)
      ⟨j, mem_filter.mpr ⟨hj, hgj⟩⟩
    obtain ⟨his, hgi⟩ := mem_filter.mp hi
    let b (k : ι) := a k - a i / g i * g k
    have hb (k : ι) (hk : k ∈ s.erase i) : 0 ≤ b k := by
      have hks := (mem_erase.mp hk).2
      apply sub_nonneg.mpr
      by_cases hkg : 0 < g k
      · exact (le_div_iff₀ hkg).mp (hiMin k (mem_filter.mpr ⟨hks, hkg⟩))
      · exact (mul_nonpos_of_nonneg_of_nonpos (div_nonneg (ha i his) hgi.le)
          (le_of_not_gt hkg)).trans (ha k hks)
    have hbi : b i = 0 := by simp [b, hgi.ne']
    obtain ⟨v, hv, card, hsum⟩ := ih (s.erase i) (erase_ssubset his) b hb
    refine ⟨v, hv, card, hsum.trans ?_⟩
    rw [sum_erase _ (by rw [hbi, zero_smul])]
    simp only [b, sub_smul, mul_smul, sum_sub_distrib, ← smul_sum, hrel, smul_zero, sub_zero]

end Planar

end
end Conic

end Papers.HeineShephard
