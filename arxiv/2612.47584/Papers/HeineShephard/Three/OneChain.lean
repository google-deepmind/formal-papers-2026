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

public import Mathlib.Data.Fin.Rev
public import Papers.HeineShephard.PlanarRealization.Code

/-!
# One chain for centrally symmetric polygons

In the centrally symmetric case on p. 9, one list of cumulative horizontal
lengths determines both chains. Its weights are the full slope gaps. Reversing
and complementing this list and halving the weights recovers the two-chain
description, so the same column-space argument still works. Conic reduction
now needs only the symmetric square of that space.
-/

@[expose] public section

noncomputable section

open Finset
namespace Papers.HeineShephard.Planar

variable {n k : ℕ} {B : Mat n}

/-- The one-block version of (3.1)–(3.2), with no scalar mean equation. -/
def OneBlockGram (B : Mat n) (k : ℕ) : Prop :=
  ∃ (m : Vec n) (h : Vec k) (v : Fin k → Vec n),
    (∀ i, 0 ≤ m i) ∧ (∀ u, 0 < h u) ∧ (∑ u, h u ^ 2) = 1 ∧
    (∀ u i, -h u * m i ≤ v u i ∧ v u i ≤ h u * m i) ∧
    (∀ u t : Fin k, u < t → ∀ i, v u i / h u ≤ v t i / h t) ∧
    ∀ i j, 4 * B i j = m i * m j - ∑ u, v u i * v u j

/-- A lower chain with unnormalized positive gaps. -/
structure OneChain (B : Mat n) (k : ℕ) where
  /-- Coordinate bounds for the chain. -/
  m : Vec n
  /-- Successive vectors of the chain. -/
  z : Fin k → Vec n
  /-- Positive gaps between successive directions. -/
  w : Vec k
  nonneg : ∀ i, 0 ≤ m i
  pos : ∀ u, 0 < w u
  box : ∀ u i, 0 ≤ z u i ∧ z u i ≤ m i
  inc : ∀ u v : Fin k, u < v → ∀ i, z u i ≤ z v i
  energy : ∀ i j, 2 * B i j = ∑ u, w u * H m (z u) i j

/-- Deleting all zero gaps preserves the order and the energy. -/
theorem oneChain_of_nonnegative (m : Vec n) (z : Fin k → Vec n) (w : Vec k)
    (hm : ∀ i, 0 ≤ m i) (hw : ∀ u, 0 ≤ w u)
    (hbox : ∀ u i, 0 ≤ z u i ∧ z u i ≤ m i)
    (hinc : ∀ u v : Fin k, u < v → ∀ i, z u i ≤ z v i)
    (he : ∀ i j, 2 * B i j = ∑ u, w u * H m (z u) i j) :
    Nonempty (OneChain B (univ.filter (fun u => 0 < w u)).card) := by
  let S := univ.filter (fun u => 0 < w u)
  let e := S.orderEmbOfFin rfl
  refine ⟨⟨m, z ∘ e, w ∘ e, hm, fun t => ?_, fun t => hbox (e t),
    fun t u h => hinc _ _ (e.strictMono h), fun i j => ?_⟩⟩
  · exact (mem_filter.mp (S.orderEmbOfFin_mem rfl t)).2
  rw [he]
  calc
    _ = ∑ u ∈ S, w u * H m (z u) i j := by
      refine (sum_subset (subset_univ _) ?_).symm
      intro u _ hu
      have hw0 : w u = 0 := le_antisymm (not_lt.mp
        (fun h => hu (mem_filter.mpr ⟨mem_univ _, h⟩))) (hw u)
      rw [hw0, zero_mul]
    _ = _ := by
      simpa only [e, S.map_orderEmbOfFin_univ rfl, RelEmbedding.coe_toEmbedding,
        Function.comp_apply] using sum_map univ e.toEmbedding (fun u => w u * H m (z u) i j)

/-- Complete the polygon with the opposite edges in reverse order. -/
def OneChain.double (D : OneChain B k) : States B (k + k) where
  m := D.m
  z := Fin.append D.z (fun u : Fin k => D.m - D.z u.rev)
  w := Fin.append (fun u => D.w u / 2) (fun u : Fin k => D.w u.rev / 2)
  c := ∑ u, D.w u / 2
  split := k
  split_le := Nat.le_add_right _ _
  nonneg := D.nonneg
  pos := by
    intro u
    refine Fin.addCases (m := k) (n := k) ?_ ?_ u
    · intro a
      rw [Fin.append_left]
      exact half_pos (D.pos a)
    · intro a
      rw [Fin.append_right]
      exact half_pos (D.pos a.rev)
  box := by
    intro u
    refine Fin.addCases (m := k) (n := k) ?_ ?_ u
    · intro a
      rw [Fin.append_left]
      exact D.box a
    · intro a i
      rw [Fin.append_right, Pi.sub_apply]
      exact ⟨sub_nonneg.mpr (D.box _ _).2, sub_le_self _ (D.box _ _).1⟩
  inc := by
    intro u v huv hs i
    by_cases hu : u.val < k
    · have hv := hs.mp hu
      have ha : Fin.castAdd k (⟨u.val, hu⟩ : Fin k) = u := rfl
      have hb : Fin.castAdd k (⟨v.val, hv⟩ : Fin k) = v := rfl
      rw [← ha, ← hb, Fin.append_left, Fin.append_left]
      exact D.inc _ _ (show u.val < v.val from huv) i
    · have hv := mt hs.mpr hu
      let a : Fin k := ⟨u.val - k, by omega⟩
      let b : Fin k := ⟨v.val - k, by omega⟩
      have ha : Fin.natAdd k a = u := Fin.ext (by simp [a]; omega)
      have hb : Fin.natAdd k b = v := Fin.ext (by simp [b]; omega)
      have hab : a < b := by change u.val - k < v.val - k; omega
      rw [← ha, ← hb, Fin.append_right, Fin.append_right, Pi.sub_apply, Pi.sub_apply]
      exact sub_le_sub_left (D.inc _ _ (Fin.rev_lt_rev.mpr hab) i) _
  mean := by
    intro i
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right, Pi.sub_apply]
    have hr := Equiv.sum_comp (@Fin.revPerm k) (fun u => D.w u / 2 * (D.m i - D.z u i))
    simp only [Fin.revPerm_apply] at hr
    rw [hr, ← sum_add_distrib, sum_mul]
    exact sum_congr rfl fun _ _ => by ring
  energy := by
    intro i j
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]
    have hr := Equiv.sum_comp (@Fin.revPerm k)
      (fun u => D.w u / 2 * H D.m (D.m - D.z u) i j)
    simp only [Fin.revPerm_apply] at hr
    rw [hr, ← sum_add_distrib, D.energy]
    refine sum_congr rfl fun u _ => ?_
    simp only [H, Pi.sub_apply]
    ring

/-- One chain needs at most `r (r + 1) / 2` gaps in rank `r`. -/
theorem OneChain.compress (D : OneChain B k) (hne : B ≠ 0) :
    ∃ l ≤ (B.rank + 1).choose 2, Nonempty (OneChain B l) := by
  have hz (u : Fin k) : D.z u ∈ imageSpace B := by
    simpa only [double, Fin.append_left] using D.double.state_mem hne (Fin.castAdd k u)
  obtain ⟨v, hv, hc, he⟩ := compress_one_chain D.m D.z D.w (D.double.width_mem hne) hz
    (fun u => (D.pos u).le)
  exact ⟨_, hc, oneChain_of_nonnegative D.m D.z v D.nonneg hv D.box D.inc
    (fun i j => (D.energy i j).trans (he i j))⟩

/-- Convert the normalized Gram columns into cumulative lengths and gaps. -/
theorem OneBlockGram.chain (hg : OneBlockGram B k) : Nonempty (OneChain B k) := by
  obtain ⟨m, h, v, hm, hh, hnorm, hbox, hord, hgram⟩ := hg
  let z (u : Fin k) (i : Fin n) := (m i + v u i / h u) / 2
  have hz (u : Fin k) (i : Fin n) : h u * z u i = (h u * m i + v u i) / 2 := by
    have hu := hh u
    unfold z
    field_simp
  refine ⟨⟨m, z, fun u => h u ^ 2, hm, fun u => sq_pos_of_pos (hh u), ?_, ?_, ?_⟩⟩
  · intro u i
    constructor
    · apply nonneg_of_mul_nonneg_right _ (hh u)
      rw [hz]
      linarith [(hbox u i).1]
    · apply le_of_mul_le_mul_left _ (hh u)
      rw [hz]
      linarith [(hbox u i).2]
  · intro u t hut i
    exact div_le_div_of_nonneg_right (add_le_add_right (hord u t hut i) _) (by norm_num)
  · intro i j
    calc
      _ = (∑ u, (h u ^ 2 * (m i * m j) - v u i * v u j)) / 2 := by
        rw [sum_sub_distrib, ← sum_mul, hnorm]
        linarith [hgram i j]
      _ = _ := by
        rw [div_eq_mul_inv, sum_mul]
        refine sum_congr rfl fun u _ => ?_
        have h1 : v u i = 2 * h u * z u i - h u * m i := by linarith [hz u i]
        have h2 : v u j = 2 * h u * z u j - h u * m j := by linarith [hz u j]
        rw [h1, h2]
        unfold H
        ring

/-- Normalize the total slope gap and rescale the horizontal lengths together. -/
theorem OneChain.gram (D : OneChain B k) (hne : B ≠ 0) : OneBlockGram B k := by
  let W := ∑ u, D.w u
  let L := Real.sqrt W
  have hk : 0 < k := by have := D.double.exists_slot hne; omega
  have hW : 0 < W := sum_pos (fun u _ => D.pos u) ⟨⟨0, hk⟩, mem_univ _⟩
  have hL : 0 < L := Real.sqrt_pos.mpr hW
  have hL2 : L ^ 2 = W := Real.sq_sqrt hW.le
  let a (u : Fin k) := Real.sqrt (D.w u)
  have ha (u : Fin k) : 0 ≤ a u := Real.sqrt_nonneg _
  have ha2 (u : Fin k) : a u ^ 2 = D.w u := Real.sq_sqrt (D.pos u).le
  have hp (u : Fin k) : 0 < a u / L := div_pos (Real.sqrt_pos.mpr (D.pos u)) hL
  refine ⟨fun i => L * D.m i, fun u => a u / L, fun u i => a u * (2 * D.z u i - D.m i),
    fun i => mul_nonneg hL.le (D.nonneg i), hp, ?_, ?_, ?_, ?_⟩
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
  · intro u t hut i
    apply (div_le_div_iff₀ (hp u) (hp t)).mpr
    calc
      _ = a u * a t / L * (2 * D.z u i - D.m i) := by ring
      _ ≤ a u * a t / L * (2 * D.z t i - D.m i) :=
        mul_le_mul_of_nonneg_left (by linarith [D.inc u t hut i])
          (div_nonneg (mul_nonneg (ha u) (ha t)) hL.le)
      _ = _ := by ring
  · intro i j
    have hv : (∑ u, a u * (2 * D.z u i - D.m i) * (a u * (2 * D.z u j - D.m j))) =
        W * (D.m i * D.m j) - 2 * (2 * B i j) := by
      rw [D.energy, mul_sum, show W = ∑ u, D.w u from rfl, sum_mul, ← sum_sub_distrib]
      refine sum_congr rfl fun u _ => ?_
      rw [← ha2]
      unfold H
      ring
    rw [hv, ← hL2]
    ring

end Papers.HeineShephard.Planar

end

end
