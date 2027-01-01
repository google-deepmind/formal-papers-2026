module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "Explicit Density Bounds for a Single-Source Sandpile on the Infinite
Percolation Cluster", Hexagon 2612.02621v1 (2026),
https://hexagonmath.org/2612.02621v1, CC BY 4.0.
Adapted from https://github.com/SamPetkov/sandpile-density/tree/13010f88ea0f0efa326730246503d5b718a3c29c
-/

public import Papers.sandpile_density.PortClusterBridge
public import Papers.sandpile_density.PortClusterDegree
public import Papers.sandpile_density.PortShellTranslation
public import Papers.sandpile_density.PortDensity

/-!
# Attachment probabilities in one coordinate plane

The root may be any corner of a square or any site of a ladder.
We first prescribe the finite cluster edges. The remaining escape
probability is bounded in two ways, by a last exit and by a route to
the exterior from each root separately.
-/

namespace Papers.sandpile_density

@[expose] public section

open Set Function MeasureTheory

namespace Sandpile.Density.Shell


variable {d : ℕ} {a b : Fin d} {r : Vertex d}

noncomputable section

open scoped Classical in
/-- Probability of a bare square attachment in axes `(a, b)` rooted at `r`. -/
def bareProb (p : unitInterval) (a b : Fin d) (r : Vertex d) : ℝ :=
  (iidBonds (Bond d) p).real (inducedAttachment r ((sq a b).erase r))

open scoped Classical in
/-- Probability of a square-with-leaf attachment in axes `(a, b)` with leaf label `j` at `r`. -/
def leafProb (p : unitInterval) (a b : Fin d) (j : Fin (2 * d - 2)) (r : Vertex d) : ℝ :=
  (iidBonds (Bond d) p).real
    (inducedAttachment r ((insert (sqLeaf a b j (sqOpp a b r)) (sq a b)).erase r))

open scoped Classical in
/-- Probability of a `4 × 2` ladder attachment in axes `(a, b)` rooted at `r`. -/
def ladderProb (p : unitInterval) (a b : Fin d) (r : Vertex d) : ℝ :=
  (iidBonds (Bond d) p).real (inducedAttachment r ((lad a b).erase r))

open scoped Classical in
/-- Sum of bare-square attachment probabilities over all four roots in `(a, b)`. -/
def bareSum (p : unitInterval) (a b : Fin d) : ℝ :=
  ∑ r ∈ sq a b, bareProb p a b r

open scoped Classical in
/-- Sum of leaf-square attachment probabilities over all four roots for leaf label `j`. -/
def leafSum (p : unitInterval) (a b : Fin d) (j : Fin (2 * d - 2)) : ℝ :=
  ∑ r ∈ sq a b, leafProb p a b j r

open scoped Classical in
/-- Sum of ladder attachment probabilities over the four corner roots in `(a, b)`. -/
def cornerSum (p : unitInterval) (a b : Fin d) : ℝ :=
  ∑ r ∈ (lad a b).filter (fun r => r a = 1 ∨ r a = 4), ladderProb p a b r

open scoped Classical in
/-- Sum of ladder attachment probabilities over the four interior roots in `(a, b)`. -/
def interiorSum (p : unitInterval) (a b : Fin d) : ℝ :=
  ∑ r ∈ (lad a b).filter (fun r => ¬(r a = 1 ∨ r a = 4)), ladderProb p a b r

open scoped Classical in
theorem bare_probability (p : unitInterval) (hab : a ≠ b) (hr : r ∈ sq a b) :
    bareProb p a b r = (p : ℝ)^4 * (1 - (p : ℝ))^(6*d-6) *
      escape p r ((sq a b).erase r) := by
  rw [bareProb, induced_probability_any _ _ (Finset.notMem_erase _ _),
    sq_internal hab hr, sq_root hab hr, Finset.card_erase_of_mem hr, sq_card hab]
  rw [show 2*d*(4-1) + 2 - 2*4 = 6*d - 6 by omega]

open scoped Classical in
theorem leaf_probability (p : unitInterval) (hab : a ≠ b)
    (j : Fin (2 * d - 2)) (hr : r ∈ sq a b) :
    leafProb p a b j r = (p : ℝ)^5 * (1 - (p : ℝ))^(8*d-8) *
      escape p r ((insert (sqLeaf a b j (sqOpp a b r)) (sq a b)).erase r) := by
  rw [leafProb, induced_probability_any _ _ (Finset.notMem_erase _ _),
    ext_internal hab j hr, ext_root hab j hr,
    Finset.card_erase_of_mem (Finset.mem_insert_of_mem hr),
    ext_card hab j hr]
  rw [show 2*d*(5-1) + 2 - 2*5 = 8*d - 8 by omega]

open scoped Classical in
theorem ladder_probability (p : unitInterval) (hab : a ≠ b) (hr : r ∈ lad a b) :
    ladderProb p a b r = (p : ℝ)^10 *
      (1 - (p : ℝ))^(if r a = 1 ∨ r a = 4 then 14*d-18 else 14*d-17) *
      escape p r ((lad a b).erase r) := by
  rw [ladderProb, induced_probability_any _ _ (Finset.notMem_erase _ _),
    lad_internal hab hr, lad_root hab hr, Finset.card_erase_of_mem hr, lad_card hab]
  split <;> congr 3 <;> omega

open scoped Classical in
/-- Summing over the four roots recovers the improved last-exit
estimate for a bare square. -/
theorem bare_exit (hd : 2 ≤ d) (p : unitInterval) (hp : 0 < (p : ℝ))
    (hp' : (p : ℝ) < 1) (hab : a ≠ b) :
    escape p (0 : Vertex d) ∅ *
      (g d 4 p * ((p : ℝ)^4 * (1 - (p : ℝ))^(6*d-6))) ≤ bareSum p a b := by
  have he := sum_escape_lower (by omega : 1 ≤ d) p hp (sq a b) (by rw [sq_card hab]; decide)
  rw [sq_card hab] at he
  have hq := sub_pos.mpr hp'
  have h := mul_le_mul_of_nonneg_left he
    (show 0 ≤ (p : ℝ)^4 * (1 - (p : ℝ))^(6*d-6) by positivity)
  rw [Finset.mul_sum] at h
  unfold g bareSum
  rw [Finset.sum_congr rfl (fun r hr => bare_probability p hab hr)]
  exact le_trans (le_of_eq (by ring)) h

open scoped Classical in
/-- Grouping the last exits into pairs costs just one extra open
bond per assignment. -/
theorem leaf_exit (hd : 2 ≤ d) (p : unitInterval) (hp : 0 < (p : ℝ))
    (hp' : (p : ℝ) < 1) (hab : a ≠ b) (j : Fin (2 * d - 2)) :
    escape p (0 : Vertex d) ∅ *
      (g d 4 p * ((p : ℝ)^6 * (1 - (p : ℝ))^(8*d-8))) ≤ leafSum p a b j := by
  have he := sum_leaf_escape_lower (by omega : 1 ≤ d) p hp (sq a b)
    (by rw [sq_card hab]; decide) (sqLeaf a b j) (sqOpp a b)
    (fun _ hx => sqLeaf_out hab j hx) (sqLeaf_injOn hab j)
    (fun _ hx => sqLeaf_adj hab j hx) (fun _ hx => ⟨sqOpp_mem hab hx, sqOpp_ne hab hx⟩)
  rw [sq_card hab] at he
  have hq := sub_pos.mpr hp'
  have h := mul_le_mul_of_nonneg_left he
    (show 0 ≤ (p : ℝ)^5 * (1 - (p : ℝ))^(8*d-8) by positivity)
  rw [Finset.mul_sum] at h
  unfold g leafSum
  rw [Finset.sum_congr rfl (fun r hr => leaf_probability p hab j hr)]
  exact le_trans (le_of_eq (by ring)) h

open scoped Classical in
private theorem close_corner (hd : 2 ≤ d) (p : unitInterval) (hab : a ≠ b)
    (hr : r ∈ lad a b) (hc : r a = 1 ∨ r a = 4) :
    (1 - (p : ℝ)) * ladderProb p a b r =
      (p : ℝ)^10 * (1 - (p : ℝ))^(14*d-17) * escape p r ((lad a b).erase r) := by
  rw [ladder_probability p hab hr, ite_eq_left hc, show 14*d-17 = (14*d-18)+1 by omega, pow_succ]
  ring

open scoped Classical in
/-- A corner root requires one fewer closure than an interior root.
Multiplying its probability by q gives the same cost for every root. -/
theorem ladder_exit (hd : 2 ≤ d) (p : unitInterval) (hp : 0 < (p : ℝ))
    (hp' : (p : ℝ) < 1) (hab : a ≠ b) :
    escape p (0 : Vertex d) ∅ *
      (g d 8 p * ((p : ℝ)^10 * (1 - (p : ℝ))^(14*d-17))) ≤
        (1 - (p : ℝ)) * cornerSum p a b + interiorSum p a b := by
  have he := sum_escape_lower (by omega : 1 ≤ d) p hp (lad a b) (by rw [lad_card hab]; decide)
  rw [lad_card hab] at he
  have hq := sub_pos.mpr hp'
  have h := mul_le_mul_of_nonneg_left he
    (show 0 ≤ (p : ℝ)^10 * (1 - (p : ℝ))^(14*d-17) by positivity)
  rw [Finset.mul_sum] at h
  unfold g cornerSum interiorSum
  refine le_trans (le_of_eq (by ring)) (h.trans_eq ?_)
  rw [← Finset.sum_filter_add_sum_filter_not (lad a b) (fun r => r a = 1 ∨ r a = 4),
    Finset.mul_sum]
  refine congrArg₂ (fun x y : ℝ => x + y) ?_ ?_
  · refine Finset.sum_congr rfl fun r hr => ?_
    obtain ⟨hr, hc⟩ := Finset.mem_filter.mp hr
    exact (close_corner hd p hab hr hc).symm
  · refine Finset.sum_congr rfl fun r hr => ?_
    obtain ⟨hr, hc⟩ := Finset.mem_filter.mp hr
    rw [ladder_probability p hab hr, ite_eq_right hc]

open scoped Classical in
private theorem four_times {Q : Finset (Vertex d)} {f : Vertex d → ℝ} {c : ℝ}
    (hQ : Q.card = 4) (h : ∀ r ∈ Q, c ≤ f r) : 4*c ≤ ∑ r ∈ Q, f r := by
  calc
    _ = ∑ _r ∈ Q, c := by rw [Finset.sum_const, nsmul_eq_mul, hQ]; norm_num
    _ ≤ _ := Finset.sum_le_sum h

open scoped Classical in
theorem bare_root (hd : 2 ≤ d) (p : unitInterval) (hp : 0 < (p : ℝ))
    (hp' : (p : ℝ) < 1) (hab : a ≠ b) :
    escape p (0 : Vertex d) ∅ *
      (4 * beta d p / (p : ℝ) * ((p : ℝ)^4 * (1 - (p : ℝ))^(6*d-6))) ≤
        bareSum p a b := by
  let c := (p : ℝ)^4 * (1 - (p : ℝ))^(6*d-6) *
      (escape p (0 : Vertex d) ∅ * ((p : ℝ)^(d+2) / (1 - (1 - (p : ℝ))^(2*d))))
  have hq := sub_pos.mpr hp'
  have he (r : Vertex d) (hr : r ∈ sq a b) : c ≤ bareProb p a b r := by
    have hs := square_escape hd (sq_interior hab hr) a b hab (fun _ => rfl) p hp hp'
      ((sq a b).erase r) (fun _ hz => sq_interior hab (Finset.mem_of_mem_erase hz))
    rw [escape_univ_eq_origin (sq_interior hab hr)] at hs
    rw [bare_probability p hab hr]
    exact mul_le_mul_of_nonneg_left hs (by positivity)
  refine le_trans (le_of_eq ?_) (four_times (sq_card hab) he)
  unfold c beta
  rw [show d+3 = (d+2)+1 by omega, pow_succ]
  field_simp [hp.ne']

open scoped Classical in
private theorem extended_escape (hd : 2 ≤ d) (p : unitInterval) (hp : 0 < (p : ℝ))
    (hp' : (p : ℝ) < 1) (hab : a ≠ b) (j : Fin (2 * d - 2))
    (hr : r ∈ sq a b) :
    escape p (0 : Vertex d) ∅ * beta d p ≤
      escape p r ((insert (sqLeaf a b j (sqOpp a b r)) (sq a b)).erase r) := by
  obtain ⟨c, t, hi⟩ := ext_interior hab j hr
  have hw (k : Fin d) : rectW a b 1 k + (if k = c then 1 else 0) =
      2 + (if k = a then 1 else 0) + (if k = b then 1 else 0) +
        (if k = c then 1 else 0) := rfl
  have hr' := hi r (Finset.mem_insert_of_mem hr)
  obtain ⟨y, hy⟩ := leaf_first_step hr' a b c hab hw
  rw [← escape_translate p t r, ← escape_univ_eq_origin hr' p]
  apply shell_escape hd hr' y hy p hp hp'
  · intro z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    exact hi x (Finset.mem_of_mem_erase hx)
  · rw [leaf_widths a b c hw]
    omega

open scoped Classical in
theorem leaf_root (hd : 2 ≤ d) (p : unitInterval) (hp : 0 < (p : ℝ))
    (hp' : (p : ℝ) < 1) (hab : a ≠ b) (j : Fin (2 * d - 2)) :
    escape p (0 : Vertex d) ∅ *
      (4 * beta d p / (p : ℝ) * ((p : ℝ)^6 * (1 - (p : ℝ))^(8*d-8))) ≤
        leafSum p a b j := by
  let c := (p : ℝ)^5 * (1 - (p : ℝ))^(8*d-8) * (escape p (0 : Vertex d) ∅ * beta d p)
  have hq := sub_pos.mpr hp'
  have he (r : Vertex d) (hr : r ∈ sq a b) : c ≤ leafProb p a b j r := by
    rw [leaf_probability p hab j hr]
    exact mul_le_mul_of_nonneg_left (extended_escape hd p hp hp' hab j hr) (by positivity)
  refine le_trans (le_of_eq ?_) (four_times (sq_card hab) he)
  unfold c
  field_simp [hp.ne']

open scoped Classical in
private theorem ladder_escape_at (hd : 2 ≤ d) (p : unitInterval) (hp : 0 < (p : ℝ))
    (hp' : (p : ℝ) < 1) (hab : a ≠ b) (hr : r ∈ lad a b) :
    escape p (0 : Vertex d) ∅ * beta d p ≤ escape p r ((lad a b).erase r) := by
  rw [← escape_univ_eq_origin (lad_interior hab hr) p]
  exact ladder_escape hd (lad_interior hab hr) a b hab (fun _ => rfl) p hp hp'
    ((lad a b).erase r) (fun _ hz => lad_interior hab (Finset.mem_of_mem_erase hz))

open scoped Classical in
theorem corner_root (hd : 2 ≤ d) (p : unitInterval) (hp : 0 < (p : ℝ))
    (hp' : (p : ℝ) < 1) (hab : a ≠ b) :
    escape p (0 : Vertex d) ∅ *
      (4 * beta d p * ((p : ℝ)^10 * (1 - (p : ℝ))^(14*d-17)) / (1 - (p : ℝ))) ≤
        cornerSum p a b := by
  let c := (p : ℝ)^10 * (1 - (p : ℝ))^(14*d-17) * (escape p (0 : Vertex d) ∅ * beta d p)
  have hq := sub_pos.mpr hp'
  have he (r : Vertex d) (hr : r ∈ (lad a b).filter (fun z => z a = 1 ∨ z a = 4)) :
      c ≤ (1 - (p : ℝ)) * ladderProb p a b r := by
    obtain ⟨hr, hc⟩ := Finset.mem_filter.mp hr
    rw [close_corner hd p hab hr hc]
    exact mul_le_mul_of_nonneg_left (ladder_escape_at hd p hp hp' hab hr) (by positivity)
  rw [← mul_div_assoc, div_le_iff₀ hq, mul_comm (cornerSum p a b), cornerSum, Finset.mul_sum]
  refine le_trans (le_of_eq ?_) (four_times (lad_corner_card hab) he)
  unfold c
  ring

open scoped Classical in
theorem interior_root (hd : 2 ≤ d) (p : unitInterval) (hp : 0 < (p : ℝ))
    (hp' : (p : ℝ) < 1) (hab : a ≠ b) :
    escape p (0 : Vertex d) ∅ *
      (4 * beta d p * ((p : ℝ)^10 * (1 - (p : ℝ))^(14*d-17))) ≤
        interiorSum p a b := by
  let c := (p : ℝ)^10 * (1 - (p : ℝ))^(14*d-17) * (escape p (0 : Vertex d) ∅ * beta d p)
  have hq := sub_pos.mpr hp'
  have he (r : Vertex d) (hr : r ∈ (lad a b).filter (fun z => ¬(z a = 1 ∨ z a = 4))) :
      c ≤ ladderProb p a b r := by
    obtain ⟨hr, hc⟩ := Finset.mem_filter.mp hr
    rw [ladder_probability p hab hr, ite_eq_right hc]
    exact mul_le_mul_of_nonneg_left (ladder_escape_at hd p hp hp' hab hr) (by positivity)
  refine le_trans (le_of_eq ?_) (four_times (lad_interior_card hab) he)
  unfold c
  ring

end

end Sandpile.Density.Shell

end

end Papers.sandpile_density
