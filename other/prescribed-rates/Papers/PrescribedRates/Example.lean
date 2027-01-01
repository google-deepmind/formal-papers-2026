/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Three distances at prescribed rates (v1, December 2026).
   Ryan Duff, research direction. OpenAI Codex developed the arguments, proofs and text.
   https://github.com/flyryan/three-body-lean/releases/tag/prescribed-rates-v1
   Source text under CC BY 4.0 where applicable, without warranties.
   https://creativecommons.org/licenses/by/4.0/
   Changes: Lean 4 formalization, including adaptation of the companion proof
   in flyryan/three-body-lean at 8f22ebf4. See README.md. No endorsement implied.
-/

public import Papers.PrescribedRates.Main

/-!
# A fifth derivative that distinguishes two complete motions

At the coordinate unit vectors reverse the rotation with axis (0, 1, 2).
The three radial products vanish. The squared speeds of the edges are
9s², 9s² and 6s², so the three rows do not coincide.
-/

@[expose] public section
noncomputable section
open Set
open scoped RealInnerProductSpace

namespace Papers.PrescribedRates.Example

open Space Space.Sides

/-- The three coordinate unit vectors, in order. -/
def points : Triple3 := (!₂[1, 0, 0], !₂[0, 1, 0], !₂[0, 0, 1])

/-- The velocities in the example on page 5. -/
def spin (s : ℝ) : Triple3 :=
  let w : E := !₂[0, 1, 2]
  (s • Turn.cross w points.1, s • Turn.cross w points.2.1, s • Turn.cross w points.2.2)

lemma ordinary : Sundman.ordinary points := by
  have nz {x : E} (h : ‖x‖ ^ 2 = 2) : x ≠ 0 := by
    intro e
    norm_num [e] at h
  apply (ordinary_edges _).mpr
  refine ⟨nz ?_, nz ?_, nz ?_⟩ <;> norm_num [points, norm3]

lemma triangle : Equilateral points := by
  norm_num [points, Equilateral, norm3]

lemma readings (s : ℝ) :
    rows points (spin s) = ((2, 0, 9 * s ^ 2), (2, 0, 9 * s ^ 2), (2, 0, 6 * s ^ 2)) ∧
      skew points (spin s) = -6 * s ∧ Turn.rates points (spin s) = (0, 0, 0) := by
  norm_num [points, spin, a, b, c, rows, data, dot3, norm3, skew, Turn.rates, Turn.cross]
  ring_nf
  simp

lemma fast (M : Masses) {d s : ℝ} (hd : 0 < d) (hi : 2 * d < Scatter.gap points)
    (hs : (d + 2 * Scatter.cost M d) ^ 2 ≤ s ^ 2) :
    Scatter.Swift M d points (spin s) := by
  have r := (readings s).1
  simp only [rows, data, Prod.mk.injEq, real_inner_self_eq_norm_sq] at r
  simp only [Scatter.gap, lt_min_iff] at hi
  have speed (k : ℝ) (hk : 2 ≤ k) :
      2 * (d + 2 * Scatter.cost M d) ^ 2 + (0 / d) ^ 2 ≤ k * s ^ 2 := by
    simpa using (mul_le_mul_of_nonneg_left hs (show (0 : ℝ) ≤ 2 by norm_num)).trans
      (mul_le_mul_of_nonneg_right hk (sq_nonneg _))
  refine ⟨hd, ⟨hi.1, ?_⟩, ⟨hi.2.1, ?_⟩, ⟨hi.2.2, ?_⟩⟩
  · rw [r.1.2.1, r.1.2.2]
    exact speed 9 (by norm_num)
  · rw [r.2.1.2.1, r.2.1.2.2]
    exact speed 9 (by norm_num)
  · rw [r.2.2.2.1, r.2.2.2.2]
    exact speed 6 (by norm_num)

/-- For any positive angular scale the two solutions first differ at order five. -/
theorem fifth {M : Masses} {s : ℝ} {D F : Set ℝ} {f g : ℝ → Triple3} (hs : 0 < s)
    (H : MaximalFlight M points (spin s) D f)
    (K : MaximalFlight M points (spin (-s)) F g) :
    sample 1 f = (0, 0, 0) ∧ sample 1 g = (0, 0, 0) ∧
      (∀ i < 5, sample i f = sample i g) ∧ sample 5 f ≠ sample 5 g := by
  have zero (r : ℝ) : Turn.rates points (spin r) = radial points (0, 0, 0) := by
    simp only [(readings r).2.2, radial, mul_zero]
  have same : rows points (spin s) = rows points (spin (-s)) := by
    rw [(readings s).1, (readings (-s)).1, neg_sq]
  have lower := until_last (not_flat ordinary triangle) H K ordinary same
  have h : Level (Turn.rates points (spin s)) := by rw [(readings s).2.2]; exact ⟨rfl, rfl⟩
  rw [order_equilateral ordinary triangle, ite_eq_left h] at lower
  have l := samples_iff.mpr lower
  refine ⟨(rates_iff H ordinary).mp (zero s), (rates_iff K ordinary).mp (zero (-s)),
    fun i hi => l i (by omega), ?_⟩
  intro eq
  have hist := (five H K ordinary ordinary).mp (samples_iff.mp (by
    intro i hi
    rcases hi.eq_or_lt with rfl | hi
    · exact eq
    exact l i (by omega)))
  rcases ((inputs H K ordinary ordinary).mpr hist).2 with e | u
  · rw [(readings s).2.1, (readings (-s)).2.1] at e
    linarith
  · have e := congrArg (fun t => t.2.2) u.2
    rw [(readings s).1] at e
    change 9 * s ^ 2 = 6 * s ^ 2 at e
    linarith [sq_pos_of_pos hs]

/-- For every permitted gap the two opposite spins can be chosen fast enough
to give the whole-line example of Section 4. -/
theorem complete (M : Masses) {d : ℝ} (hd : 0 < d) (hi : 2 * d < Scatter.gap points) :
    ∃ s : ℝ, 0 < s ∧ ∃ f g, MaximalFlight M points (spin s) univ f ∧
      MaximalFlight M points (spin (-s)) univ g ∧
      (∀ t, d * (1 + |t|) < Scatter.gap (f t)) ∧
      (∀ t, d * (1 + |t|) < Scatter.gap (g t)) ∧
      sample 1 f = (0, 0, 0) ∧ sample 1 g = (0, 0, 0) ∧
      (∀ i < 5, sample i f = sample i g) ∧ sample 5 f ≠ sample 5 g := by
  let s := d + 2 * Scatter.cost M d
  have hs : 0 < s := add_pos_of_pos_of_nonneg hd (by have := Scatter.nonneg M d; positivity)
  obtain ⟨f, H, hf⟩ := (fast M (s := s) hd hi le_rfl).motion
  obtain ⟨g, K, hg⟩ := (fast M (s := -s) hd hi (by rw [neg_sq])).motion
  exact ⟨s, hs, f, g, H, K, hf, hg, fifth hs H K⟩

lemma zero_compatible (P : Triple3) : Compatible P 0 := by
  intro t _
  simp [radial]

/-- All four rows of the table have admissible data. By sharpness each
such datum has two complete witnesses, for every choice of masses. -/
theorem all_orders {k : ℕ} (lo : 2 ≤ k) (hi : k ≤ 5) :
    ∃ P s, Sundman.ordinary P ∧ Compatible P s ∧ requiredOrder P s = k := by
  have nz {x : E} {a : ℝ} (h : ‖x‖ ^ 2 = a) (ha : 0 < a) : x ≠ 0 := by
    intro e
    rw [← h, e] at ha
    norm_num at ha
  have cases' : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
  rcases cases' with rfl | rfl | rfl | rfl
  · let p : Triple3 := (0, !₂[1, 0, 0], !₂[2, 0, 0])
    have col : Collinear p := by
      refine ⟨1, ?_⟩
      ext i
      fin_cases i <;> norm_num [a, b, p]
    refine ⟨p, 0, (ordinary_edges p).mpr ?_, zero_compatible p, ?_⟩
    · refine ⟨nz (a := 1) ?_ (by norm_num), nz (a := 1) ?_ (by norm_num),
        nz (a := 4) ?_ (by norm_num)⟩ <;> norm_num [p, norm3]
    simp [requiredOrder, col]
  · let p : Triple3 := (0, !₂[1, 0, 0], !₂[0, 1, 0])
    have off : ¬Collinear p := by
      rintro ⟨t, e⟩
      have := congrArg (fun v => v 1) e
      norm_num [p, a, b] at this
    have uneven : ¬Equilateral p := by norm_num [p, Equilateral, norm3]
    refine ⟨p, 0, (ordinary_edges p).mpr ?_, zero_compatible p, ?_⟩
    · refine ⟨nz (a := 1) ?_ (by norm_num), nz (a := 2) ?_ (by norm_num),
        nz (a := 1) ?_ (by norm_num)⟩ <;> norm_num [p, norm3]
    simp [requiredOrder, off, uneven]
  · refine ⟨points, (0, 0, 1), ordinary, ?_, ?_⟩
    · exact fun t e => (not_flat ordinary triangle ⟨t, e⟩).elim
    simp [requiredOrder, not_flat ordinary triangle, triangle, Level]
  exact ⟨points, 0, ordinary, zero_compatible points, by
    simp [requiredOrder, not_flat ordinary triangle, triangle, Level]⟩

end Papers.PrescribedRates.Example
end
end
