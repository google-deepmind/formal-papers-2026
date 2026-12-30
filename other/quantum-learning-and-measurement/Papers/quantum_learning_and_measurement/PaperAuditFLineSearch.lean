/-
Copyright (c) 2026 Brian Mingus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brian Mingus
-/

module
/- Source paper attribution (adapted work):
Brian Mingus, "Universal resource laws for quantum learning and measurement".
Copyright (c) 2026 Brian Mingus. https://doi.org/10.83249/73jk-ax37
Version 1, https://hexagonmath.org/2612.12543v1
Licensed under CC BY 4.0, https://creativecommons.org/licenses/by/4.0/
The paper is provided as is, without warranties, to the extent permitted by law.
See CC BY 4.0 Section 5, https://creativecommons.org/licenses/by/4.0/legalcode.en#s5
Modifications: I adapted the companion proofs to the Lean module system and the
Papers.quantum_learning_and_measurement namespace. See README.md for details.
Companion code (Apache 2.0): https://github.com/mingusb/quantum-learning-and-measurement
-/

public import Papers.quantum_learning_and_measurement.PaperAuditFLineFit

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# What is lost when the location of the line is unknown?

The comparison uses the laboratory half trace distance on both sides.
Only one field label is active. The frequency alternatives are positive
integer multiples of 2π, with a zero spectrum allowed in either problem.
-/

open Filter Topology
noncomputable section
namespace QuantumLearning.Stationary.Lines.Known

open Bands Spectrum Wick Wick.Readout Calibration ProductTest Info Packing
open Operational (clean)

variable {ι : Type} [Fintype ι] {X J : Type} [Fintype J]
  {M s G p q ε : ℝ} {m : ℤ} {N r : ℕ}
  {i : ι} {D : X → Spectrum ι M} {T : Tuning M G}

/-- Abbreviation for `{z : Line // admissible M s z}`. -/
abbrev Site (M s : ℝ) := {z : Line // admissible M s z}

/-- Laboratory calibration on a restricted input family. The output
may be any spectrum in the mass ball. -/
def Succeeds (D : X → Spectrum ι M) (G ε p : ℝ) (r N : ℕ) : Prop :=
  ∃ K, Lab.Plan G D (fun z => Lab.accepted G ε (D z)) r N K ∧ ∀ z, p ≤ K z z

omit [Fintype J] in
private theorem compare [Finite J] (h : Succeeds D G ε p r N) (hq : q < p)
    (u v : J → Site M s) (x y : J → X)
    (hx : ∀ j, D (x j) = spike i (u j).property)
    (hy : ∀ j, D (y j) = spike i (v j).property)
    (hs : ∀ j, 2 * ε < During.distance G (spike i (u j).property) (spike i (v j).property)) :
    ∃ K, Policy (Physical G none) (fun j => Visible.Hit G ε i (u j)) r N K ∧
      ∀ j, 2*q-1 ≤ K (u j).val j - K (v j).val j := by
  let _ := Fintype.ofFinite J
  obtain ⟨L,hL,hp⟩ := h
  rw [Lab.accepted_eq] at hL
  let w := Sum.elim u v
  let a := Sum.elim x y
  have hd (k : J ⊕ J) : D (a k) = spike i (w k).property := by
    cases k with
    | inl j => exact hx j
    | inr j => exact hy j
  have hv (z : X) (Q : Spectrum ι M) : Operational.accepted G ε (D z) Q ∈ Set.Icc (0:ℝ) 1 := by
    unfold Operational.accepted
    split <;> simp
  obtain ⟨W,hW,hg⟩ := hL.enlarge.simulate (x := a) (u := w) hv i hd a (sub_pos.mpr hq)
  have he : (fun j => Operational.accepted G ε (D (a j))) =
      (fun j => Visible.Hit G ε i (w j)) := by
    funext j
    rw [hd]
    rfl
  rw [he] at hW
  have hh (j : J ⊕ J) : q ≤ W (w j).val j := by linarith only [hg j, hp (a j)]
  refine ⟨_,hW.observe (@Sum.inl J J),fun j => ?_⟩
  have ht := hW.disjoint (.inl j) (.inr j) (Visible.Hit.exclusive (hs j)) (v j).val
  have hl : q ≤ W (u j).val (.inl j) := hh (.inl j)
  have hr : q ≤ W (v j).val (.inr j) := hh (.inr j)
  change 2*q-1 ≤ W (u j).val (.inl j) - W (v j).val (.inl j)
  linarith only [hl,hr,ht]

/-- The frequency is fixed and known. Even arbitrary adaptive laboratory
plans pay the inverse quadratic price at a fixed positive power. -/
theorem known_lower (T : Tuning M G) (hm : 0 < m) (hp : 1 / 2 < q) (hq : q < p)
    {a : ℝ} (ha : 0 < a) (ha' : admissible M s (m, a))
    (hb : admissible M s (m, a + multiplier T * ε)) (he : 0 < ε)
    (h : Succeeds (model (M := M) (s := s) (m := m) i) G ε p r N) :
    a ≤ shiftFactor T q * N * ε^2 := by
  obtain ⟨_,P,gap⟩ := compare h hq (fun _ : Unit => ⟨_,ha'⟩) (fun _ => ⟨_,hb⟩)
    (fun _ => ⟨_,ha'⟩) (fun _ => ⟨_,hb⟩) (i := i) (fun _ => rfl) (fun _ => rfl)
    (fun _ => Visible.separation_same T i ha' hb hm he (by linarith))
  have hδ : 0 < 2*q-1 := by linarith
  have hh := single_pair P hm ha (le_add_of_nonneg_right (mul_pos (multiplier_pos T) he).le)
    hb.mass (fun _ => Visible.Hit.valid _ _ _ _) hδ.le (gap ())
  apply le_of_mul_le_mul_right _ (pow_pos hδ 2)
  refine hh.trans_eq ?_
  unfold shiftFactor access
  field_simp
  ring

/-- Abbreviation for `{z : Site M s // z.val = quiet ∨ 0 < z.val.1}`. -/
abbrev Unknown (M s : ℝ) := {z : Site M s // z.val = quiet ∨ 0 < z.val.1}

/-- `family` is given by `spike i z.val.property`. -/
def family (i : ι) (z : Unknown M s) : Spectrum ι M := spike i z.val.property

/-- The unknown-location problem already incurs the scan bound on
this one-line family. No simultaneous multi-line models are needed. -/
theorem scan_lower {k : ℕ} (hk : Packing T s ε k) (hp : 1 / 2 < q) (hq : q < p)
    (h : Succeeds (family (M := M) (s := s) i) G ε p r N) :
    extent s ε / ε ≤ searchCost T s q * N := by
  let z : Unknown M s := ⟨⟨quiet,admissible_quiet s hk.mass.le⟩,Or.inl rfl⟩
  let w : Fin k → Unknown M s := fun j => ⟨⟨_,hk.lines j⟩,Or.inr (grid_positive j)⟩
  obtain ⟨_,P,gap⟩ := compare h hq (fun _ => z.val) (fun j => (w j).val)
    (fun _ => z) w (i := i) (fun _ => rfl) (fun _ => rfl)
    (fun j => Visible.separation_distinct T i (admissible_quiet s hk.mass.le) (hk.lines j)
      (grid_positive j) le_rfl (grid_positive j).ne hk.accuracy le_rfl)
  have hδ : 0 < 2*q-1 := by linarith
  have hh := search P (grid_located k)
    ⟨(mul_pos (multiplier_pos T) hk.accuracy).le,hk.unit⟩
    (fun _ => Visible.Hit.valid _ _ _ _) hδ.le gap
  rw [Fintype.card_fin,access,mul_one] at hh
  have h₁ := hk.accuracy
  have h₂ := spacing_pos T s
  unfold searchCost
  field_simp
  linarith only [mul_le_mul_of_nonneg_right hk.size (sq_nonneg (2*q-1)),
    mul_le_mul_of_nonneg_left hh h₂.le]


end QuantumLearning.Stationary.Lines.Known
end

end Papers.quantum_learning_and_measurement
