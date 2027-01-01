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

public import Papers.quantum_learning_and_measurement.ResetBridgeGrid

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Reading and combining the quadratures of a selected schedule
-/
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology

noncomputable section
namespace QuantumLearning.Reset

open Archive Records

variable {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
variable {V : Submodule ℝ (Mat n)} {X Y : Mat n} {M : ℕ} {L : Set (List ℕ)}
variable {Z : ℕ → Mat n}

/-- `bitChances` is given by `chance (W (l.get i)) (u i) (l.get i) X`. -/
def bitChances (W : ℕ → Mat n) (l : List ℕ) (u : Fin l.length → ℂ) (X : Mat n)
    (i : Fin l.length) : ℝ := chance (W (l.get i)) (u i) (l.get i) X

/-- `bitLaw` is given by `bitRecord (bitChances W l u X)`. -/
def bitLaw (W : ℕ → Mat n) (l : List ℕ) (u : Fin l.length → ℂ) (X : Mat n) :
    (Fin l.length → Bool) → ℝ :=
  bitRecord (bitChances W l u X)

/-- `gridGuarantee` is given by `12/25 * fringeRate * min (familyNorm L (gridSignal X Y Z))
(9/50)`. -/
def gridGuarantee (L : Set (List ℕ)) (X Y : Mat n) (Z : ℕ → Mat n) : ℝ :=
  12/25 * fringeRate * min (familyNorm L (gridSignal X Y Z)) (9/50)

omit [Nonempty n] in
theorem combine_signs {l : List ℕ} {W : ℕ → Mat n} {u : Fin l.length → ℂ}
    (hx : proc V X) (hy : proc V Y)
    (hw : ∀ i ∈ l, cross V (W i)) (hu : ∀ i, u i * conj (u i) = 1)
    {c : ℝ} {b : ℕ → ℝ} (hc : 0 ≤ c) (hb : ∀ i ∈ l, 0 ≤ b i)
    (h₁ : ∀ j, c * b (l.get j) ≤ |bitChances W l u Y j - bitChances W l u X j|)
    (h₂ : c * pathNorm b l ≤ 1 / 4) :
    ∃ d, Decision d ∧ 12/25 * (c*pathNorm b l) ≤
      avg (bitLaw W l u Y) d - avg (bitLaw W l u X) d := by
  have hi (i : Fin l.length) : l.get i ∈ l := List.mem_iff_get.mpr ⟨i,rfl⟩
  have hp {A : Mat n} (ha : proc V A) (i : Fin l.length) :
      bitChances W l u A i ∈ Set.Icc (0:ℝ) 1 :=
    chance_valid (hw _ (hi i)) (hu i) _ ha
  refine weak_signs (hp hx) (hp hy) h₁ (fun i => mul_nonneg hc (hb _ (hi i)))
    (mul_nonneg hc (path_nonneg _ _)) h₂ ?_
  rw [mul_pow,path_sq,path_index]
  simp only [mul_pow,Finset.mul_sum]

theorem phase_decision (hv : traceless V) (hx : proc V X) (hy : proc V Y)
    (hl : Schedules M L) (hz : onGrid V X Y L Z) :
    ∃ l ∈ L, ∃ t ∈ Set.Icc (0:ℝ) 1,
      let W := fun i => diluteAt (Z i) t
      (∀ i ∈ l, cross V (W i)) ∧
      ∃ (u : Fin l.length → ℂ) (d : (Fin l.length → Bool) → ℝ),
        (∀ i, u i * conj (u i) = 1) ∧ Decision d ∧
        8/45 * min (phaseValue V X Y L) (9/50) ≤ gridGuarantee L X Y Z ∧
        gridGuarantee L X Y Z ≤ avg (bitLaw W l u Y) d - avg (bitLaw W l u X) d := by
  let b := gridSignal X Y Z
  obtain ⟨l,h,he⟩ := (family_greatest hl b).1
  obtain ⟨t,ht,hs⟩ := clip_scale (family_nonneg hl b) (by norm_num : (0:ℝ) ≤ 9/50)
  let W := fun i => diluteAt (Z i) t
  have hc : t * pathNorm b l ≤ 9/50 := by rw [he,hs];exact min_le_right _ _
  have hw := fun i hi => hz.diluted hv hx hy hl h ht hc (i := i) hi
  have hi (i : Fin l.length) : l.get i ∈ l := List.mem_iff_get.mpr ⟨i,rfl⟩
  choose u hu using fun j => (hw _ (hi j)).2
  have h₁ (j : Fin l.length) : (fringeRate*t)*b (l.get j) ≤
      |bitChances W l u Y j - bitChances W l u X j| := by
    rw [mul_assoc]
    exact (hu j).2
  have h₂ : fringeRate*t*pathNorm b l ≤ 1/4 := by
    rw [mul_assoc]
    refine (mul_le_mul_of_nonneg_left hc fringe_rate.1.le).trans ?_
    linarith only [fringe_rate.2]
  obtain ⟨d,hd,hd'⟩ := combine_signs (b := b) (W := W) hx hy (fun i h' => (hw i h').1) (fun i =>
      (hu i).1)
    (mul_nonneg fringe_rate.1.le ht.1) (fun i _ => signal_nonneg _ i (Z i)) h₁ h₂
  refine ⟨l,h,t,ht,fun i h' => (hw i h').1,u,d,fun i => (hu i).1,hd,?_,?_⟩
  · have ha := retained_phase (family_nonneg hl (blockValue V (mid X Y) (Y-X)))
      (hz.family hv hx hy hl).1
    unfold phaseValue gridGuarantee fringeRate
    linarith only [ha]
  · rw [he,mul_assoc fringeRate,hs] at hd'
    change 12/25*fringeRate*min (familyNorm L b) (9/50) ≤ _
    rw [mul_assoc]
    exact hd'

end QuantumLearning.Reset

end

end Papers.quantum_learning_and_measurement
