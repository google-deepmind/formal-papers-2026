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

public import Papers.quantum_learning_and_measurement.ResetBridgeGridRate

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The binary contrast fraction for a fixed coherence lifetime
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology

noncomputable section
namespace QuantumLearning.Reset


namespace Precision

variable {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
variable {V : Submodule ℝ (Mat n)} {X D : Mat n} {M : ℕ}

open Records
variable {L : Set (List ℕ)} {l : List ℕ} {Y : Mat n} {i : ℕ}


theorem measured_rate (hv : traceless V) (hx : proc V X) (hy : proc V Y)
    (hm : 0 < M) (hl : Schedules M L) (hs : l ∈ L) :
    ∃ (Z : ℕ → Mat n) (g : ℕ → ℝ), (∀ i ∈ l, Computed V X Y i (Z i) (g i)) ∧
      (∀ i ∈ l, cross V (Z i)) ∧
      (∀ i ∈ l, rate M g l*duration i ≤ phaseGap i X Y (Z i)) ∧
      0 ≤ rate M g l ∧ rate M g l*pathNorm duration l ≤ 1/4 ∧
      tAll V M X Y / 4 / M ≤ rate M g l := by
  have h (i : ℕ) : ∃ Z g, i ∈ l → Computed V X Y i Z g ∧ cross V Z ∧
      baseGap V i X Y ≤ g ∧ g ≤ phaseGap i X Y Z := by
    by_cases hi : i ∈ l
    · obtain ⟨Z,g,he⟩ := select_block hv hx hy (hl.positive l hs i hi)
      exact ⟨Z,g,fun _ => he⟩
    exact ⟨0,0,fun hh => (hi hh).elim⟩
  choose Z g hg using h
  obtain ⟨ha,hb,hc⟩ := base_bounds hv hx hy hm
  have hp : 0 < (M:ℝ) := Nat.cast_pos.mpr hm
  have hlow (i : ℕ) (hi : i ∈ l) : baseGap V M X Y / M ≤ g i / i :=
    (base_grows hv hx hy (hl.positive _ hs _ hi) (hl.le hs hi)).trans
      (div_le_div_of_nonneg_right (hg i hi).2.2.1 (Nat.cast_nonneg _))
  obtain ⟨h₁,h₂,h₃⟩ := rate_bounds (div_le_div_of_nonneg_right hb hp.le)
    (hl.positive l hs) hlow
  have hr := (div_nonneg ha hp.le).trans h₁
  refine ⟨Z,g,fun i hi => (hg i hi).1,fun i hi => (hg i hi).2.1,
    fun i hi => (h₃ i hi).trans (hg i hi).2.2.2,hr,?_,
    (div_le_div_of_nonneg_right hc hp.le).trans h₁⟩
  have hs' : pathNorm duration l ≤ M :=
    (path_lengths l).trans_eq (congrArg (Nat.cast (R := ℝ)) (hl.total l hs))
  exact (mul_le_mul_of_nonneg_left hs' hr).trans ((le_div_iff₀ hp).mp h₂)

theorem computed_bits (hv : traceless V) (hx : proc V X) (hy : proc V Y)
    (hm : 0 < M) (hl : Schedules M L) (hs : l ∈ L) :
    ∃ (Z : ℕ → Mat n) (g : ℕ → ℝ) (u : Fin l.length → ℂ)
      (d : (Fin l.length → Bool) → ℝ),
      (∀ i ∈ l, Computed V X Y i (Z i) (g i)) ∧ (∀ i ∈ l, cross V (Z i)) ∧
      (∀ i, u i * conj (u i) = 1) ∧ Decision d ∧
      3/25 * (pathNorm duration l / M) * tAll V M X Y ≤
        12/25 * (rate M g l * pathNorm duration l) ∧
      12/25 * (rate M g l * pathNorm duration l) ≤
        avg (bitLaw Z l u Y) d - avg (bitLaw Z l u X) d := by
  obtain ⟨Z,g,hc,hz,hgap,hr,ht,hb⟩ := measured_rate hv hx hy hm hl hs
  choose u hu he using fun j : Fin l.length => chance_optimal X Y (Z (l.get j)) (l.get j)
  have h (j : Fin l.length) :
      rate M g l * duration (l.get j) ≤ |bitChances Z l u Y j-bitChances Z l u X j| := by
    exact ((hgap _ (List.mem_iff_get.mpr ⟨j,rfl⟩)).trans_eq (he j).symm).trans (le_abs_self _)
  obtain ⟨d,hd,hw⟩ := combine_signs hx hy hz hu hr (fun i _ => Nat.cast_nonneg i) h ht
  refine ⟨Z,g,u,d,hc,hz,hu,hd,?_,hw⟩
  have hp := mul_le_mul_of_nonneg_right hb (path_nonneg duration l)
  exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left hp (by norm_num : (0:ℝ) ≤ 12/25))

theorem hardware_binary (hv : traceless V) (hx : proc V X) (hy : proc V Y)
    (hm : 0 < M) (hl : Schedules M L) :
    ∃ p, Small V M L p ∧ 3/25 * (Real.sqrt (weight L)/M) * tAll V M X Y ≤ p Y-p X ∧
      p Y-p X ≤ archiveValue V L X Y := by
  obtain ⟨l,hs,_,he⟩ := choose_long hl
  obtain ⟨Z,_,u,d,_,hz,hu,hd,hg,hb⟩ := computed_bits hv hx hy hm hl hs
  have hp := Small.phase (M := M) hs hz hu hd
  rw [he] at hg hb
  exact ⟨_,hp,hg.trans hb,(le_abs_self _).trans
    (le_csSup (archive_bdd hx hy) (hp.member hl hx hy))⟩

open QuantumLearning.CombFactor

theorem hardware_contrast {d : List Port} {c₀ c₁ : Circuit d} {z₀ z₁ : ℂ}
    (ha : inputDim d ≠ 0) (ho : outputDim d ≠ 0)
    (h₀ : c₀.ValidAt z₀) (h₁ : c₁.ValidAt z₁) (hm : 0 < M) (hl : Schedules M L) :
    ∃ q, Physical d M L q ∧
      3/25 * (Real.sqrt (weight L)/M) * tAll (portSpace d) M (c₀.scaled z₀) (c₁.scaled z₁) ≤
        q c₁ z₁-q c₀ z₀ := by
  let _ := history_nonempty d ha ho
  obtain ⟨p,hp,hb,_⟩ := hardware_binary (portSpace_traceless d) (c₀.physical _ h₀) (c₁.physical _
      h₁)
    hm hl
  obtain ⟨q,hq,he⟩ := hp.realized ha ho
  exact ⟨q,hq,by rwa [he _ _ h₁,he _ _ h₀]⟩

end Precision
end QuantumLearning.Reset

end

end Papers.quantum_learning_and_measurement
