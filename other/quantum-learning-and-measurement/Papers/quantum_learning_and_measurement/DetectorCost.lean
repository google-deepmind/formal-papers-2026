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

public import Papers.quantum_learning_and_measurement.DetectorSpace
public import Papers.quantum_learning_and_measurement.PulsePhysical

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-! Exact minimum in the closure of the detuning model. The lower
bound allows changing devices and pointwise convergence. The achieving
sequence uses one additional level, one fixed instrument, rank one
slopes, and uniform convergence. -/

noncomputable section
namespace QuantumLearning.Detector
open Filter Topology Real MeasureTheory
open QuantumLearning.Band QuantumLearning.Band.Register QuantumLearning.Pulse
open scoped InnerProductSpace

variable {ι : Type} [Fintype ι] {p : ι → ℝ} {q : ι → ℝ → ℝ}

/-- A single admissible experiment with its actual cost. -/
def Implements (p : ι → ℝ) (q : ι → ℝ → ℝ) (c : ℝ) : Prop :=
  ∃ (U W : Type) (_ : NormedAddCommGroup U) (_ : InnerProductSpace ℂ U)
      (_ : CompleteSpace U) (_ : NormedAddCommGroup W) (_ : InnerProductSpace ℂ W)
      (d : Dynamics U) (e w : ℝ → U) (u : U) (ξ : ℂ → ℝ → U) (m : ι → U →L[ℂ] W),
    d.Reference e w u ∧ d.Solution ξ u ∧ Instrument m ∧
    law m (e d.T) = p ∧ d.records ξ m = q ∧ d.cost w = c

/-- `Costs` has type `Set ENNReal` in the companion construction. -/
def Costs (p : ι → ℝ) (q : ι → ℝ → ℝ) : Set ENNReal :=
  {r | ∃ (P : ℕ → ι → ℝ) (Q : ℕ → ι → ℝ → ℝ) (E : ℕ → ℝ),
      (∀ n, Implements (P n) (Q n) (E n)) ∧
      (∀ i, Tendsto (fun n => P n i) atTop (𝓝 (p i))) ∧
      (∀ i x, Tendsto (fun n => Q n i x) atTop (𝓝 (q i x))) ∧
      liminf (fun n => ENNReal.ofReal (E n)) atTop = r}

theorem Implements.certificate {c : ℝ} (hc : Implements p q c) :
    ∃ f, Laws p q ∧ Readout f p c ∧ ∀ i x, ‖f i (edge x)‖^2 ≤ p i * q i x := by
  obtain ⟨U,W,hu,hi,hc,hw,hj,d,e,w,u,ξ,m,F,S,M,rfl,rfl,rfl⟩ := hc
  exact ⟨_,F.laws S M,F.readout S M,d.amplitudes_bound ξ e m⟩

theorem converse {r : ENNReal} (h : r ∈ Costs p q) : targetCost p q ≤ r := by
  obtain ⟨P,Q,E,he,hp,hq,rfl⟩ := h
  choose f L R hb using fun n => (he n).certificate
  have hl := entropy_closure L R hb hp hq
  simp_rw [ENNReal.ofReal_mul (show 0 ≤ 2*π by positivity)] at hl
  rw [ENNReal.liminf_const_mul_of_ne_top ENNReal.ofReal_ne_top] at hl
  have hn : ENNReal.ofReal (2*π) ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (by positivity)
  exact (ENNReal.div_le_iff' hn ENNReal.ofReal_ne_top).mpr hl

open scoped Classical in
/-- A restrictive subclass of physical implementations. A single added
level, fixed readout, finite exposures, exact reference, rank-one slopes
and finite scheduled pulses suffice. Both limits are genuine limits. -/
def PulseCosts (p : ι → ℝ) (q : ι → ℝ → ℝ) : Set ENNReal :=
  {c | ∃ (j : ι) (D : ℕ → Dynamics (DeviceSpace ι))
      (b : ℕ → RegisterSpace ι) (r : ℕ → ℝ → DeviceSpace ι)
      (ψ : ℕ → ℂ → ℝ → DeviceSpace ι),
    (∀ n, Scheduled embed (level ι) level_unit (b n) (D n) (r n)) ∧
    (∀ n, (D n).Reference (fun _ => embed (b n)) (r n) (embed (b n))) ∧
    (∀ n, (D n).Solution (ψ n) (embed (b n))) ∧
    (∀ n t, (D n).G t = InnerProductSpace.rankOne ℂ (level ι) (level ι)) ∧
    (∀ n i, law (port j) (embed (b n)) i = p i) ∧
    TendstoUniformly (fun n (a : ι × ℝ) => (D n).records (ψ n) (port j) a.1 a.2)
      (fun a => q a.1 a.2) atTop ∧
    Tendsto (fun n => ENNReal.ofReal ((D n).cost (r n))) atTop (𝓝 c)}

theorem subset : PulseCosts p q ⊆ Costs p q := by
  classical
  rintro c ⟨j,d,v,b,ψ,_,F,S,_,hp,hu,hc⟩
  refine ⟨fun _ => p,fun n => (d n).records (ψ n) (port j),fun n => (d n).cost (b n),
    fun n => ?_,fun _ => tendsto_const_nhds,fun i x => hu.tendsto_at (i,x),hc.liminf_eq⟩
  exact ⟨DeviceSpace ι,Branch,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,d n,_,_,_,_,_,F n,S n,Register.complete j,funext (hp n),rfl,rfl⟩

theorem construction (L : Laws p q)
    (haxis : ∀ i, Tendsto (q i) (cocompact ℝ) (𝓝 (p i))) :
    targetCost p q ∈ PulseCosts p q := by
  classical
  have hn : Nonempty ι := by
    by_contra he
    have hi := not_nonempty_iff.mp he
    simpa using L.p1
  obtain ⟨j⟩ := hn
  exact ⟨j,physical_synthesis_pulses L haxis embed (level ι) level_unit level_left
    (port j) (Register.complete j) (port_embedded j)⟩

/-- Exact detector law with matching converses and construction. The
formula is valid for infinite cost and allows all support patterns. -/
theorem exact_cost (L : Laws p q)
    (haxis : ∀ i, Tendsto (q i) (cocompact ℝ) (𝓝 (p i))) :
    IsLeast (Costs p q) (targetCost p q) ∧ IsLeast (PulseCosts p q) (targetCost p q) := by
  have hc := construction L haxis
  exact ⟨⟨subset hc,fun _ h => converse h⟩,hc,fun _ h => converse (subset h)⟩

theorem detector_law (L : Laws p q)
    (haxis : ∀ i, Tendsto (q i) (cocompact ℝ) (𝓝 (p i))) :
    sInf (Costs p q) = (∫⁻ x : ℝ, entropy p (fun i => q i x)) / ENNReal.ofReal (2*π) ∧
    sInf (PulseCosts p q) = sInf (Costs p q) := by
  obtain ⟨h1,h2⟩ := exact_cost L haxis
  exact ⟨h1.csInf_eq,h2.csInf_eq.trans h1.csInf_eq.symm⟩

end QuantumLearning.Detector
end

end Papers.quantum_learning_and_measurement
