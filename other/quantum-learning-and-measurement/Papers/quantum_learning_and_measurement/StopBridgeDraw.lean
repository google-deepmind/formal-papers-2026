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

public import Papers.quantum_learning_and_measurement.StopBridgeTag

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# From a finite POVM to an observed classical branch

The instrument leaves one scalar degree of freedom. Reading each
duration branch this way allows further independent experiments with
the observed duration kept as a tag in the record.
-/

open Matrix Phase Phase.Metrology Finset
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker

noncomputable section
namespace QuantumLearning.StopBridge

variable {ι α : Type} [Fintype ι] [Fintype α] [DecidableEq α]

theorem POVM.instrument {H : ι → Mat α} (h : POVM H) :
    ∃ C : ι → Operation α Unit, Complete C ∧ ∀ i (X : Mat α), X.PosSemidef →
      (C i).push X = rp (H i) X • (1 : Mat Unit) := by
  choose B hb using fun i => CStarAlgebra.nonneg_iff_eq_star_mul_self.mp
    (h.positive i).nonneg
  let M (i : ι) (k : α) : Matrix Unit α ℂ := Matrix.of fun _ j => B i k j
  let C (i : ι) : Operation α Unit := ⟨α,inferInstance,M i⟩
  have he (i) : (C i).pull 1 = H i := by
    rw [hb i,star_eq_conjTranspose]
    ext a b
    change (∑ k : α, (M i k)ᴴ * (1 : Mat Unit) * M i k) a b = _
    simp [Matrix.sum_apply,Matrix.mul_apply,M]
  refine ⟨C,?_,fun i X hx => ?_⟩
  · simp only [Complete,he,h.total]
  have ht := (C i).trace_push X
  rw [he,← trace_real (h.positive i).isHermitian hx.isHermitian] at ht
  ext ⟨⟩ ⟨⟩
  simpa [trace,Complex.real_smul] using ht

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {T : Layout E} {X : E → Mat α}
  {A : ι → Type} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
  {Ω : ι → Type} [∀ i, Fintype (Ω i)] {R : ∀ i, Ω i → E → ℝ}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem merge_tags [DecidableEq (Σ i, Ω i)] (R : ∀ i, Ω i → E → ℝ) :
    marginal (fun i => relabel (Sigma.mk i) (R i)) =
      (fun y : Σ i, Ω i => R y.1 y.2) := by
  funext y x
  simp only [marginal,relabel]
  rw [← Fintype.sum_sigma (fun z : Σ i, Ω i => if z = y then R z.1 z.2 x else 0)]
  simp

theorem Archive.process_tag {C : ∀ i, Operation α (A i)}
    (hc : Complete C) (hn : ∀ i, Archive (Ω i) T ((C i).push ∘ X) (R i)) :
    Archive (Σ i, Ω i) T X (fun y x => R y.1 y.2 x) := by
  classical
  rw [← merge_tags R]
  exact .process hc fun i => (hn i).relabel (Sigma.mk i)

theorem Archive.step_tag {b : Block E} {B : Fin b.count → Type}
    [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)]
    {C : ∀ i, Operation (b.rows i) (B i)} {child : Fin b.count → Layout E}
    {Ψ : Fin b.count → Type} [∀ i, Fintype (Ψ i)] {P : ∀ i, Ψ i → E → ℝ}
    (hc : Prefix b.grid b.slice C)
    (hn : ∀ i, Archive (Ψ i) (child i) (fun x => X x ⊗ₖ b.output C i x) (P i)) :
    Archive (Σ i, Ψ i) (.node b child) X (fun y x => P y.1 y.2 x) := by
  classical
  rw [← merge_tags P]
  exact .step hc fun i => (hn i).relabel (Sigma.mk i)

theorem Archive.read_continue {H : ι → Mat α} (hh : POVM H) (hx : ∀ x, (X x).PosSemidef)
    (hn : ∀ i, Starts T (R i)) :
    Archive (Σ i, Ω i) T X (fun y x => rp (H y.1) (X x) * R y.1 y.2 x) := by
  obtain ⟨C,hc,he⟩ := hh.instrument
  apply Archive.process_tag (R := fun i z x => rp (H i) (X x) * R i z x) hc
  intro i
  rw [show (C i).push ∘ X = fun x => rp (H i) (X x) • (1 : Mat Unit) from
    funext fun x => he i _ (hx x)]
  exact Archive.scale (hn i) _

theorem Starts.mix {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (ht : ∑ i, p i = 1)
    (hn : ∀ i, Starts T (R i)) :
    Starts T (fun y : Σ i, Ω i => fun x => p y.1 * R y.1 y.2 x) := by
  let H := fun i => p i • (1 : Mat Unit)
  have hh : POVM H := ⟨fun i => PosSemidef.one.smul (hp i),by
    rw [show H = _ from rfl,← Finset.sum_smul,ht,one_smul]⟩
  have he (i) : rp (H i) 1 = p i := by simp [H,rp,trace_smul,Complex.real_smul]
  simpa only [Starts,he] using Archive.read_continue (X := fun _ => (1 : Mat Unit))
    hh (fun _ => PosSemidef.one) hn


end QuantumLearning.StopBridge
end

end Papers.quantum_learning_and_measurement
