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

public import Papers.quantum_learning_and_measurement.ResetBridgeRecursion
public import Papers.quantum_learning_and_measurement.StopBridgeSimultaneous
public import Mathlib.Topology.Semicontinuity.Basic

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-! F43 D211. Compress an integral mixture of instructions.
A finite measure may include continuous outcomes and atoms in the same split. -/

open MeasureTheory QuantumLearning.GatePair
open Phase.Certification.Integrated.Sampling
noncomputable section
namespace QuantumLearning.PaperAudit.Middle.Instructions

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {P : Ω → Gram} {G : Gram} {v : Ω → ℝ} {m : Menu}
  {next : Fin m.L → Tree} {a d : Bool}

private theorem sample_gram {good : Ω → Prop} (hag : ∀ᵐ x ∂μ, good x)
    (hi : Integrable v μ)
    (ha : Integrable (fun x => (P x).a) μ)
    (hb : Integrable (fun x => (P x).b) μ)
    (hc : Integrable (fun x => (P x).c) μ) :
    ∃ (n : ℕ) (b : Fin n → Ω) (w : Fin n → ℝ),
      (∀ i, good (b i)) ∧ (∀ i, 0 ≤ w i) ∧
      (∑ i, w i * v (b i)) = ∫ x, v x ∂μ ∧
      (∑ i, w i * (P (b i)).a) = ∫ x, (P x).a ∂μ ∧
      (∑ i, w i * (P (b i)).b) = ∫ x, (P x).b ∂μ ∧
      (∑ i, w i * (P (b i)).c) = ∫ x, (P x).c ∂μ := by
  let H : Fin 3 → Ω → ℝ := ![fun x => (P x).a,fun x => (P x).b,fun x => (P x).c]
  have hh : ∀ i, Integrable (H i) μ := by
    intro i
    fin_cases i
    · exact ha
    · exact hb
    · exact hc
  obtain ⟨n,b,w,hg,hw,_,hv,h⟩ := simultaneous hag hi hh
  exact ⟨n,b,w,hg,hw,hv,h 0,h 1,h 2⟩

/-- The two diagonal masses are exact. The integral of overlap moduli
may exceed the modulus of the incoming overlap. No normalization is
required at zero-mass instructions. -/
theorem mixture_bound
    (ha : Integrable (fun x => (P x).a) μ)
    (hb : Integrable (fun x => (P x).b) μ)
    (hc : Integrable (fun x => (P x).c) μ)
    (hi : Integrable v μ)
    (hA : G.a = ∫ x, (P x).a ∂μ)
    (hB : G.b = ∫ x, (P x).b ∂μ)
    (hC : G.c ≤ ∫ x, (P x).c ∂μ)
    (hv : ∀ᵐ x ∂μ, ∃ u, v x ≤ u ∧ Continue a d m (fun j => (next j).returns a d) (P x) u) :
    (∫ x, v x ∂μ) ≤ (QuantumLearning.GatePair.Tree.node m next).value a d G := by
  obtain ⟨n,b,w,hg,hw,he,ha',hb',hc'⟩ := sample_gram hv hi ha hb hc
  let R := fun i => (P (b i)).scale (w i) (hw i)
  have hr : G.Relaxed R :=
    ⟨hA.trans ha'.symm,hB.trans hb'.symm,hC.trans_eq hc'.symm⟩
  choose u hu hg' using hg
  have hf : Good (Continue a d m (fun j => (next j).returns a d)) :=
    Good.next _ _ fun j => (next j).good _ _
  have hs (i) : Continue a d m (fun j => (next j).returns a d) (R i) (w i * u i) :=
    hf.scale (hw i) (hg' i)
  choose p y hp hy hy' using hs
  rw [← he]
  refine le_trans ?_ (Tree.arbitrary (a := a) (next := next) (p := p) hr hp)
  refine Finset.sum_le_sum fun i _ => ?_
  refine ((mul_le_mul_of_nonneg_left (hu i) (hw i)).trans_eq (hy' i)).trans ?_
  exact Finset.sum_le_sum fun j _ => ((next j).attains a d _).2 (hy i j)

theorem three_labels
    (ha : Integrable (fun x => (P x).a) μ)
    (hb : Integrable (fun x => (P x).b) μ)
    (hc : Integrable (fun x => (P x).c) μ)
    (hi : Integrable v μ)
    (hA : G.a = ∫ x, (P x).a ∂μ)
    (hB : G.b = ∫ x, (P x).b ∂μ)
    (hC : G.c ≤ ∫ x, (P x).c ∂μ)
    (hv : ∀ᵐ x ∂μ, ∃ p : m.Path, Restrict d m.allowed p.stop ∧
      v x ≤ Tree.after next a d (P x) p) :
    ∃ (Q : Fin 3 → Gram) (p : Fin 3 → m.Path), G.Parts Q ∧
      (∀ i, Restrict d m.allowed (p i).stop) ∧
      (∫ x, v x ∂μ) ≤ ∑ i, Tree.after next a d (Q i) (p i) := by
  obtain ⟨Q,p,hQ,hp,he⟩ := Tree.recursion m next a d G
  refine ⟨Q,p,hQ,hp,le_trans ?_ he.le⟩
  apply mixture_bound ha hb hc hi hA hB hC
  filter_upwards [hv] with x hx
  obtain ⟨q,hq,hv'⟩ := hx
  exact ⟨_,hv',Tree.after_return next (P x) hq⟩

/-- Compactness is needed only on a bounded interval of input traces
around the current Gram matrix. -/
theorem upper_semicontinuous (T : QuantumLearning.GatePair.Tree) (a d : Bool) :
    UpperSemicontinuous (T.value a d) := by
  intro H r hr
  let C := graphAt (T.returns a d) (H.mass+1) ∩ {x : Gram × ℝ | r ≤ x.2}
  have hC : IsCompact C := (T.compact a d _).inter_right
    (isClosed_le continuous_const continuous_snd)
  have hH : H ∈ (Prod.fst '' C)ᶜ := by
    rintro ⟨⟨x,u⟩,hx,hx'⟩
    change x = H at hx'
    subst x
    exact hr.not_ge (hx.2.trans ((T.attains a d H).2 hx.1.2))
  have hnot := (hC.image continuous_fst).isClosed.isOpen_compl.mem_nhds hH
  have hmass := Gram.cm.continuousAt (x := H) |>.eventually
    (gt_mem_nhds (show H.mass < H.mass+1 by linarith))
  filter_upwards [hnot,hmass] with J hJ hJ'
  exact lt_of_not_ge fun he => hJ ⟨(J,T.value a d J),⟨⟨hJ'.le,(T.attains a d J).1⟩,he⟩,rfl⟩


end QuantumLearning.PaperAudit.Middle.Instructions
end

end Papers.quantum_learning_and_measurement
