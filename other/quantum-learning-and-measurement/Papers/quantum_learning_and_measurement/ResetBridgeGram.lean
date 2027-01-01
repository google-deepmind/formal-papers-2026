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

public import Papers.quantum_learning_and_measurement.GatePairTree

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Topology and compact bounded-trace sets of binary Gram matrices
-/

open Matrix Phase Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace QuantumLearning.GatePair


namespace Gram

/-- `entries` is given by `(G.a,G.b,G.c)`. -/
def entries (G : Gram) := (G.a,G.b,G.c)

instance : TopologicalSpace Gram := TopologicalSpace.induced entries inferInstance

theorem embedding : Topology.IsEmbedding entries := by
  refine ⟨⟨rfl⟩,?_⟩
  intro G H he
  exact Gram.ext (congrArg Prod.fst he) (congrArg (fun p => p.2.1) he)
    (congrArg (fun p => p.2.2) he)

instance : T2Space Gram := embedding.t2Space

theorem ca : Continuous a := embedding.continuous.fst
theorem cb : Continuous b := embedding.continuous.snd.fst
theorem cc : Continuous c := embedding.continuous.snd.snd
theorem cm : Continuous mass := ca.add cb

variable {X : Type} [TopologicalSpace X] {f g h : X → Gram}

theorem continuous_gram (ha : Continuous fun x => (f x).a)
    (hb : Continuous fun x => (f x).b) (hc : Continuous fun x => (f x).c) :
    Continuous f := embedding.toIsInducing.continuous_iff.mpr (ha.prodMk (hb.prodMk hc))

theorem continuous_keep (r : Bool) : Continuous (fun g : Gram => g.keep r) := by
  cases r
  · exact continuous_gram ca cb ((ca.mul cb).sqrt)
  · exact continuous_id

theorem continuous_schur (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => (f x).schur (g x)) :=
  continuous_gram ((ca.comp hf).mul (ca.comp hg)) ((cb.comp hf).mul (cb.comp hg))
    ((cc.comp hf).mul (cc.comp hg))

theorem continuous_step (γ : Angle) : Continuous (fun g : Gram => g.step γ) :=
  continuous_gram ca cb (continuous_const.max
    ((cc.mul continuous_const).sub (((ca.mul cb).sub (cc.pow 2)).sqrt.mul continuous_const)))

theorem continuous_score (k : ℝ) : Continuous (fun g : Gram => g.score k) :=
  ((cm.pow 2).sub ((continuous_const.mul cc).pow 2)).sqrt

theorem split_closed (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) :
    IsClosed {x | (f x).Split (g x) (h x)} := by
  have he : {x | (f x).Split (g x) (h x)} =
      {x | (f x).a = (g x).a + (h x).a} ∩
      {x | (f x).b = (g x).b + (h x).b} ∩
      {x | (f x).c = (g x).c + (h x).c} :=
    Set.ext fun _ => ⟨fun H => ⟨⟨H.left,H.right⟩,H.cross⟩,
      fun H => ⟨H.1.1,H.1.2,H.2⟩⟩
  rw [he]
  exact ((isClosed_eq (ca.comp hf) ((ca.comp hg).add (ca.comp hh))).inter
    (isClosed_eq (cb.comp hf) ((cb.comp hg).add (cb.comp hh)))).inter
    (isClosed_eq (cc.comp hf) ((cc.comp hg).add (cc.comp hh)))

theorem parts_closed {ι : Type} [Fintype ι] {P : X → ι → Gram}
    (hf : Continuous f) (hg : ∀ i, Continuous fun x => P x i) :
    IsClosed {x | (f x).Parts (P x)} := by
  have he : {x | (f x).Parts (P x)} =
      {x | (f x).a = ∑ i, (P x i).a} ∩
      {x | (f x).b = ∑ i, (P x i).b} ∩
      {x | (f x).c = ∑ i, (P x i).c} :=
    Set.ext fun _ => ⟨fun H => ⟨⟨H.left,H.right⟩,H.cross⟩,
      fun H => ⟨H.1.1,H.1.2,H.2⟩⟩
  rw [he]
  exact ((isClosed_eq (ca.comp hf) (continuous_finsetSum _ fun i _ => ca.comp (hg i))).inter
    (isClosed_eq (cb.comp hf) (continuous_finsetSum _ fun i _ => cb.comp (hg i)))).inter
    (isClosed_eq (cc.comp hf) (continuous_finsetSum _ fun i _ => cc.comp (hg i)))

theorem compact_mass (r : ℝ) : IsCompact {g : Gram | g.mass ≤ r} := by
  rw [embedding.toIsInducing.isCompact_iff]
  let R := Set.Icc (0:ℝ) r
  let K : Set (ℝ × ℝ × ℝ) :=
    (R ×ˢ R ×ˢ R) ∩ {p | p.1 + p.2.1 ≤ r} ∩ {p | p.2.2^2 ≤ p.1 * p.2.1}
  have he : entries '' {g : Gram | g.mass ≤ r} = K := by
    ext p
    constructor
    · rintro ⟨G,h,rfl⟩
      change G.mass ≤ r at h
      have ha : G.a ≤ r := (le_add_of_nonneg_right G.hb).trans h
      have hb : G.b ≤ r := (le_add_of_nonneg_left G.ha).trans h
      have hc : G.c ≤ r := (show G.c ≤ G.mass by linarith [G.twice_le,G.hc]).trans h
      exact ⟨⟨⟨⟨G.ha,ha⟩,⟨G.hb,hb⟩,⟨G.hc,hc⟩⟩,h⟩,G.bound⟩
    · intro h
      exact ⟨⟨p.1,p.2.1,p.2.2,h.1.1.1.1,h.1.1.2.1.1,h.1.1.2.2.1,h.2⟩,h.1.2,rfl⟩
  rw [he]
  exact ((isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).inter_right
    (isClosed_le (continuous_fst.add continuous_snd.fst) continuous_const)).inter_right
    (isClosed_le (continuous_snd.snd.pow 2) (continuous_fst.mul continuous_snd.fst))

end Gram

end QuantumLearning.GatePair

end

end Papers.quantum_learning_and_measurement
