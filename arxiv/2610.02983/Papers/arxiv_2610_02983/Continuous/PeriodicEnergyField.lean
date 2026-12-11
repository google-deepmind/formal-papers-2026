module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qi Lü and Yu Wang, "From Continuous to
   Fully Discrete Carleman Estimates: A Transfer Principle for Parabolic Schemes",
   arXiv:2610.02983v2, https://arxiv.org/abs/2610.02983v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Copyright (c) 2026 Yu Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yu Wang
-/

public import Papers.arxiv_2610_02983.Continuous.FormEnergyClass
public import Papers.arxiv_2610_02983.Continuous.PeriodicGraphSpace

/-! The original energy-space field as an actual continuous map on the full periodic graph. -/
public noncomputable section

open MeasureTheory
namespace Papers.arxiv_2610_02983.CoerciveForm
variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  (b : CoerciveForm H V) (g : TimeGrid)

/-- Recovers the energy-space L² field of a periodic graph element by the form resolvent. -/
@[expose] def periodicEnergy : b.PeriodicGraph g →L[ℝ] Lp V 2 g.timeMeasure :=
  ((b.resolventEnergy 1 zero_le_one).compLpL 2 g.timeMeasure).comp
    ((g.fieldsOperator+g.fieldsValue).comp (b.periodicGraphSubmodule g).subtypeL)

theorem periodicEnergy_eq (p : b.PeriodicGraph g) :
    b.periodicEnergy g p=b.timeEnergy (g.pathL2 p.path) p.operatorImage := rfl

theorem periodicEnergy_embed (p : b.PeriodicGraph g) :
    b.embed.compLp (b.periodicEnergy g p)=g.pathL2 p.path :=
  b.timeEnergy_embed (((b.periodicGraph_mem g p.val).mp p.property).2.1)

theorem periodicEnergy_embed_ae (p : b.PeriodicGraph g) :
    (fun t => b.embed (b.periodicEnergy g p t)) =ᵐ[g.timeMeasure] g.pathL2 p.path := by
  have h := b.embed.coeFn_compLp (b.periodicEnergy g p)
  rw [b.periodicEnergy_embed] at h
  filter_upwards [h] with t ht
  exact ht.symm

end Papers.arxiv_2610_02983.CoerciveForm
