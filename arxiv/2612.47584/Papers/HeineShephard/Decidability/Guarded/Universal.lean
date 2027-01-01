/-
Copyright 2026 Caius Folkerts.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Caius Folkerts, The Heine–Shephard problem.
   Zenodo v2, 25 December 2026. https://doi.org/10.5281/zenodo.25635213
   CC BY 4.0, without warranties. https://creativecommons.org/licenses/by/4.0/
   Adapted from the author's Lean project at caiusdfolkerts/research,
   4b455f80df437627864bbf3b44ccd44e03a92de8. See README.md for changes and credit.
-/

/- Additional source paper attribution (adapted work):
   Vesa Halava and Ville Salo, The Post Correspondence Problem with Four Pairs.
   https://arxiv.org/abs/2612.09469v2 (10 December 2026).
   CC BY 4.0, without warranties. https://creativecommons.org/licenses/by/4.0/
   New Lean proofs from the mathematical argument. See README.md for adaptations.
-/

public import Papers.HeineShephard.Decidability.Guarded.Simulation
public import Papers.HeineShephard.Decidability.Guarded.Match
public import Papers.HeineShephard.Decidability.Machines.UniversalTwoTag

/-!
# From a universal machine to the exact equality (6.7)

The two-tag source supplies both directions of the firing criterion.
Its acceptance witness has no trailing bits, which gives the singleton
pulse used by the forward simulation. The converse applies to any firing.
-/

@[expose] public section

namespace Papers.HeineShephard.Machines.Guarded

open Undecidability

theorem of_two_tag {ι : Type} [Primcodable ι] {accepts : ι → Prop}
    (S : TwoTagSource ι accepts) :
    ∃ f : ι → Arithmetic.Radix.Tiles × Arithmetic.Radix.Tiles, Primrec f ∧
      ∀ c, Function.Injective (fun i => ((f c).1 i, (f c).2 i)) ∧
        (∀ i, (f c).1 i ≠ [] ∧ (f c).2 i ≠ []) ∧
        ((∃ w, IsPCPSolution (f c).1 (f c).2 w) ↔ accepts c) ∧
        (Arithmetic.Radix.Match (f c).1 (f c).2 ↔ accepts c) := by
  let d := 24 * S.period
  let U := Program.output S.cyclicSystem S.haltPhase
  have hp : 2 ≤ S.period := by
    have := S.alphabet_one_lt
    rw [TwoTagSource.period]
    omega
  have hd : 1 ≤ 24 * S.period := by omega
  refine ⟨fun c => pairs (d - 1) (U (S.cyclicInput c)),
    (pairs_primrec _).comp ((Program.output_primrec _ _).comp S.cyclicInput_primrec), ?_⟩
  intro c
  dsimp only [U, d]
  have hv := Program.valid S.cyclicSystem S.haltPhase (S.cyclicInput c) hp
  refine ⟨pairs_distinct _ _, pairs_nonempty _ _, ?_⟩
  rw [pcp_iff hv, match_iff hv, and_self, Nat.sub_add_cancel hd]
  constructor
  · intro ht
    obtain ⟨z, hr, hf⟩ := Program.fires S.cyclicSystem S.haltPhase (S.cyclicInput c) hp ht
    exact S.accepts_of_avoidingFiring c z hr hf
  · intro hc
    exact Program.halts S.cyclicSystem S.haltPhase (S.cyclicInput c) hp
      (S.accepts_implies_exactFiring c hc)

/-- The same primitive recursive map produces four distinct pairs of
nonempty binary words for ordinary PCP and for the restricted match in
(6.7). A positive answer in either problem means that the code halts. -/
theorem ordinary_reduction :
    ∃ f : Nat.Partrec.Code → Arithmetic.Radix.Tiles × Arithmetic.Radix.Tiles, Primrec f ∧
      ∀ c, Function.Injective (fun i => ((f c).1 i, (f c).2 i)) ∧
        (∀ i, (f c).1 i ≠ [] ∧ (f c).2 i ≠ []) ∧
        ((∃ w, IsPCPSolution (f c).1 (f c).2 w) ↔ CodeHalts c) ∧
        (Arithmetic.Radix.Match (f c).1 (f c).2 ↔ CodeHalts c) :=
  of_two_tag UniversalTwoTag.source

/-- The four binary pairs of §6.3, with the opening digit fixed at one and
the next digit, if present, nonzero. The input is a partial recursive code
run at zero. -/
theorem reduction :
    ∃ f : Nat.Partrec.Code → Arithmetic.Radix.Tiles × Arithmetic.Radix.Tiles, Primrec f ∧
      ∀ c, Arithmetic.Radix.Match (f c).1 (f c).2 ↔ CodeHalts c := by
  obtain ⟨f, hf, he⟩ := ordinary_reduction
  exact ⟨f, hf, fun c => (he c).2.2.2⟩

end Papers.HeineShephard.Machines.Guarded
