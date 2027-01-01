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

public import Papers.HeineShephard.Decidability.Guarded.Universal
public import Papers.HeineShephard.Effective.CoRE
public import Papers.HeineShephard.Reduction.Radix.Emission

/-!
# The computable reduction of Theorem 3

Compose the guarded four-pair construction with the rational arrays of
(6.13). Every emitted array is interpreted literally, including arrays
with negative coefficients. In the nonhalting case the realizing bodies
can all be chosen to be centered zonoids.
-/

@[expose] public section

namespace Papers.HeineShephard

open Machines.Undecidability MixedVolume MixedVolume.CoefficientCoding

namespace Arithmetic.Radix

variable {n d : ℕ}

/-- A single primitive recursive map supplies both the unrestricted reduction
and the reduction under the zonoid promise. -/
theorem signed_reduction (hn : 17 ≤ n) (hd : 3 ≤ d) :
    ∃ emit : Nat.Partrec.Code → ArrayCode n d, Primrec emit ∧
      (∀ e, Realizable (emit e) ↔ ¬ CodeHalts e) ∧
      ∀ e, ¬ CodeHalts e → ZonoidRealizable (realDecode (emit e)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hd
  obtain ⟨f, hf, he⟩ := Machines.Guarded.reduction
  obtain ⟨out, hp, hcast, hreal⟩ := codes m k
  refine ⟨out ∘ f, hp.comp hf, fun e => (hreal _).trans (not_congr (he e)), ?_⟩
  intro e h
  rw [Function.comp_apply, hcast]
  exact ((zonoid (mt (he e).mp h)).shift (by decide) _ k).padding m

theorem nonhalting_reduction (hn : 17 ≤ n) (hd : 3 ≤ d) :
    (fun e => ¬ CodeHalts e) ≤₀ (@Realizable n d) := by
  obtain ⟨emit, hp, he, _⟩ := signed_reduction hn hd
  exact ⟨emit, hp.to_comp, fun e => (he e).symm⟩

theorem signed_complete (hn : 17 ≤ n) (hd : 3 ≤ d) :
    Completeness.CoREComplete (@Realizable n d) :=
  Completeness.complete_of_nonhalting_reduction
    (CoRE.realization_complement_re n d (by omega)) (nonhalting_reduction hn hd)

theorem many_undecidable (hn : 17 ≤ n) (hd : 3 ≤ d) :
    ¬ ComputablePred (@Realizable n d) :=
  Completeness.not_computable_of_nonhalting_reduction (nonhalting_reduction hn hd)

end Arithmetic.Radix

/-- Even a partial recursive algorithm required to return an answer only on
the promise cannot distinguish zonoid realizations from nonrealizability. -/
theorem no_zonoid_decider {n d : ℕ} (hn : 17 ≤ n) (hd : 3 ≤ d) :
    ¬ ∃ decision : ArrayCode n d →. Bool, Partrec decision ∧
      ∀ c, (ZonoidRealizable (realDecode c) ∨ ¬ Realizable c) → ∃ answer : Bool,
        answer ∈ decision c ∧ (answer = true ↔ Realizable c) := by
  obtain ⟨emit, hp, he, hz⟩ := Arithmetic.Radix.signed_reduction hn hd
  refine Completeness.no_partial_decider_on_promise emit hp.to_comp (fun e => ?_) he
  exact or_iff_not_imp_right.mpr fun h => hz e ((he e).mp (not_not.mp h))

end Papers.HeineShephard
