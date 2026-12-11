module

/- Source paper attribution (adapted work):
   Adapted from Qi Lü and Yu Wang, "A Unified Kalman-Type Classification of
   Controllability for Linear Stochastic Systems", arXiv:2610.14975v2,
   https://arxiv.org/abs/2610.14975v2. Copyright (c) 2026 Qi Lü and Yu Wang.
   The paper is licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/)
   and is provided without warranties (https://creativecommons.org/licenses/by/4.0/legalcode).
   Adaptation: mathematical statements and proofs expressed in Lean 4 with AI assistance.
   See README.md for software provenance and scope.
-/

/-
Copyright (c) 2025 Thomas Zhu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Zhu
-/

/- This submission modified the file for the Formal Papers namespace and module system. -/


/- Vendored from BrownianMotion 5c2a915460b5 for Lean 4.36. See provenance.json. -/

public import Mathlib.Probability.Process.Adapted

namespace Papers.arxiv_2610_14975

open Papers.arxiv_2610_14975

public section

namespace MeasureTheory
open _root_.MeasureTheory

section Comp

variable {ι ι' Ω : Type*} [Preorder ι] [Preorder ι'] {mΩ : MeasurableSpace Ω}

/-- Given a filtration on `ι` and a monotone mapping `ι' → ι`, construct a filtration on `ι'`.
This is most commonly used to restrict a filtration to a subset of the index set. -/
@[expose, simps]
def Filtration.indexComap (𝓕 : Filtration ι mΩ) {f : ι' → ι} (hf : Monotone f) :
    Filtration ι' mΩ where
  seq k := 𝓕 (f k)
  mono' := 𝓕.mono'.comp hf
  le' i := 𝓕.le (f i)

variable {𝓕 : Filtration ι mΩ} {f : ι' → ι} (hf : Monotone f)

scoped instance {μ : Measure Ω} [SigmaFiniteFiltration μ 𝓕] :
    SigmaFiniteFiltration μ (Filtration.indexComap 𝓕 hf) where
  SigmaFinite i := SigmaFiniteFiltration.SigmaFinite (f i)

variable {E : Type*} [TopologicalSpace E] {X : ι → Ω → E}

lemma StronglyAdapted.indexComap (hX : StronglyAdapted 𝓕 X) (hf : Monotone f) :
    StronglyAdapted (Filtration.indexComap 𝓕 hf) (X ∘ f) := fun i ↦ hX (f i)

end Comp

end MeasureTheory
end
end Papers.arxiv_2610_14975
