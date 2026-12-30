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

public import Papers.quantum_learning_and_measurement.WordSelectionSchur

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The additive weight is the attained minimum of a one-slot semidefinite program
-/

noncomputable section
namespace QuantumLearning.WordSelection

open Set Filter Topology Matrix _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology
open scoped ComplexOrder MatrixOrder ComplexConjugate

open WordContour WordArms
variable {n : Type} [Fintype n] [DecidableEq n]
    {S : Submodule ℝ (Mat n)} {V W X D Z : Mat n}
    {r b K : ℝ}


/-- `PriceProgram` is given by `0 ≤ K ∧ ∃ g : Mat n, g.IsHermitian ∧ MatrixBound S (1+K) (V + (r *
Complex.I) • twist V W g) ∧ MatrixBound S (1+K) (V + ((-r:ℝ) * Complex.I) • twist V W g)`. -/
def PriceProgram (S : Submodule ℝ (Mat n)) (V W : Mat n) (r K : ℝ) :=
  0 ≤ K ∧ ∃ g : Mat n, g.IsHermitian ∧
    MatrixBound S (1+K) (V + (r * Complex.I) • twist V W g) ∧
    MatrixBound S (1+K) (V + ((-r:ℝ) * Complex.I) • twist V W g)

variable [Nonempty n]

theorem program_iff (hv : traceless S) (hx : proc S (V * Vᴴ))
    (hd : ∀ F, tester S F → rp F (W * Vᴴ + V * Wᴴ) = 0) (hr : 0 < r) :
    PriceProgram S V W r K ↔ Feasible S V W r K := by
  have hg (g : Mat n) (he : g.IsHermitian) (F : Mat n) (hf : tester S F) :=
    charge_iff (K:=K) hr hf hx (W:=twist V W g) (by rw [twist_tangent V W he, hd F hf])
  constructor
  · rintro ⟨hk,g,he,hu,hl⟩
    have hb : 0 ≤ 1+K := by positivity
    exact ⟨g,he,fun F hf => (hg g he F hf).mpr
      ⟨(block_iff hv hb).mp hu F hf, (block_iff hv hb).mp hl F hf⟩⟩
  · rintro ⟨g,he,h⟩
    have hf := uniform_tester hv
    have hk := (charge_nonneg hr.le hf.1 V (twist V W g)).trans (h _ hf)
    have hb : 0 ≤ 1+K := by positivity
    exact ⟨hk,g,he,(block_iff hv hb).mpr (fun F hF => ((hg g he F hF).mp (h F hF)).1),
      (block_iff hv hb).mpr (fun F hF => ((hg g he F hF).mp (h F hF)).2)⟩

theorem weight_optimal (hv : traceless S) (hx : proc S X) (hV : X = V * Vᴴ)
    (hW : Base S X D V W) (hd : ∀ F, tester S F → rp F D = 0) (hr : 0 < r) :
    IsLeast {K | PriceProgram S V W r K} (Price S V W r) := by
  obtain ⟨_,_,_,_,_,h,_⟩ := price_attained hv hx hV hW hr
  have hc := fun K => program_iff (K:=K) hv (V:=V) (W:=W)
    (hV ▸ hx) (fun F hf => by rw [← hW.1,hd F hf]) hr
  refine ⟨(hc _).mpr h, ?_⟩
  intro K hK
  refine csInf_le ⟨0,?_⟩ ((hc _).mp hK)
  intro t ht
  exact ((hc t).mpr ht).1

end QuantumLearning.WordSelection


end

end Papers.quantum_learning_and_measurement
