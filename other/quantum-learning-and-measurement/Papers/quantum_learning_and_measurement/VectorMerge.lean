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

public import Papers.quantum_learning_and_measurement.VectorAttain
public import Papers.quantum_learning_and_measurement.VectorRecords

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Forgetting all earlier outcomes of the adaptive memory instrument
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace Phase.VectorMemory


variable {p : ℕ} [NeZero p] {S : Finset (Fin p)} {j : ℕ}
variable {H : Type} [Fintype H] {l : H → Fin p} {u : H → ℝ}

variable {X : H → Params p → Register S}

/-- Only the last label and the final readout need be retained. -/
def lastReport (S : Finset (Fin p)) (l : H → Fin p) :
    Reporting (Σ _ : H, Option S) (Fin p × Option S) :=
  Reporting.forget (fun h => (l h.1,h.2))

/-- `compressedLaw` is given by `recordLaw (measured X) (lastReport S l)`. -/
def compressedLaw (X : H → Params p → Register S) (l : H → Fin p) :=
  recordLaw (measured X) (lastReport S l)

omit [NeZero p] in
theorem merge_sum (hu : Balanced l u) (g : Fin p → Option S → ℝ) (s : Fin p) (y : Option S) :
    ∑ h, (lastReport S l).weight h (s,y) * (u h.1^2 * g (l h.1) h.2) =
      g s y / p := by
  rw [Fintype.sum_sigma]
  refine Eq.trans ?_ ((hu.mean (fun t => if t = s then g t y else 0)).trans ?_)
  · refine Finset.sum_congr rfl fun h _ => ?_
    by_cases h' : l h = s <;> simp [lastReport,Reporting.forget,h',ite_mul]
  simp

theorem Tracks.merged_zero (ht : Tracks S j l u X) (s : Fin p) (y : Option S) :
    compressedLaw X l (s,y) 0 = ((readBasis S *ᵥ basis none) y)^2 / p := by
  unfold compressedLaw recordLaw
  rw [← merge_sum ht.weights (fun _ t => ((readBasis S *ᵥ basis none) t)^2)]
  exact Finset.sum_congr rfl fun ⟨a,t⟩ _ => by rw [ht.measured_zero,amp,mul_pow]

theorem Tracks.partials (ht : Tracks S j l u X) : HasPartials (measured X) := by
  have hh := adaptive_budget (d := S.card+1) (by simp [Register]) ht.circuit
  exact budget_partials (process_budget hh (B := fun _ => Option S) (fun _ => lastRead S))

theorem Tracks.merged_diff (ht : Tracks S j l u X) (s : Fin p) (y : Option S) (i : Fin p) :
    partialAtZero (compressedLaw X l (s,y)) i =
      (2 * (readBasis S *ᵥ basis none) y * (readBasis S *ᵥ tangent S j s i) y) / p := by
  unfold compressedLaw partialAtZero
  rw [(record_derivative ht.partials (lastReport S l) (s,y) i).deriv]
  rw [← merge_sum ht.weights (fun r t =>
    2 * (readBasis S *ᵥ basis none) t * (readBasis S *ᵥ tangent S j r i) t)]
  refine Finset.sum_congr rfl fun ⟨a,t⟩ _ => ?_
  rw [ht.measured_diff]
  unfold amp
  ring


theorem Tracks.merged_matrix (ht : Tracks S j l u X) (hs : 0 < S.card) :
    infoMatrix (compressedLaw X l) =
      (4 * f p S.card j / p : ℝ) • (1 : Matrix (Fin p) (Fin p) ℝ) := by
  ext i t
  rw [infoMatrix,Matrix.of_apply,Fintype.sum_prod_type]
  have hp : (0:ℝ) < p := by exact_mod_cast (NeZero.pos p)
  have H' := tangent_sum hs j i t
  simp only [Fintype.card_fin,read_inner] at H'
  calc
    _ = (4/p) * ∑ s : Fin p, tangent S j s i ⬝ᵥ tangent S j s t := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      have h := row_info (by norm_num : (0:ℝ) < 1)
        (by simpa using hs : 0 < Fintype.card S)
        (tangent S j s i) (tangent S j s t)
      simp only [one_pow,one_mul,mul_one] at h
      rw [div_mul_eq_mul_div,← h,Finset.sum_div]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [ht.merged_diff,ht.merged_diff,ht.merged_zero]
      have hn := read_nonzero (by simpa using hs : 0 < Fintype.card S) y
      field_simp
    _ = _ := by
      rw [H',Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
      split <;> ring

end Phase.VectorMemory




end

end Papers.quantum_learning_and_measurement
