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

public import Papers.quantum_learning_and_measurement.ResetBridgeRenewFirst

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Matrix Finset _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate Kronecker Topology
noncomputable section
namespace QuantumLearning.Reset.Renewal
open QuantumLearning.StopBridge
open Precision Dyadic

variable {A Ω : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Fintype Ω]
  {V : Submodule ℝ (Mat A)} {k n b m : ℕ}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → Mat A}
  {D : E →L[ℝ] Mat A} {v : E}
variable {depth : Ω → ℕ} {H : ∀ z, Mat (Fin (depth z) → A)}

/-- `scoreVector` is given by `WithLp.toLp 2 fun z => d z / √(p z)`. -/
def scoreVector (p d : Ω → ℝ) : EuclideanSpace ℝ Ω := WithLp.toLp 2 fun z => d z / √(p z)

lemma score_norm (p d : Ω → ℝ) (hp : ∀ z, 0 ≤ p z) :
    ‖scoreVector p d‖ = √(∑ z, d z^2 / p z) := by
  rw [EuclideanSpace.norm_eq]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  change ‖d i / √(p i)‖^2 = _
  rw [Real.norm_eq_abs,sq_abs,div_pow,Real.sq_sqrt (hp i)]

omit [Nonempty A] in
lemma adjacent (h : Readout V depth H) (s : Surface V f D) (v : E) (n k : ℕ) :
    √(part H f v 0 (n+k)) ≤ √(part H f v 0 n) + √(part H f v n k) := by
  have he : scoreVector (base H (f 0)) (shift H f v 0 (n+k)) =
      scoreVector (base H (f 0)) (shift H f v 0 n) +
      scoreVector (base H (f 0)) (shift H f v n k) := by
    ext i
    change shift H f v 0 (n+k) i / _ =
      shift H f v 0 n i / _ + shift H f v n k i / _
    rw [shift_add s,_root_.add_div]
  unfold part
  rw [← score_norm _ (shift H f v 0 (n+k)) (h.nonneg s),
    ← score_norm _ (shift H f v 0 n) (h.nonneg s),
    ← score_norm _ (shift H f v n k) (h.nonneg s),he]
  exact norm_add_le _ _

/-- `survival` is given by `∑ z, if n < depth z then p z else 0`. -/
def survival (p : Ω → ℝ) (depth : Ω → ℕ) (n : ℕ) := ∑ z, if n < depth z then p z else 0

/-- `gain` is given by `∑ i ∈ range m, √(survival p depth i)`. -/
def gain (p : Ω → ℝ) (depth : Ω → ℕ) (m : ℕ) :=
  ∑ i ∈ range m, √(survival p depth i)

lemma gain_nonneg (p : Ω → ℝ) (depth : Ω → ℕ) (m : ℕ) : 0 ≤ gain p depth m :=
  sum_nonneg fun _ _ => Real.sqrt_nonneg _

lemma survival_mono {p : Ω → ℝ} (hp : ∀ i, 0 ≤ p i) (depth : Ω → ℕ) :
    Antitone (survival p depth) := by
  intro i j hij
  refine sum_le_sum fun z _ => ?_
  split <;> split
  · exact le_rfl
  · omega
  · exact hp _
  · exact le_rfl

lemma enough {p : Ω → ℝ} (hl : ∀ i, depth i ≤ m) (hm : m ≤ n) : gain p depth n = gain p depth m :=
    by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [gain,gain,sum_range_add]
  refine add_eq_left.mpr (sum_eq_zero fun i _ => ?_)
  have he (z : Ω) : ¬ m+i < depth z := by have := hl z; omega
  simp [survival,he]

lemma group_cost {p : Ω → ℝ} (hp : ∀ i, 0 ≤ p i) (depth : Ω → ℕ) (n k : ℕ) :
    gain p depth n + k * √(survival p depth (n+k)) ≤ gain p depth (n+k) := by
  rw [gain,gain,sum_range_add]
  gcongr
  calc
    _ = ∑ _ ∈ range k, √(survival p depth (n+k)) := by simp
    _ ≤ _ := sum_le_sum fun i hi => Real.sqrt_le_sqrt
      (survival_mono hp depth (Nat.add_le_add_left (mem_range.mp hi).le n))

end QuantumLearning.Reset.Renewal

end

end Papers.quantum_learning_and_measurement
