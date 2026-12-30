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

public import Papers.quantum_learning_and_measurement.CombFactorSeries

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A minimum of the weighted sum of coefficient energies

The constraint that the polynomial has a specified Gram matrix on the
circle is closed. Bounded moment keeps the full tuple in a compact ball.
-/

noncomputable section
namespace QuantumLearning.CombFactor
open Matrix Filter Finset
open scoped Matrix Matrix.Norms.Frobenius ComplexOrder Topology ComplexConjugate

variable {I R : Type} [Fintype I] [Fintype R]

/-- `moment` is given by `∑ n ∈ range L, (↑n + 1 : ℝ) * ‖q n‖^2`. -/
def moment (L : ℕ) (q : ℕ → Matrix I R ℂ) : ℝ :=
  ∑ n ∈ range L, (↑n + 1 : ℝ) * ‖q n‖^2

omit [Fintype I] in
/-- `Represents` is given by `∀ z : ℂ, ‖z‖ = 1 → series L q z * (series L q z)ᴴ = M z`. -/
def Represents (L : ℕ) (q : ℕ → Matrix I R ℂ) (M : ℂ → Matrix I I ℂ) : Prop :=
  ∀ z : ℂ, ‖z‖ = 1 → series L q z * (series L q z)ᴴ = M z

variable {L : ℕ} {q : ℕ → Matrix I R ℂ} {M : ℂ → Matrix I I ℂ}

omit [Fintype I] [Fintype R] in
/-- `extendTuple` is given by `if h : n < L then p ⟨n, h⟩ else 0`. -/
def extendTuple (p : Fin L → Matrix I R ℂ) (n : ℕ) : Matrix I R ℂ :=
  if h : n < L then p ⟨n, h⟩ else 0

omit [Fintype I] [Fintype R] in
theorem tuple_continuous (n : ℕ) :
    Continuous (fun p : Fin L → Matrix I R ℂ => extendTuple p n) := by
  by_cases h : n < L
  · simpa only [extendTuple, dite_eq_left h] using
      (continuous_apply (⟨n, h⟩ : Fin L) : Continuous (fun p : Fin L → Matrix I R ℂ => p ⟨n, h⟩))
  · simp [extendTuple, h, continuous_const]

theorem moment_continuous :
    Continuous (fun p : Fin L → Matrix I R ℂ => moment L (extendTuple p)) := by
  apply continuous_finsetSum
  exact fun n _ => (continuous_const (y := ((n:ℝ) + 1))).mul
    ((tuple_continuous (L := L) (I := I) (R := R) n).norm.pow 2)

omit [Fintype I] [Fintype R] in
theorem series_continuous (z : ℂ) :
    Continuous (fun p : Fin L → Matrix I R ℂ => series L (extendTuple p) z) := by
  apply continuous_finsetSum
  exact fun n _ => (tuple_continuous (L := L) (I := I) (R := R) n).const_smul (z^n)

omit [Fintype I] in
theorem represents_closed :
    IsClosed {p : Fin L → Matrix I R ℂ | Represents L (extendTuple p) M} := by
  simp only [Represents, Set.ofPred_forall]
  apply isClosed_iInter
  intro z
  apply isClosed_iInter
  intro _
  have ht := series_continuous (L := L) (I := I) (R := R) z
  exact isClosed_eq (ht.matrix_mul ht.matrix_conjTranspose) continuous_const

theorem moment_bound (p : Fin L → Matrix I R ℂ) :
    ‖p‖ ≤ moment L (extendTuple p) + 1 := by
  have hp (i : ℕ) (_ : i ∈ range L) : 0 ≤ (i + 1 : ℝ) * ‖extendTuple p i‖^2 := by positivity
  have hm : 0 ≤ moment L (extendTuple p) := Finset.sum_nonneg hp
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  have h := single_le_sum hp (mem_range.mpr i.isLt)
  have hn : (↑i.val + 1 : ℝ) * ‖p i‖^2 ≤ moment L (extendTuple p) := by
    simpa only [moment, extendTuple, dite_eq_left i.isLt, Fin.eta] using h
  nlinarith only [hn, sq_nonneg (‖p i‖ - 1),
    mul_nonneg (Nat.cast_nonneg (α := ℝ) i.val) (sq_nonneg ‖p i‖)]

theorem restrictTuple (q : ℕ → Matrix I R ℂ) :
    moment L (extendTuple (fun i : Fin L => q i.val)) = moment L q ∧
      (Represents L (extendTuple (fun i : Fin L => q i.val)) M ↔ Represents L q M) := by
  have h : ∀ n < L, extendTuple (fun i : Fin L => q i.val) n = q n :=
    fun _ hn => dite_eq_left hn
  constructor
  · apply sum_congr rfl
    exact fun n hn => by rw [h n (mem_range.mp hn)]
  · simp only [Represents, series_congr h]

theorem minimize_moment (h : Represents L q M) :
    ∃ p : ℕ → Matrix I R ℂ, Represents L p M ∧
      ∀ r : ℕ → Matrix I R ℂ, Represents L r M → moment L p ≤ moment L r := by
  let D := {p : Fin L → Matrix I R ℂ | Represents L (extendTuple p) M ∧
    moment L (extendTuple p) ≤ moment L q}
  have hc : IsClosed D := represents_closed.inter (isClosed_le moment_continuous continuous_const)
  have hb : D ⊆ Metric.closedBall 0 (moment L q + 1) := by
    intro p hp
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (moment_bound p).trans (add_le_add_left hp.2 1)
  have hq := restrictTuple (M := M) (L := L) q
  have he : D.Nonempty := ⟨fun i => q i.val, hq.2.mpr h, hq.1.le⟩
  obtain ⟨p, hp, hm⟩ := ((isCompact_closedBall _ _).of_isClosed_subset hc hb).exists_isMinOn
    he moment_continuous.continuousOn
  refine ⟨extendTuple p, hp.1, ?_⟩
  intro r hr
  rcases le_total (moment L q) (moment L r) with hle | hle
  · exact hp.2.trans hle
  · have ht := restrictTuple (M := M) (L := L) r
    rw [← ht.1]
    exact hm ⟨ht.2.mpr hr, ht.1.le.trans hle⟩

end QuantumLearning.CombFactor


end

end Papers.quantum_learning_and_measurement
