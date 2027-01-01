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

public import Papers.quantum_learning_and_measurement.StopBridgeBinaryEntropy

@[expose] public section

namespace Papers.quantum_learning_and_measurement
open Filter Metric MeasureTheory Real
open scoped Topology ComplexConjugate ENNReal
noncomputable section
namespace Phase.Certification.Integrated

variable {f g : ℂ → ℂ} {w z : ℂ} {r t a b : ℝ} {m n : ℕ}

open Finset
namespace Transcript

variable {X Y : Type} [Fintype X] [Fintype Y]
    {P Q : X → ℝ} {R S : Y → ℝ} {p q d η : ℝ}

theorem binary_alt (hp : p ∈ Set.Icc (0 : ℝ) 1) (hq : 0 < q)
    (he : η ∈ Set.Ioo (0 : ℝ) 1) (ha : q ≤ η) (hb : η ≤ p) :
    binary p η ≤ binary p q := by
  have hn := sub_pos.mpr he.2
  have hm : 0 < 1-q := by linarith [he.2]
  have hi := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hq he.1)) hp.1
  have hj := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hm hn)) (sub_nonneg.mpr hp.2)
  rw [log_div hq.ne' he.1.ne'] at hi
  rw [log_div hm.ne' hn.ne'] at hj
  have hh : p * (q / η - 1) + (1-p) * ((1-q) / (1-η) - 1) ≤ 0 := by
    have hx := he.1
    field_simp
    linarith only [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]
  unfold binary
  linarith only [hi,hj,hh]

theorem binary_target (hp : p ∈ Set.Icc (0 : ℝ) 1) (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (he : η ∈ Set.Ioo (0 : ℝ) 1) (ha : η ≤ r) (hb : r ≤ p) :
    binary r η ≤ binary p η := by
  have h1 := log_le_log he.1 ha
  have h2 := log_le_log (sub_pos.mpr hr.2) (sub_le_sub_left ha 1)
  have h3 := mul_nonneg (sub_nonneg.mpr hb)
    (add_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2))
  have hh := binary_nonneg hp hr
  unfold binary at hh ⊢
  linarith only [h3,hh]

theorem coin_lower (hp : p ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (he : η ∈ Set.Ioo (0 : ℝ) 1) (ha : q ≤ η) (hb : η ≤ p) :
    ENNReal.ofReal (binary p η) ≤ divergence (coin p) (coin q) := by
  rcases hq.1.eq_or_lt with hh | hh
  · have hi : 0 < coin p true := he.1.trans_le hb
    have hj : coin q true = 0 := hh.symm
    rw [divergence_top hi hj]
    exact le_top
  rw [binary_value hp ⟨hh,ha.trans_lt he.2⟩]
  exact ENNReal.ofReal_le_ofReal (binary_alt hp hh he ha hb)

theorem decision_lower (hp : Law P) (hq : Law Q) {T : X → ℝ}
    (hT : ∀ x, T x ∈ Set.Icc (0 : ℝ) 1) (he : η ∈ Set.Ioo (0 : ℝ) 1)
    (ha : accept Q T ≤ η) (hb : η ≤ accept P T) :
    ENNReal.ofReal (binary (accept P T) η) ≤ divergence P Q :=
  (coin_lower (hp.accept_mem hT) (hq.accept_mem hT) he ha hb).trans (decision hp hq hT)

end Transcript
end Phase.Certification.Integrated
end

end Papers.quantum_learning_and_measurement
