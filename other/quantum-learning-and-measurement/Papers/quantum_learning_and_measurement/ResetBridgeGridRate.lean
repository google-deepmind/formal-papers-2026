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

public import Papers.quantum_learning_and_measurement.ResetBridgeInformationPrice
public import Papers.quantum_learning_and_measurement.PhaseKappaR

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# The per-trial contrast rate from clipped grid scores
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology

noncomputable section
namespace QuantumLearning.Reset


namespace Precision

variable {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
variable {V : Submodule ℝ (Mat n)} {X D : Mat n} {M : ℕ}

open Records
variable {L : Set (List ℕ)} {l : List ℕ} {Y : Mat n} {i : ℕ}


/-- `baseGap` is given by `min (63/64*kappa V M X Y) (3/2) / 6`. -/
def baseGap (V : Submodule ℝ (Mat n)) (M : ℕ) (X Y : Mat n) :=
  min (63/64*kappa V M X Y) (3/2) / 6

/-- `Computed` in the per-trial contrast rate from clipped grid scores. -/
def Computed (V : Submodule ℝ (Mat n)) (X Y : Mat n) (i : ℕ) (Z : Mat n) (g : ℝ) :=
  ∃ (u : Fin 32 → ℝ) (W : Fin 32 → Mat n) (j : Fin 32) (F : Mat n) (t : ℝ),
    gridSolutions V i X Y u W ∧
    (∀ k, score i X Y ((u k)⁻¹ • W k) ≤ score i X Y ((u j)⁻¹ • W j)) ∧
    tester V F ∧ t ∈ Set.Icc (0:ℝ) 1 ∧ Z = mixed ((u j)⁻¹ • W j) F t ∧
    g = min (score i X Y ((u j)⁻¹ • W j)) (3/2) / 6

theorem base_bounds (hv : traceless V) (hx : proc V X) (hy : proc V Y) (hm : 0 < M) :
    0 ≤ baseGap V M X Y ∧ baseGap V M X Y ≤ 1/4 ∧ tAll V M X Y / 4 ≤ baseGap V M X Y := by
  have hh := kappa_nonneg M hv hx hy
  unfold baseGap
  exact ⟨by positivity,by linarith only [min_le_right (63/64*kappa V M X Y) (3/2)],
    quarter_arithmetic le_rfl (tAll_upper hv hm hx hy)⟩

theorem base_grows (hv : traceless V) (hx : proc V X) (hy : proc V Y)
    (hi : 0 < i) (hm : i ≤ M) :
    baseGap V M X Y / M ≤ baseGap V i X Y / i := by
  have hp : 0 < (i:ℝ) := Nat.cast_pos.mpr hi
  have hM : 0 < (M:ℝ) := Nat.cast_pos.mpr (hi.trans_le hm)
  have hs := kappa_linear_scale hv hx hy hi hm
  rw [div_mul_eq_mul_div,le_div_iff₀ hp] at hs
  unfold baseGap
  rw [div_le_div_iff₀ hM hp,div_mul_eq_mul_div _ 6,div_mul_eq_mul_div _ 6,
    div_le_div_iff_of_pos_right (by norm_num),min_mul_of_nonneg _ _ hM.le]
  refine le_min ?_ ?_
  · linarith only [hs,mul_le_mul_of_nonneg_right
      (min_le_left (63/64*kappa V M X Y) (3/2)) hp.le]
  · exact mul_le_mul (min_le_right _ _) (Nat.cast_le.mpr hm) hp.le (by norm_num)

theorem select_block (hv : traceless V) (hx : proc V X) (hy : proc V Y) (hi : 0 < i) :
    ∃ Z g, Computed V X Y i Z g ∧ cross V Z ∧
      baseGap V i X Y ≤ g ∧ g ≤ phaseGap i X Y Z := by
  obtain ⟨u,W,hg⟩ := gridSolutions_exist i hv hx hy
  obtain ⟨j,hz,hbest,hs⟩ := hg.best hv hx hy
  obtain ⟨t,hp,hq,hc,hd⟩ := hz.dilution (uniform_tester hv) hi hx hy
  have he := (mul_le_mul_of_nonneg_right cos_grid.le (kappa_nonneg i hv hx hy)).trans hs
  exact ⟨_,_,⟨u,W,j,_,t,hg,hbest,uniform_tester hv,⟨hp,hq⟩,rfl,rfl⟩,hc,
    div_le_div_of_nonneg_right (min_le_min he le_rfl) (by norm_num),hd⟩

/-- `rate` in the per-trial contrast rate from clipped grid scores. -/
def rate (M : ℕ) (g : ℕ → ℝ) : List ℕ → ℝ
  | [] => (1/4)/M
  | i::l => min (g i/i) (rate M g l)

theorem rate_bounds {g : ℕ → ℝ} {c : ℝ} (hc : c ≤ (1 / 4) / M)
    (hi : ∀ i ∈ l, 0 < i) (hg : ∀ i ∈ l, c ≤ g i / i) :
    c ≤ rate M g l ∧ rate M g l ≤ (1/4)/M ∧ ∀ i ∈ l, rate M g l*duration i ≤ g i := by
  induction l with
  | nil => exact ⟨hc,le_rfl,by simp⟩
  | cons i l ih =>
    obtain ⟨hl,hu,h⟩ := ih (fun j hj => hi j (List.mem_cons_of_mem _ hj))
      (fun j hj => hg j (List.mem_cons_of_mem _ hj))
    rw [rate]
    refine ⟨le_min (hg _ List.mem_cons_self) hl,(min_le_right _ _).trans hu,?_⟩
    intro j hj
    rcases List.mem_cons.mp hj with rfl|hj
    · exact (le_div_iff₀ (Nat.cast_pos.mpr (hi _ List.mem_cons_self))).mp (min_le_left _ _)
    · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg j)).trans (h j hj)

end Precision
end QuantumLearning.Reset

end

end Papers.quantum_learning_and_measurement
