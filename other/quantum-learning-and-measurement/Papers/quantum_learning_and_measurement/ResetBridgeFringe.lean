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

public import Papers.quantum_learning_and_measurement.ResetBridgeWeak

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# A blockwise qubit fringe and its optimal binary quadrature
-/
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology

noncomputable section
namespace QuantumLearning.Reset

open Records

variable {n : Type} [Fintype n] [DecidableEq n] {V : Submodule ℝ (Mat n)}
variable {X Y Z : Mat n} {M : ℕ}

/-- `fringeRate` is given by `(1/2) * (755/1000 - (9/100)^2/6)`. -/
def fringeRate : ℝ := (1/2) * (755/1000 - (9/100)^2/6)

lemma fringe_rate : 0 < fringeRate ∧ fringeRate ≤ 1/2 := by
  norm_num [fringeRate]

/-- `chance` is given by `(1 + (u * (X*Z).trace ^ M).re) / 2`. -/
def chance (Z : Mat n) (u : ℂ) (M : ℕ) (X : Mat n) :=
  (1 + (u * (X*Z).trace ^ M).re) / 2

theorem chance_valid (hz : cross V Z) {u : ℂ} (hu : u * conj u = 1)
    (M : ℕ) (hx : proc V X) : chance Z u M X ∈ Set.Icc (0:ℝ) 1 := by
  obtain ⟨F,G,hf,hg,h⟩ := hz
  have ht := (quadrature_joint M hf hg h hu).acceptance hx
  rwa [quadrature_probability M hf hg hx] at ht

omit [DecidableEq n] in
theorem chance_optimal (X Y Z : Mat n) (M : ℕ) :
    ∃ u : ℂ, u * conj u = 1 ∧ chance Z u M Y - chance Z u M X = phaseGap M X Y Z := by
  obtain ⟨u,hu,he⟩ := align ((Y*Z).trace^M - (X*Z).trace^M)
  exact ⟨u,hu,by rw [chance,chance,← sub_div,add_sub_add_left_eq_sub,← Complex.sub_re,
    ← mul_sub,he,Complex.ofReal_re,phaseGap]⟩

theorem fringe_lower (hx : proc V X) (hy : proc V Y) (hm : 1 ≤ M)
    (hz : Z ∈ phaseSet V (mid X Y) M) (hs : signal (Y - X) M Z ≤ 9 / 50) :
    fringeRate * signal (Y-X) M Z ≤ phaseGap M X Y Z := by
  have hc := hz.2
  rw [scaledLoss,rp,mid_trace] at hc
  have h := power_bound (hz.1.disk hx) (hz.1.disk hy) hm (7/25) (755/1000)
    (by norm_num) (by norm_num) exp_phase hc
  have he : M * ‖((Y*Z).trace-(X*Z).trace)/2‖ = signal (Y-X) M Z/2 := by
    rw [norm_div,Complex.norm_ofNat,signal,sub_mul,trace_sub,mul_div_assoc]
  rw [he] at h
  refine le_trans ?_ h
  have hp := signal_nonneg (Y-X) M Z
  have hh := pow_le_pow_left₀ (by positivity : 0 ≤ signal (Y-X) M Z/2)
    (show signal (Y-X) M Z/2 ≤ 9/100 by linarith) 2
  unfold fringeRate
  linarith only [mul_le_mul_of_nonneg_left hh hp]

theorem dilute_block [Nonempty n] (hv : traceless V) (hx : proc V X) (hy : proc V Y)
    (hm : 1 ≤ M) (hz : Z ∈ phaseSet V (mid X Y) M)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (hs : t * signal (Y - X) M Z ≤ 9 / 50) :
    ∃ W : Mat n, W ∈ phaseSet V (mid X Y) M ∧
      signal (Y-X) M W = t * signal (Y-X) M Z ∧
      ∃ u : ℂ, u * conj u = 1 ∧
        fringeRate * (t * signal (Y-X) M Z) ≤ |chance W u M Y - chance W u M X| := by
  have hf := uniform_tester hv
  let F := ((Fintype.card n : ℝ)⁻¹) • (1 : Mat n)
  let W := t • Z + (1-t) • F
  have hw : W ∈ phaseSet V (mid X Y) M := by
    refine ⟨hz.1.mix hf.cross_self ht.1 (sub_nonneg.mpr ht.2) (by ring),?_⟩
    rw [show W = t • Z + (1-t) • F from rfl,dilute_loss hf (hx.mid hy)]
    exact (mul_le_of_le_one_left (hz.1.scaledLoss_nonneg M (hx.mid hy)) ht.2).trans hz.2
  have he : signal (Y-X) M W = t * signal (Y-X) M Z :=
    dilute_signal (difference_zero hx hy _ hf) ht.1 Z M
  obtain ⟨u,hu,hh⟩ := chance_optimal X Y W M
  exact ⟨W,hw,he,u,hu,by
    rw [← he,hh]
    exact (fringe_lower hx hy hm hw (he.trans_le hs)).trans (le_abs_self _)⟩

end QuantumLearning.Reset

end

end Papers.quantum_learning_and_measurement
