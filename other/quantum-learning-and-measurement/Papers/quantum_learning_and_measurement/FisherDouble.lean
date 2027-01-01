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

public import Papers.quantum_learning_and_measurement.FisherExchange
public import Papers.quantum_learning_and_measurement.FisherEnvelope

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Two attained minimax witnesses for an arbitrary joint measurement
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace Phase.Metrology

variable {n k : Type} [Fintype n] [Fintype k] [DecidableEq n] [DecidableEq k]
variable {F G H S X D : Mat n} {U W : Matrix n k ℂ} {V : Submodule ℝ (Mat n)}

variable {m r q b : ℝ}

/-- The scale of the private mismatch. -/
def allowance (m q : ℝ) := (q / cq q) / Real.sqrt m

/-- `hurdle` is given by `b / (2*cq q*m) - r`. -/
def hurdle (m r b q : ℝ) := b / (2*cq q*m) - r

theorem allowance_nonneg (m : ℝ) (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ allowance m q :=
  div_nonneg (ratio_unit hq).1 (Real.sqrt_nonneg _)

theorem allowance_small (hm : 3 ≤ m) (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    allowance m q ^ 2 ≤ 1/3 := by
  have hp : 0 < m := by linarith
  rw [allowance,div_pow,Real.sq_sqrt hp.le,div_le_iff₀ hp]
  obtain ⟨h0,h1⟩ := ratio_unit hq
  nlinarith [mul_nonneg h0 (sub_nonneg.mpr h1)]

theorem gain_hurdle (hm : 0 < m) {a t : ℝ} (h : b ≤ gain m r q a t) :
    hurdle m r b q ≤ allowance m q*a+t := by
  have hc : 0 < cq q := lt_of_lt_of_le zero_lt_one (cq_ge q)
  have hp : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm
  rw [hurdle,sub_le_iff_le_add,div_le_iff₀ (by positivity)]
  refine h.trans (le_of_eq ?_)
  unfold gain allowance
  field_simp
  linear_combination q*a*Real.sq_sqrt hm.le

variable {M : ℕ} {Ω : Type} [Fintype Ω] {E : Ω → Mat (Fin M → n)} [Nonempty n]

omit [DecidableEq k] in
theorem fisher_double (hm : 0 < M) (hv : traceless V) (hx : proc V X)
    (hX : X = U * Uᴴ) (hD : D = W * Uᴴ + U * Wᴴ)
    (hr : 0 ≤ r) (hr' : ∀ F, tester V F → |rp F D| ≤ 2 * r)
    (hE : ∀ y, (E y).PosSemidef) (ht : normalized V (∑ y, E y)) :
    ∃ q ∈ Set.Icc (0:ℝ) 1, ∃ H S, tester V H ∧ S ∈ signedSet V ∧
      ∀ h : Mat k, h.IsHermitian →
        hurdle M r (Real.sqrt (fisher E X D)) q ≤ fit U W (allowance M q) (H,S) h := by
  have hm' : 0 < (M : ℝ) := by exact_mod_cast hm
  choose A ha using fun h => supports_exists hv U (twist U W h)
  have hn (h : Mat k) (hh : h.IsHermitian) : ∃ q ∈ Set.Icc (0:ℝ) 1,
      Real.sqrt (fisher E X D) ≤ response U W M r q (A h) h := by
    refine fisher_envelope_q hv hx hX (hD.trans (twist_tangent U W hh).symm)
      (amp_nonneg (A h).1 (twist U W h)) ?_ (fun _ hf => (ha h).abs hf) hr' hE ht
    intro F hf
    have hl := pow_le_pow_left₀ (amp_nonneg _ _) ((ha h).2.2.1 _ hf) 2
    rwa [amp_sq hf.1] at hl
  obtain ⟨q,hq,hb⟩ := uniform_gauge hm'.le hr ha hn
  refine ⟨q,hq,saddle_fit hv (allowance_nonneg M hq) ?_⟩
  intro h hh
  exact ⟨_,_,(ha h).1,(ha h).2.1,gain_hurdle hm' (hb h hh)⟩

end Phase.Metrology


end

end Papers.quantum_learning_and_measurement
