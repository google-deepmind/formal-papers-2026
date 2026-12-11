module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qi Lü and Yu Wang, "From Continuous to
   Fully Discrete Carleman Estimates: A Transfer Principle for Parabolic Schemes",
   arXiv:2610.02983v2, https://arxiv.org/abs/2610.02983v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Copyright (c) 2026 Yu Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yu Wang
-/

public import Papers.arxiv_2610_02983.Continuous.FormOperator
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Real sine/cosine frequency equations for the original associated operator.
A skew time-frequency coupling is solved by the original coercive form, on
the full infinite-dimensional energy space. No spectral decomposition or
assumed continuous solution is used. -/
public noncomputable section

open InnerProductSpace
open scoped BigOperators
namespace Papers.arxiv_2610_02983.CoerciveForm
variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] (b : CoerciveForm H V)

/-- The Hilbert product of two copies of the energy space, representing the cosine and sine
components at one frequency. -/
abbrev FrequencySpace := PiLp 2 (fun _ : Fin 2 => V)

/-- Projection onto the selected frequency component followed by the energy-space embedding into
the ambient Hilbert space. -/
@[expose]
def frequencyProjection (i : Fin 2) : FrequencySpace (V := V) →L[ℝ] H :=
  b.embed.comp (PiLp.proj 2 (fun _ : Fin 2 => V) i)

/-- The shifted energy form on both frequency components, coupled by the skew-symmetric cross
term with coefficient ω. -/
@[expose]
def frequencyForm (r ω : ℝ) : FrequencySpace (V := V) →L[ℝ] FrequencySpace (V := V) →L[ℝ] ℝ :=
  (b.shiftedForm r).bilinearComp (PiLp.proj 2 (fun _ : Fin 2 => V) 0)
    (PiLp.proj 2 (fun _ : Fin 2 => V) 0) +
  (b.shiftedForm r).bilinearComp (PiLp.proj 2 (fun _ : Fin 2 => V) 1)
    (PiLp.proj 2 (fun _ : Fin 2 => V) 1) +
  ω • (((innerSL ℝ).bilinearComp (b.frequencyProjection 1) (b.frequencyProjection 0) :
    FrequencySpace (V := V) →L[ℝ] FrequencySpace (V := V) →L[ℝ] ℝ) -
    ((innerSL ℝ).bilinearComp (b.frequencyProjection 0) (b.frequencyProjection 1) :
      FrequencySpace (V := V) →L[ℝ] FrequencySpace (V := V) →L[ℝ] ℝ))

theorem frequencyForm_apply (r ω : ℝ) (u v : FrequencySpace (V := V)) :
    b.frequencyForm r ω u v =
      b.shiftedForm r (u.ofLp 0) (v.ofLp 0) + b.shiftedForm r (u.ofLp 1) (v.ofLp 1) +
      ω * (inner ℝ (b.embed (u.ofLp 1)) (b.embed (v.ofLp 0)) -
        inner ℝ (b.embed (u.ofLp 0)) (b.embed (v.ofLp 1))) := rfl

theorem frequencyForm_coercive {r : ℝ} (hr : 0 ≤ r) (ω : ℝ) :
    IsCoercive (b.frequencyForm r ω) := by
  obtain ⟨c, hc, hb⟩ := b.shiftedForm_coercive hr
  refine ⟨c, hc, fun u => ?_⟩
  rw [b.frequencyForm_apply, real_inner_comm (b.embed (u.ofLp 0)) (b.embed (u.ofLp 1))]
  have hn : ‖u‖ ^ 2 = ‖u.ofLp 0‖ ^ 2 + ‖u.ofLp 1‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  nlinarith [hb (u.ofLp 0), hb (u.ofLp 1)]

/-- The load functional pairing f with the embedded cosine component and k with the embedded
sine component. -/
@[expose] def frequencyLoad (f k : H) : FrequencySpace (V := V) →L[ℝ] ℝ :=
  (b.loadFunctional f).comp (PiLp.proj 2 (fun _ : Fin 2 => V) 0) +
  (b.loadFunctional k).comp (PiLp.proj 2 (fun _ : Fin 2 => V) 1)

theorem frequencyLoad_apply (f k : H) (v : FrequencySpace (V := V)) :
    b.frequencyLoad f k v = inner ℝ f (b.embed (v.ofLp 0)) +
      inner ℝ k (b.embed (v.ofLp 1)) := rfl

variable [CompleteSpace V]

/-- The variational solution in the two-component energy space at frequency ω and nonnegative
shift r, with load components f and k. -/
@[expose]
def frequencyEnergy (r : ℝ) (hr : 0 ≤ r) (ω : ℝ) (f k : H) : FrequencySpace (V := V) :=
  variationalSolve (b.frequencyForm r ω) (b.frequencyForm_coercive hr ω) (b.frequencyLoad f k)

theorem frequencyEnergy_test_zero (r : ℝ) (hr : 0 ≤ r) (ω : ℝ) (f k : H) (w : V) :
    b.form ((b.frequencyEnergy r hr ω f k).ofLp 0) w =
      inner ℝ (f - r • b.embed ((b.frequencyEnergy r hr ω f k).ofLp 0) -
        ω • b.embed ((b.frequencyEnergy r hr ω f k).ofLp 1)) (b.embed w) := by
  have he := variationalSolve_spec (b.frequencyForm r ω) (b.frequencyForm_coercive hr ω)
    (b.frequencyLoad f k) (PiLp.single 2 0 w : FrequencySpace (V := V))
  change b.frequencyForm r ω (b.frequencyEnergy r hr ω f k) _ = _ at he
  rw [b.frequencyForm_apply, b.frequencyLoad_apply] at he
  simp only [PiLp.single_apply, ite_true, show (1 : Fin 2) ≠ 0 by decide, ite_false,
    map_zero, inner_zero_right, add_zero, sub_zero, b.shiftedForm_apply] at he
  rw [inner_sub_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left]
  linarith

theorem frequencyEnergy_test_one (r : ℝ) (hr : 0 ≤ r) (ω : ℝ) (f k : H) (w : V) :
    b.form ((b.frequencyEnergy r hr ω f k).ofLp 1) w =
      inner ℝ (k - r • b.embed ((b.frequencyEnergy r hr ω f k).ofLp 1) +
        ω • b.embed ((b.frequencyEnergy r hr ω f k).ofLp 0)) (b.embed w) := by
  have he := variationalSolve_spec (b.frequencyForm r ω) (b.frequencyForm_coercive hr ω)
    (b.frequencyLoad f k) (PiLp.single 2 1 w : FrequencySpace (V := V))
  change b.frequencyForm r ω (b.frequencyEnergy r hr ω f k) _ = _ at he
  rw [b.frequencyForm_apply, b.frequencyLoad_apply] at he
  simp only [PiLp.single_apply, ite_true, show (0 : Fin 2) ≠ 1 by decide, ite_false,
    map_zero, inner_zero_right, zero_add, zero_sub, b.shiftedForm_apply] at he
  rw [inner_add_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left]
  linarith

/-- The cosine component of the frequency solution, equipped with its operator value as an
element of the form's operator domain. -/
@[expose]
def frequencyCos (r : ℝ) (hr : 0 ≤ r) (ω : ℝ) (f k : H) : b.domain :=
  b.domainElement ((b.frequencyEnergy r hr ω f k).ofLp 0)
    (f - r • b.embed ((b.frequencyEnergy r hr ω f k).ofLp 0) -
      ω • b.embed ((b.frequencyEnergy r hr ω f k).ofLp 1))
    (b.frequencyEnergy_test_zero r hr ω f k)

/-- The sine component of the frequency solution, equipped with its operator value as an element
of the form's operator domain. -/
@[expose]
def frequencySin (r : ℝ) (hr : 0 ≤ r) (ω : ℝ) (f k : H) : b.domain :=
  b.domainElement ((b.frequencyEnergy r hr ω f k).ofLp 1)
    (k - r • b.embed ((b.frequencyEnergy r hr ω f k).ofLp 1) +
      ω • b.embed ((b.frequencyEnergy r hr ω f k).ofLp 0))
    (b.frequencyEnergy_test_one r hr ω f k)

theorem frequencyCos_equation (r : ℝ) (hr : 0 ≤ r) (ω : ℝ) (f k : H) :
    b.operator (b.frequencyCos r hr ω f k) + r • (b.frequencyCos r hr ω f k : H) +
      ω • (b.frequencySin r hr ω f k : H) = f := by
  rw [frequencyCos, b.operator_domainElement]
  change (f - r • b.embed ((b.frequencyEnergy r hr ω f k).ofLp 0) -
    ω • b.embed ((b.frequencyEnergy r hr ω f k).ofLp 1)) +
    r • b.embed ((b.frequencyEnergy r hr ω f k).ofLp 0) +
    ω • b.embed ((b.frequencyEnergy r hr ω f k).ofLp 1) = f
  abel

theorem frequencySin_equation (r : ℝ) (hr : 0 ≤ r) (ω : ℝ) (f k : H) :
    b.operator (b.frequencySin r hr ω f k) + r • (b.frequencySin r hr ω f k : H) -
      ω • (b.frequencyCos r hr ω f k : H) = k := by
  rw [frequencySin, b.operator_domainElement]
  change (k - r • b.embed ((b.frequencyEnergy r hr ω f k).ofLp 1) +
    ω • b.embed ((b.frequencyEnergy r hr ω f k).ofLp 0)) +
    r • b.embed ((b.frequencyEnergy r hr ω f k).ofLp 1) -
    ω • b.embed ((b.frequencyEnergy r hr ω f k).ofLp 0) = k
  abel
end Papers.arxiv_2610_02983.CoerciveForm
