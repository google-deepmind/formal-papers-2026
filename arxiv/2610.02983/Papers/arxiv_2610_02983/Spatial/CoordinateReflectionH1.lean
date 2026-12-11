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

public import Papers.arxiv_2610_02983.Spatial.CoordinateReflectionLp
public import Papers.arxiv_2610_02983.Spatial.FirstComponentJet
public import Papers.arxiv_2610_02983.Spatial.WeakProductComponents

/-! Reflection preserves the original full weak H1 jet and its gradient
energy. The same complete weak tests are used before and after reflection. -/
public noncomputable section

open MeasureTheory Set
open scoped BigOperators
namespace Papers.arxiv_2610_02983.WeakSobolevJet
variable {d : ℕ}

/-- Reflection of a first-order weak Sobolev jet across the coordinate plane at `c`, with the
normal derivative changing sign. -/
@[expose]
def reflectCoordinate (r : Fin d) (c : ℝ) (u : WeakSobolevJet d 1 volume univ) :
    WeakSobolevJet d 1 volume univ :=
  firstComponentJet (coordinateReflectionLp r c (value u))
    (fun i => coordinateReflectionSign r i • coordinateReflectionLp r c
      (derivativeComponent (Sym.cons i Sym.nil) (field 1 u)))
    (fun i => (u.property 0 Sym.nil i).coordinate_reflection r c i)

theorem reflectCoordinate_value (r : Fin d) (c : ℝ) (u : WeakSobolevJet d 1 volume univ) :
    value (reflectCoordinate r c u)=coordinateReflectionLp r c (value u) :=
      firstComponentJet_value _ _ _

theorem reflectCoordinate_gradient (r : Fin d) (c : ℝ) (u : WeakSobolevJet d 1 volume univ)
    (i : Fin d) :
    derivativeComponent (Sym.cons i Sym.nil) (field 1 (reflectCoordinate r c u))=
      coordinateReflectionSign r i • coordinateReflectionLp r c
        (derivativeComponent (Sym.cons i Sym.nil) (field 1 u)) := firstComponentJet_gradient _ _ _ i

theorem reflectCoordinate_involutive (r : Fin d) (c : ℝ) (u : WeakSobolevJet d 1 volume univ) :
    reflectCoordinate r c (reflectCoordinate r c u)=u := by
  apply value_injective isOpen_univ (Filter.Eventually.of_forall fun _ => mem_univ _)
  rw [reflectCoordinate_value,reflectCoordinate_value,coordinateReflectionLp_involutive]

theorem reflectCoordinate_value_norm (r : Fin d) (c : ℝ) (u : WeakSobolevJet d 1 volume univ) :
    ‖value (reflectCoordinate r c u)‖=‖value u‖ := by
  rw [reflectCoordinate_value,coordinateReflectionLp_norm]

theorem reflectCoordinate_gradient_pairing (r : Fin d) (c : ℝ)
    (u v : WeakSobolevJet d 1 volume univ) :
    weakGradientPairing (reflectCoordinate r c u)
      (reflectCoordinate r c v)=weakGradientPairing u v := by
  rw [weakGradientPairing_coordinates,weakGradientPairing_coordinates]
  apply Finset.sum_congr rfl
  intro i _
  rw [reflectCoordinate_gradient,reflectCoordinate_gradient,real_inner_smul_left,
      real_inner_smul_right,
    coordinateReflectionLp_inner_both]
  rw [← mul_assoc, ← pow_two, coordinateReflectionSign_sq, one_mul]

theorem reflectCoordinate_gradient_norm (r : Fin d) (c : ℝ) (u : WeakSobolevJet d 1 volume univ) :
    ‖field 1 (reflectCoordinate r c u)‖=‖field 1 u‖ := by
  have hh := reflectCoordinate_gradient_pairing r c u u
  rw [weakGradientPairing_apply,weakGradientPairing_apply,real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq] at hh
  nlinarith [norm_nonneg (field (m := 1) 1 (reflectCoordinate r c u)),norm_nonneg (field (m :=
    1) 1 u)]

theorem reflectCoordinate_gradient_adjoint (r : Fin d) (c : ℝ)
    (u v : WeakSobolevJet d 1 volume univ) :
    weakGradientPairing (reflectCoordinate r c u) v=weakGradientPairing u (reflectCoordinate r c v)
      := by
  rw [← reflectCoordinate_gradient_pairing r c u (reflectCoordinate r c v),
      reflectCoordinate_involutive]

end Papers.arxiv_2610_02983.WeakSobolevJet
