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

public import Papers.arxiv_2610_02983.Control.PhysicalEquations

/-! Exact summation by parts for arbitrary tests of the original physical forward equation. -/
public noncomputable section

open scoped BigOperators
namespace Papers.arxiv_2610_02983.Physical
variable {X U : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] {N : ℕ}

theorem physical_summation_by_parts (y φ : Fin (N + 1) → X) :
    (∑ i : Fin N, inner ℝ (y i.succ-y i.castSucc) (φ i.castSucc)) =
      inner ℝ (y (Fin.last N)) (φ (Fin.last N))-inner ℝ (y 0) (φ 0)-
        ∑ i : Fin N, inner ℝ (y i.succ) (φ i.succ-φ i.castSucc) := by
  have hpoint (i : Fin N) :
      inner ℝ (y i.succ-y i.castSucc) (φ i.castSucc)+
        inner ℝ (y i.succ) (φ i.succ-φ i.castSucc)=
      inner ℝ (y i.succ) (φ i.succ)-inner ℝ (y i.castSucc) (φ i.castSucc) := by
    simp only [inner_sub_left,inner_sub_right]
    ring
  have hs := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl (fun i _ => hpoint i)
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib] at hs
  have h0 := Fin.sum_univ_succ (fun i => inner ℝ (y i) (φ i))
  have hN := Fin.sum_univ_castSucc (fun i => inner ℝ (y i) (φ i))
  linarith only [hs,h0,hN]

theorem forward_equation_weak_identity {dt : ℝ} (hdt : dt ≠ 0)
    (L : Fin N → X →L[ℝ] X) (B : U →L[ℝ] X)
    (u : Fin N → U) (y φ : Fin (N + 1) → X) (hy : ForwardEquation dt L B u y) :
    -(∑ i : Fin N, inner ℝ (y i.succ) (φ i.succ-φ i.castSucc))+
      dt*(∑ i : Fin N, inner ℝ (L i (y i.succ)) (φ i.castSucc))=
      dt*(∑ i : Fin N, inner ℝ (B (u i)) (φ i.castSucc))+
        inner ℝ (y 0) (φ 0)-inner ℝ (y (Fin.last N)) (φ (Fin.last N)) := by
  have hpoint (i : Fin N) := congrArg (fun x => dt*inner ℝ x (φ i.castSucc)) (hy i)
  simp only [inner_add_left,real_inner_smul_left,mul_add,← mul_assoc,mul_inv_cancel₀ hdt,one_mul]
      at hpoint
  have hs := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl (fun i _ => hpoint i)
  simp only [Finset.sum_add_distrib,← Finset.mul_sum] at hs
  have ht := physical_summation_by_parts y φ
  linarith only [hs,ht]

end Papers.arxiv_2610_02983.Physical
