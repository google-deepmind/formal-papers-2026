/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # The covariance correction at a separated outlier -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Matrix

/-- Applying the limiting correction to the training moments gives both marginal
variances and the off-diagonal residue. The three entries use the same logarithmic slope. -/
theorem outlierCovariance_congruence {a b w s x y p q d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hw : 0 < w) (hs : 0 < s)
    (hsq : s^2 = a*b*(1+w)/(w*(1+a)*(1+b)))
    (hxp : x*p = 1/(1+a) - (1+w)*p/(1+a)^2)
    (hyq : y*q = 1/(1+b) - (1+w)*q/(1+b)^2)
    (hd : d*(1+2*w-w*(1+w)*(p/(1+a)+q/(1+b))) =
      1-w*(1+w)*(p/(a*(1+a))+q/(b*(1+b)))) :
    let α := p*(1-a*d)/2
    let β := q*(1-b*d)/2
    let c := a*b/(2*s*w)*d
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![1+a,-(a/s); -(b/s),1+b]
    A * !![1/2-x*α,s/2; s/2,1/2-y*β] * Aᵀ = !![α,c; c,β] := by
  let m := p*(1-a*d)
  let n := q*(1-b*d)
  have ha₁ : 0 < 1+a := by linarith
  have hb₁ : 0 < 1+b := by linarith
  have hw₁ : 0 < 1+w := by linarith
  have slope : w*(1+w)*(m/(a*(1+a))+n/(b*(1+b))) = 1-(1+2*w)*d := by
    dsimp only [m,n]
    linear_combination (norm := (field_simp; ring)) hd
  have marginal {a x p : ℝ} (h₁ : 0 < 1+a)
      (hp : x*p = 1/(1+a) - (1+w)*p/(1+a)^2) :
      1-x*(p*(1-a*d)) =
        (a*(1+a)*(1+d)+(1+w)*(p*(1-a*d)))/(1+a)^2 := by
    linear_combination (norm := (field_simp; ring)) -(1-a*d)*hp
  have hX : 1-x*m = (a*(1+a)*(1+d)+(1+w)*m)/(1+a)^2 := marginal ha₁ hxp
  have hY : 1-y*n = (b*(1+b)*(1+d)+(1+w)*n)/(1+b)^2 := marginal hb₁ hyq
  have diagEntry {a b x y m n : ℝ} (ha : 0 < a) (hb : 0 < b)
      (hsq : s^2 = a*b*(1+w)/(w*(1+a)*(1+b)))
      (hX : 1-x*m = (a*(1+a)*(1+d)+(1+w)*m)/(1+a)^2)
      (hY : 1-y*n = (b*(1+b)*(1+d)+(1+w)*n)/(1+b)^2)
      (slope : w*(1+w)*(m/(a*(1+a))+n/(b*(1+b))) = 1-(1+2*w)*d) :
      s^2*((1+a)^2*(1-x*m)-2*a*(1+a)-m) + a^2*(1-y*n) = 0 := by
    rw [hsq,hX,hY]
    linear_combination (norm := (field_simp; ring)) (a^2*b/(w*(1+b)))*slope
  have xx := diagEntry ha hb hsq hX hY slope
  have yy := diagEntry hb ha (by simpa [mul_comm,mul_left_comm,mul_assoc] using hsq) hY hX
    (by simpa only [add_comm (n/(b*(1+b)))] using slope)
  have xy : -(1+a)*b*(1-x*m) + s^2*(1+a)*(1+b) + a*b - a*(1+b)*(1-y*n)
      - a*b/w*d = 0 := by
    rw [hsq,hX,hY]
    linear_combination (norm := (field_simp; ring)) -(a*b/w)*slope
  intro α β c A
  have hα : α = m/2 := rfl
  have hβ : β = n/2 := rfl
  rw [hα,hβ]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [A,c,Matrix.mul_apply,Fin.sum_univ_two]
  · linear_combination (norm := (field_simp; ring)) (1/(2*s^2))*xx
  · linear_combination (norm := (field_simp; ring)) (1/(2*s))*xy
  · linear_combination (norm := (field_simp; ring)) (1/(2*s))*xy
  · linear_combination (norm := (field_simp; ring)) (1/(2*s^2))*yy

end Papers.arxiv_2612_50207.SphericalDesign
