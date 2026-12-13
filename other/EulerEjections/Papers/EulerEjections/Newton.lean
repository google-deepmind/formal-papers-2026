/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   A sharp free-time criterion for Euler ejections (v1, December 2026).
   Ryan Duff, research direction. AI-assisted research, proofs and text.
   https://github.com/flyryan/three-body-lean/releases/tag/euler-ejections-v1
   Source text licensed where applicable under CC BY 4.0, without warranties.
   https://creativecommons.org/licenses/by/4.0/
   Changes: AI-generated Lean formalization and package adaptation.
   Adapted from flyryan/three-body-lean, aec71ef. See README.md for provenance.
   No endorsement implied.
-/

public import Papers.EulerEjections.Masses

/-!
# The ray solves Newton's gap equations

The first-order energy law implies the inverse-square radial acceleration on
the open interval. At balance its two components equal the differences of
the accelerations of the three physical masses.
-/
public section
noncomputable section
open Set Filter
open scoped Topology
namespace Papers.EulerEjections

lemma Ray.acceleration {U h T : ℝ} {r v : ℝ → ℝ} (H : Ray U h T r v)
    (hu : 0 < U) (hh : 0 ≤ h) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    HasDerivAt v (-U/(r t)^2) t := by
  have hr := H.pos t ht
  have hv := H.outward t ht
  have he := H.energy t ht
  have hvp : 0 < v t := by
    have hp : 0 < 2*h + 2*U/r t := by positivity
    nlinarith
  have hd := (((hasDerivAt_const t (2*U)).div (H.vel t ht) hr.ne').const_add
    (2*h)).sqrt (show 2*h + 2*U/r t ≠ 0 by positivity)
  have hval : Real.sqrt (2*h + 2*U/r t) = v t := by rw [← he, Real.sqrt_sq hv]
  have hEq : v =ᶠ[𝓝 t] fun x => Real.sqrt (2*h + 2*U/r x) := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with x hx
    rw [← H.energy x hx, Real.sqrt_sq (H.outward x hx)]
  apply HasDerivAt.congr_of_eventuallyEq _ hEq
  simp only [Pi.div_apply,hval] at hd
  convert! hd using 1
  field_simp
  ring

namespace Gaps
variable (F : Gaps)

lemma frame_U : F.frame.U = F.k*F.p/F.a + F.k*F.q/F.b + F.k*F.s/(F.a+F.b) := by
  simp [Euler.U,frame,Fin.sum_univ_succ,add_assoc]

lemma force :
    F.frame.U * F.A = F.k*(F.p/F.a^2+F.s/(F.a+F.b)^2) ∧
    F.frame.U * F.B = F.k*(F.q/F.b^2+F.s/(F.a+F.b)^2) := by
  let R := F.k*(F.p/F.a^2+F.s/(F.a+F.b)^2)
  let S := F.k*(F.q/F.b^2+F.s/(F.a+F.b)^2)
  have hc : F.A*S = F.B*R := by
    unfold S R A B
    linear_combination F.k * F.balance
  have hu : F.frame.U = F.a*R + F.b*S := by
    rw [F.frame_U]
    unfold R S
    have ha := F.ha
    have hb := F.hb
    field_simp
    ring
  change F.frame.U * F.A = R ∧ F.frame.U * F.B = S
  rw [hu]
  constructor
  · linear_combination R * F.normal + F.b * hc
  · linear_combination S * F.normal - F.a * hc

end Gaps

namespace Masses
variable (M : Masses) {F : Gaps}

/-- Inward relative accelerations of adjacent bodies when the scale is 1. -/
@[expose] def force₁ (F : Gaps) :=
  M.G*((M.m₁ + M.m₂)/F.a^2 - M.m₃/F.b^2 + M.m₃/(F.a+F.b)^2)
/-- Inward relative acceleration of the second gap at unit radius. -/
@[expose] def force₂ (F : Gaps) :=
  M.G*((M.m₂ + M.m₃)/F.b^2 - M.m₁/F.a^2 + M.m₁/(F.a+F.b)^2)

theorem central (hF : M.Represents F) :
    F.frame.U*F.a = M.force₁ F ∧ F.frame.U*F.b = M.force₂ F := by
  obtain ⟨hp,hq,hs,hk⟩ := hF
  obtain ⟨h1,h2⟩ := F.force
  have hm := M.total_pos
  have hx := M.h₁
  have hy := M.h₂
  have hz := M.h₃
  have ha := F.ha
  have hb := F.hb
  have hu : F.a = (1/M.m₁ + 1/M.m₂)*F.A - (1/M.m₂)*F.B := by
    rw [Gaps.A,Gaps.B,hp,hq,hs]
    field_simp
    unfold total
    ring
  have hw : F.b = (1/M.m₂ + 1/M.m₃)*F.B - (1/M.m₂)*F.A := by
    rw [Gaps.A,Gaps.B,hp,hq,hs]
    field_simp
    unfold total
    ring
  have hu' := congrArg (fun x => F.frame.U*x) hu
  have hw' := congrArg (fun x => F.frame.U*x) hw
  simp only [mul_sub, ← mul_assoc] at hu' hw'
  constructor
  · calc
      _ = (1/M.m₁ + 1/M.m₂)*(F.frame.U*F.A) - (1/M.m₂)*(F.frame.U*F.B) := by
            linarith only [hu']
      _ = _ := by
        rw [h1,h2,force₁,hp,hq,hs,hk]
        field_simp
        ring
  · calc
      _ = (1/M.m₂ + 1/M.m₃)*(F.frame.U*F.B) - (1/M.m₂)*(F.frame.U*F.A) := by
            linarith only [hw']
      _ = _ := by
        rw [h1,h2,force₂,hp,hq,hs,hk]
        field_simp
        ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem newton (hF : M.Represents F) {h T : ℝ} {r v : ℝ → ℝ}
    (H : Ray F.frame.U h T r v) (hh : 0 ≤ h) (e : E) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    HasDerivAt (F.line r v e).v ((-M.force₁ F/r t^2) • e) t ∧
    HasDerivAt (F.line r v e).w ((-M.force₂ F/r t^2) • e) t := by
  have hv := H.acceleration F.frame.U_pos hh ht
  obtain ⟨ha,hb⟩ := M.central hF
  rw [← ha,← hb]
  constructor
  · rw [show -(F.frame.U*F.a)/r t^2 = F.a*(-F.frame.U/r t^2) by ring]
    exact (hv.const_mul F.a).smul_const e
  · rw [show -(F.frame.U*F.b)/r t^2 = F.b*(-F.frame.U/r t^2) by ring]
    exact (hv.const_mul F.b).smul_const e

end Masses
end Papers.EulerEjections
