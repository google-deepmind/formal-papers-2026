/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-! # Analytic divided differences in the last coordinate -/

@[expose] public section
namespace Papers.arxiv_2612_50207
open Filter
open scoped Topology ContDiff

/-- An analytic extension of the quotient (f(p,s) − f(p,0))/s, locally at (p,0). -/
def HasAnalyticSecant (f : (ℝ × ℝ) × ℝ → ℝ) (p : ℝ × ℝ) : Prop :=
  ContDiffAt ℝ ω f (p,0) ∧ ∃ d : (ℝ × ℝ) × ℝ → ℝ, ContDiffAt ℝ ω d (p,0) ∧
    ∀ᶠ a in 𝓝 (p,(0 : ℝ)), f a - f (a.1,0) = a.2 * d a

namespace HasAnalyticSecant
private abbrev Z := (ℝ × ℝ) × ℝ
variable {p : ℝ × ℝ} {f g : (ℝ × ℝ) × ℝ → ℝ}

theorem param {u : ℝ × ℝ → ℝ} (hu : ContDiffAt ℝ ω u p) :
    HasAnalyticSecant (fun a ↦ u a.1) p :=
  ⟨hu.comp (p,0) contDiffAt_fst,fun _ ↦ 0,contDiffAt_const,by simp⟩

theorem coord (p : ℝ × ℝ) : HasAnalyticSecant Prod.snd p :=
  ⟨contDiffAt_snd,fun _ ↦ 1,contDiffAt_const,by simp⟩

private theorem axis (hf : HasAnalyticSecant f p) :
    ContDiffAt ℝ ω (fun a : Z ↦ f (a.1,0)) (p,0) :=
  hf.1.comp (p,0) (contDiffAt_fst.prodMk contDiffAt_const)

theorem add (hf : HasAnalyticSecant f p) (hg : HasAnalyticSecant g p) :
    HasAnalyticSecant (fun a ↦ f a + g a) p := by
  obtain ⟨af,F,hF,dF⟩ := hf
  obtain ⟨ag,G,hG,dG⟩ := hg
  refine ⟨af.add ag,fun a ↦ F a + G a,hF.add hG,?_⟩
  filter_upwards [dF,dG] with a h k
  linear_combination h + k

theorem sub (hf : HasAnalyticSecant f p) (hg : HasAnalyticSecant g p) :
    HasAnalyticSecant (fun a ↦ f a - g a) p := by
  obtain ⟨af,F,hF,dF⟩ := hf
  obtain ⟨ag,G,hG,dG⟩ := hg
  refine ⟨af.sub ag,fun a ↦ F a - G a,hF.sub hG,?_⟩
  filter_upwards [dF,dG] with a h k
  linear_combination h - k

theorem mul (hf : HasAnalyticSecant f p) (hg : HasAnalyticSecant g p) :
    HasAnalyticSecant (fun a ↦ f a * g a) p := by
  have hbase := hf.axis
  obtain ⟨af,F,hF,dF⟩ := hf
  obtain ⟨ag,G,hG,dG⟩ := hg
  refine ⟨af.mul ag,fun a ↦ F a * g a + f (a.1,0) * G a,(hF.mul ag).add (hbase.mul hG),?_⟩
  filter_upwards [dF,dG] with a h k
  linear_combination g a * h + f (a.1,0) * k

theorem sq (hf : HasAnalyticSecant f p) : HasAnalyticSecant (fun a ↦ f a ^ 2) p := by
  simpa only [pow_two] using hf.mul hf

theorem div (hf : HasAnalyticSecant f p) (hg : HasAnalyticSecant g p) (hn : g (p,0) ≠ 0) :
    HasAnalyticSecant (fun a ↦ f a / g a) p := by
  have hf0 := hf.axis
  have hg0 := hg.axis
  obtain ⟨af,F,hF,dF⟩ := hf
  obtain ⟨ag,G,hG,dG⟩ := hg
  refine ⟨af.div ag hn,fun a ↦ (F a - f (a.1,0)/g (a.1,0)*G a)/g a,
    (hF.sub ((hf0.div hg0 hn).mul hG)).div ag hn,?_⟩
  filter_upwards [dF,dG,ag.continuousAt.eventually_ne hn,hg0.continuousAt.eventually_ne hn]
    with a h k h₁ h₂
  change g (a.1,0) ≠ 0 at h₂
  field_simp [h₁,h₂]
  linear_combination g (a.1,0) * h - f (a.1,0) * k

theorem sqrt (hf : HasAnalyticSecant f p) (hp : 0 < f (p,0)) :
    HasAnalyticSecant (fun a ↦ Real.sqrt (f a)) p := by
  have af0 := hf.axis
  obtain ⟨af,F,hF,dF⟩ := hf
  have hfroot := af.sqrt hp.ne'
  have hsum := hfroot.add (af0.sqrt hp.ne')
  have hn := (add_pos (Real.sqrt_pos.mpr hp) (Real.sqrt_pos.mpr hp)).ne'
  refine ⟨hfroot,fun a ↦ F a / (Real.sqrt (f a)+Real.sqrt (f (a.1,0))),hF.div hsum hn,?_⟩
  filter_upwards [dF,af.continuousAt.eventually (lt_mem_nhds hp),
    af0.continuousAt.eventually (lt_mem_nhds hp)] with a h h₁ h₂
  have hn' := (add_pos (Real.sqrt_pos.mpr h₁) (Real.sqrt_pos.mpr h₂)).ne'
  rw [← mul_div_assoc,eq_div_iff hn']
  nlinarith only [Real.sq_sqrt h₁.le,Real.sq_sqrt h₂.le,h]

end HasAnalyticSecant
end Papers.arxiv_2612_50207
