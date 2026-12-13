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

public import Papers.EulerEjections.Clock

/-! # Physical equal outer masses and all spatial competitors -/
public section
noncomputable section
open scoped RealInnerProductSpace
namespace Papers.EulerEjections

namespace Outer
variable {m G : ℝ}

/-- Two unit outer masses and a positive middle mass. -/
@[expose] def bodies (hm : 0 < m) (hg : 0 < G) : Masses :=
  ⟨1,m,1,G,one_pos,hm,one_pos,hg⟩

/-- Balanced symmetric gaps for unit outer masses. -/
@[expose] def gaps (hm : 0 < m) (hg : 0 < G) : Gaps where
  p := m/(m+2)
  q := m/(m+2)
  s := 1/(m+2)
  k := G*(m+2)
  a := 1/Real.sqrt 2
  b := 1/Real.sqrt 2
  hp := by positivity
  hq := by positivity
  hs := by positivity
  hk := by positivity
  ha := by positivity
  hb := by positivity
  unit := by
    field_simp
    rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    ring
  balance := rfl

variable (hm : 0 < m) (hg : 0 < G)

lemma represents : (bodies hm hg).Represents (gaps hm hg) := by
  simp [Masses.Represents, Masses.total, bodies, gaps, show 1+m+1 = m+2 by ring]

lemma U : (gaps hm hg).frame.U = 2*(G*Real.sqrt 2)*(m+1/4) := by
  rw [Gaps.frame_U]
  simp only [gaps]
  field_simp
  ring

lemma d : (gaps hm hg).d ^ 2 = m/(m+2) := by
  rw [Gaps.dsq]
  simp only [gaps]
  field_simp
  ring

lemma A : (gaps hm hg).A = (gaps hm hg).a := by
  simp only [Gaps.A,gaps]
  field_simp
  ring

lemma L : (gaps hm hg).frame.L = 2*(G*Real.sqrt 2)*(m+2) := by
  let F := gaps hm hg
  have hj : F.j = F.a/F.d := by rw [Gaps.j,A]
  have hl : F.l = -F.j := by
    rw [Gaps.l,Gaps.j,neg_div]
    rfl
  have hb : F.b = F.a := rfl
  have hq : F.q = F.p := rfl
  have h1 : F.frame.L = 2 * (F.k*F.p/F.a) * (1/F.d^2) := by
    simp only [Euler.L,Gaps.frame,Fin.sum_univ_succ]
    simp [hl,hb,hq,hj]
    have ha := F.ha
    have hd := F.dpos
    field_simp
    ring
  rw [h1, d hm hg]
  simp only [F,gaps]
  field_simp

lemma criterion : 8*(gaps hm hg).frame.L ≤ 9*(gaps hm hg).frame.U ↔ 55/4 ≤ m := by
  rw [L,U,← Euler.symmetric_L hm (show 0 < G*Real.sqrt 2 by positivity),
        ← Euler.symmetric_U hm (show 0 < G*Real.sqrt 2 by positivity)]
  exact Euler.symmetric_threshold hm (by positivity)

theorem sharp {h T : ℝ} (hh : 0 ≤ h) (ht : 0 < T)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {e n : E}
    (he : ‖e‖ = 1) (hn : ‖n‖ = 1) (hen : ⟪e, n⟫ = 0) :
    let F := gaps hm hg
    F.Least h T (F.line (Clock.r F.frame.U_pos hh) (Clock.v F.frame.U_pos hh) e) ↔
      55/4 ≤ m :=
  ((gaps hm hg).all_energies hh ht he hn hen).trans (criterion hm hg)

end Outer
end Papers.EulerEjections
