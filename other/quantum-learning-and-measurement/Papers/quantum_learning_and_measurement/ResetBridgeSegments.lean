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

public import Papers.quantum_learning_and_measurement.ResetBridgeChord

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# From endpoint certificates to a continuum of priors
-/

open Matrix Phase Phase.UnitaryMemory QuantumLearning.CombFactor
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
  InnerProductSpace Kronecker

noncomputable section
namespace QuantumLearning.GatePair


namespace Gap

variable {G H P Q : Gram} {x d p : ℝ} {γ : Angle} {t : Tree}


namespace Face
variable {f g : Face}


variable {a b u v : ℝ}

lemma circle_sample (hu : 0 ≤ u) (hu' : u < 1) (h : sample t (X u) (D u) v)
    (r : ℝ) (hr : 0 ≤ r) :
    ∃ P : Gram, P.Represents r (r*D u) (r*X u) ∧ P.ClassicalPrior ∧
      t.value false false P ≤ r*v := by
  have he : (D u)^2+(X u)^2=1^2 := (circle u).trans (one_pow _).symm
  obtain ⟨Q,hQ⟩ := Gram.make zero_le_one (X_pos hu hu').le he.le
  have hh := hQ.scale hr
  rw [mul_one] at hh
  refine ⟨Q.scale r hr,hh,Gram.scale_rank (hQ.pure he) hr,?_⟩
  rw [Tree.scale_eq]
  exact mul_le_mul_of_nonneg_left (h Q hQ) hr

/-- `Margin` is given by `sample t (X u) (D u) (f.amount 1 (D u) (X u)-f.B*slack a b)`. -/
def Margin (f : Face) (t : Tree) (a b u : ℝ) :=
  sample t (X u) (D u) (f.amount 1 (D u) (X u)-f.B*slack a b)

/-- `Covers` is given by `∀ G : Gram, G.ClassicalPrior → G.mass = 1 → G.bias ∈ Set.Icc (D a) (D b)
→ t.value false false G ≤ f.fee G`. -/
def Covers (f : Face) (t : Tree) (a b : ℝ) :=
  ∀ G : Gram, G.ClassicalPrior → G.mass = 1 → G.bias ∈ Set.Icc (D a) (D b) →
    t.value false false G ≤ f.fee G

lemma mix {d : ℝ} (ha : a < b) (hd : d ∈ Set.Icc a b) :
    ∃ r s : ℝ, 0 ≤ r ∧ 0 ≤ s ∧ r+s=1 ∧ d=r*a+s*b := by
  have hp := sub_pos.mpr ha
  exact ⟨(b-d)/(b-a),(d-a)/(b-a),
    div_nonneg (sub_nonneg.mpr hd.2) hp.le,div_nonneg (sub_nonneg.mpr hd.1) hp.le,
    by field_simp;ring,by field_simp;ring⟩

theorem segment (hf : 0 ≤ f.B) (ha : 0 ≤ a) (hb : a < b) (hc : b < 1)
    (hl : f.Margin t a b a) (hr : f.Margin t a b b) : f.Covers t a b := by
  intro G hg hm hd
  obtain ⟨r,s,h₁,h₂,h₃,h₄⟩ := mix (D_order ha hb hc.le) hd
  obtain ⟨P,hp,hp',hp''⟩ := circle_sample ha (hb.trans hc) hl r h₁
  obtain ⟨Q,hq,hq',hq''⟩ := circle_sample (ha.trans hb.le) hc hr s h₂
  have he := Gram.pure_iff.mp hg
  rw [hm,one_pow] at he
  have hh := chord_bound ha hb.le hc h₁ h₂ h₃ G.link_nonneg
    ((D_nonneg ha).trans hd.1) he hd.2 h₄
  have hx := (X_pos (ha.trans hb.le) hc).trans_le
    (arc_order G.link_nonneg ((D_nonneg ha).trans hd.1) he hd.2)
  have hm' : G.mass = P.mass + Q.mass := by rw [hm,hp.1,hq.1,h₃]
  have hd' : G.bias = P.bias + Q.bias := by rw [hp.2.1,hq.2.1,h₄]
  unfold Gram.mass at hm'
  unfold Gram.bias at hd'
  refine (t.convex_prior false hg hp' hq' hx (by linarith only [hm',hd'])
    (by linarith only [hm',hd'])).trans ((add_le_add hp'' hq'').trans ?_)
  rw [fee,hm,h₄]
  unfold amount
  linarith only [mul_le_mul_of_nonneg_left hh hf,
    congrArg (fun z => z*(f.A-f.B*slack a b)) h₃]

lemma Covers.join (h : f.Covers t a b) (h' : f.Covers t b u) : f.Covers t a u := by
  intro G hg hm hd
  rcases le_total G.bias (D b) with hh|hh
  · exact h G hg hm ⟨hd.1,hh⟩
  · exact h' G hg hm ⟨hh,hd.2⟩

theorem complete {m : Menu} {next : Fin m.L → Tree}
    (hf : 0 ≤ f.B) (he : 0 ≤ f.E)
    (h : f.Covers (Tree.node m next) 0 (3 / 5))
    (ht : 1 ≤ f.amount 1 1 (X (3 / 5))) : f.Bound (Tree.node m next) := by
  refine lift hf (sign he ?_)
  intro G hg hm hd
  rcases le_total G.bias (D (3/5)) with hh|hh
  · exact h G hg hm ⟨by simpa [D] using hd,hh⟩
  have hl : G.link ≤ X (3/5) := by
    have hp := X_pos (by norm_num : (0:ℝ) ≤ 3/5) (by norm_num)
    have h₁ := Gram.pure_iff.mp hg
    rw [hm,one_pow] at h₁
    have h₂ := pow_le_pow_left₀ (D_nonneg (by norm_num : (0:ℝ) ≤ 3/5)) hh 2
    exact le_of_sq_le_sq (by linarith only [h₁,circle (3/5),h₂]) hp.le
  refine ((Tree.node m next).bounded false false G).trans (hm.trans_le (ht.trans ?_))
  rw [fee,hm]
  exact sub_le_sub (sub_le_sub le_rfl (mul_le_mul_of_nonneg_left hl hf))
    (mul_le_mul_of_nonneg_left (G.bias_le.trans_eq hm) he)

end Face
end Gap
end QuantumLearning.GatePair

end

end Papers.quantum_learning_and_measurement
