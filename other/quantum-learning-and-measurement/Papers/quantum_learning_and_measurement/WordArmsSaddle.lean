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

public import Papers.quantum_learning_and_measurement.WordArmsHorizontal

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Joint minimax for the signed tester pair

The squared norm and the signed phase are evaluated at the same tester.
Compactness of the convex hull is certified by a single mixing weight.
The gauge variable ranges over the whole Hermitian space.
-/

open Matrix Phase Phase.Metrology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

noncomputable section
namespace QuantumLearning.WordArms

variable {n k : Type} [Fintype n] [Fintype k] [DecidableEq n]
  {S : Submodule ℝ (Mat n)} {H D F G : Mat n} {V W : Matrix n k ℂ} {r K : ℝ}

/-- `pairs` is given by `convexJoin ℝ ((fun F => (F,F)) '' {F | tester S F}) ((fun G => (G,-G)) ''
{G | tester S G})`. -/
def pairs (S : Submodule ℝ (Mat n)) : Set (Mat n × Mat n) :=
  convexJoin ℝ ((fun F => (F,F)) '' {F | tester S F})
    ((fun G => (G,-G)) '' {G | tester S G})

theorem pairs_iff : (H,D) ∈ pairs S ↔
    ∃ (F G : Mat n) (p q : ℝ), tester S F ∧ tester S G ∧
      0 ≤ p ∧ 0 ≤ q ∧ p+q = 1 ∧ H = p • F + q • G ∧ D = p • F - q • G := by
  rw [pairs, mem_convexJoin]
  constructor
  · rintro ⟨_,⟨F,hf,rfl⟩,_,⟨G,hg,rfl⟩,p,q,hp,hq,he,h⟩
    refine ⟨F,G,p,q,hf,hg,hp,hq,he,(congrArg Prod.fst h).symm,?_⟩
    rw [sub_eq_add_neg, ← smul_neg]
    exact (congrArg Prod.snd h).symm
  · rintro ⟨F,G,p,q,hf,hg,hp,hq,he,rfl,rfl⟩
    exact ⟨_,⟨F,hf,rfl⟩,_,⟨G,hg,rfl⟩,p,q,hp,hq,he,by simp [sub_eq_add_neg]⟩

theorem pairs_signed (h : (H, D) ∈ pairs S) : ∃ w, Signed S H D w := by
  obtain ⟨F,G,p,q,hf,hg,hp,hq,he,rfl,rfl⟩ := pairs_iff.mp h
  exact ⟨_,signed_mix hf hg hp hq he⟩

theorem pairs_both (hf : tester S F) : (F,F) ∈ pairs S ∧ (F,-F) ∈ pairs S :=
  ⟨pairs_iff.mpr ⟨F,F,1,0,hf,hf,by norm_num,by norm_num,by norm_num,by simp,by simp⟩,
   pairs_iff.mpr ⟨F,F,0,1,hf,hf,by norm_num,by norm_num,by norm_num,by simp,by simp⟩⟩

theorem pairs_convex (S : Submodule ℝ (Mat n)) : Convex ℝ (pairs S) := by
  apply Convex.convexJoin
  · rintro _ ⟨F,hf,rfl⟩ _ ⟨G,hg,rfl⟩ a b ha hb he
    exact ⟨_,tester.mix hf hg ha hb he,rfl⟩
  · rintro _ ⟨F,hf,rfl⟩ _ ⟨G,hg,rfl⟩ a b ha hb he
    exact ⟨_,tester.mix hf hg ha hb he,by simp [add_comm]⟩

theorem pairs_compact [Nonempty n] (S : Submodule ℝ (Mat n)) : IsCompact (pairs S) := by
  let T := {F | tester S F}
  let f := fun z : ℝ × Mat n × Mat n =>
    (z.1 • z.2.1 + (1-z.1) • z.2.2, z.1 • z.2.1 - (1-z.1) • z.2.2)
  have he : pairs S = f '' (Set.Icc (0:ℝ) 1 ×ˢ T ×ˢ T) := by
    ext ⟨H,D⟩
    rw [pairs_iff]
    constructor
    · rintro ⟨F,G,p,q,hf,hg,hp,hq,h,rfl,rfl⟩
      exact ⟨(p,F,G),⟨⟨hp,by linarith⟩,hf,hg⟩,by simp [f,show 1-p=q by linarith]⟩
    · rintro ⟨⟨p,F,G⟩,⟨⟨hp,ht⟩,hf,hg⟩,he⟩
      exact ⟨F,G,p,1-p,hf,hg,hp,sub_nonneg.mpr ht,by ring,
        (congrArg Prod.fst he).symm,(congrArg Prod.snd he).symm⟩
  rw [he]
  exact (isCompact_Icc.prod ((testers_compact S).prod (testers_compact S))).image
    (by unfold f; fun_prop)

/-- The pointwise maximum over the two signs. -/
def charge (V W : Matrix n k ℂ) (r : ℝ) (F : Mat n) :=
  r^2*ampSq F W + 2*r*|tag V W F|

omit [DecidableEq n] in
theorem charge_nonneg (hr : 0 ≤ r) (hf : F.PosSemidef) (V W : Matrix n k ℂ) :
    0 ≤ charge V W r F := by
  have h := ampSq_pos hf W
  unfold charge
  positivity

omit [DecidableEq n] in
theorem joint_linear (V W : Matrix n k ℂ) (r a b : ℝ) (H D F G : Mat n) :
    joint V W r (a • H + b • F) (a • D + b • G) =
      a*joint V W r H D + b*joint V W r F G := by
  rw [joint,joint,joint,tag_sadd]
  simp only [ampSq, rp_comm _ (W*Wᴴ), rp_add, rp_smul]
  ring

theorem joint_le (hr : 0 ≤ r) (h : (H, D) ∈ pairs S)
    (hu : ∀ F, tester S F → charge V W r F ≤ K) : joint V W r H D ≤ K := by
  obtain ⟨F,G,p,q,hf,hg,hp,hq,he,rfl,rfl⟩ := pairs_iff.mp h
  have hc : 0 ≤ 2*r := by positivity
  have h1 : joint V W r F F ≤ K :=
    le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_abs_self _) hc)) (hu F hf)
  have h2 : joint V W r G (-G) ≤ K := by
    rw [joint, show tag V W (-G) = -tag V W G by simp [tag]]
    exact le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (neg_le_abs _) hc)) (hu G hg)
  rw [sub_eq_add_neg, ← smul_neg, joint_linear]
  exact (add_le_add (mul_le_mul_of_nonneg_left h1 hp) (mul_le_mul_of_nonneg_left h2 hq)).trans_eq
    (by rw [← add_mul,he,one_mul])

private def payoff (V W : Matrix n k ℂ) (r : ℝ) (P : Mat n × Mat n) (h : Mat k) :=
  joint V (twist V W h) r P.1 P.2

omit [DecidableEq n] in
private theorem payoff_convex (V W : Matrix n k ℂ) (r : ℝ) (hh : H.PosSemidef) (D : Mat n) :
    ConvexOn ℝ {h : Mat k | h.IsHermitian} (payoff V W r (H,D)) := by
  refine ⟨all_gauges k,?_⟩
  intro h _ g _ a b ha hb he
  have hsq := (pow_le_pow_left₀ (amp_nonneg _ _)
    (twist_amp_mix hh V W h g ha hb he) 2).trans (mixture_square ha hb he _ _)
  simp only [amp_sq hh] at hsq
  simp only [payoff,joint,smul_eq_mul,twist_tag_mix V W D h g he]
  linarith only [mul_le_mul_of_nonneg_left hsq (sq_nonneg r)]

/-- A threshold attainable by opposite signs after each proposed gauge
is witnessed by one signed pair simultaneously for all gauges. -/
theorem joint_saddle [Nonempty n] (hv : traceless S)
    (ht : ∀ h : Mat k, h.IsHermitian → ∃ F, tester S F ∧ K ≤ charge V (twist V W h) r F) :
    ∃ H D w, Signed S H D w ∧ (H,D) ∈ pairs S ∧
      ∀ h : Mat k, h.IsHermitian → K ≤ joint V (twist V W h) r H D := by
  have ne : (pairs S).Nonempty := ⟨_,(pairs_both (uniform_tester hv)).1⟩
  have hc (h : Mat k) : Continuous (fun P => payoff V W r P h) := by
    unfold payoff joint ampSq rp tag
    fun_prop
  have hd (P : Mat n × Mat n) : Continuous (payoff V W r P) := by
    unfold payoff joint ampSq rp tag twist
    fun_prop
  have hconc (h : Mat k) : ConcaveOn ℝ (pairs S) (fun P => payoff V W r P h) := by
    refine ⟨pairs_convex S,?_⟩
    rintro ⟨H,D⟩ _ ⟨F,G⟩ _ a b _ _ _
    simp only [payoff, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul, joint_linear]
    exact le_rfl
  have hx : ∀ h ∈ {h : Mat k | h.IsHermitian}, ∃ P ∈ pairs S, K ≤ payoff V W r P h := by
    intro h hh
    obtain ⟨F,hf,hk⟩ := ht h hh
    unfold charge at hk
    rcases le_total 0 (tag V (twist V W h) F) with h'|h'
    · rw [abs_of_nonneg h'] at hk
      exact ⟨_,(pairs_both hf).1,hk⟩
    · rw [abs_of_nonpos h'] at hk
      refine ⟨_,(pairs_both hf).2,?_⟩
      simpa only [payoff, joint, tag, Matrix.mul_neg, Matrix.neg_mul, trace_neg, Complex.neg_im]
        using hk
  obtain ⟨⟨H,D⟩,hp,he⟩ := common_threshold (b := K) (f := payoff V W r)
    ne (pairs_convex S) (pairs_compact S) (all_gauges k)
    (fun h _ => hc h) (fun h _ => hconc h)
    (fun P _ => (hd P).continuousOn.lowerSemicontinuousOn)
    (fun ⟨_,_⟩ h => payoff_convex V W r (pairs_signed h).choose_spec.total.1 _) hx
  exact ⟨H,D,_,(pairs_signed hp).choose_spec,hp,he⟩

end QuantumLearning.WordArms

end

end Papers.quantum_learning_and_measurement
