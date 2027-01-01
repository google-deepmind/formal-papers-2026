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

public import Papers.quantum_learning_and_measurement.ResetBridgeReports

@[expose] public section

namespace Papers.quantum_learning_and_measurement

/-!
# Infimal convolution by positive extension

The second polar set absorbs the Hermitian space.  This permits an
order extension from the diagonal to two independent test arguments.
In particular the first polar set need not be bounded.  This version
will also treat singular midpoints.
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
open _root_.Papers.quantum_learning_and_measurement.Phase
    _root_.Papers.quantum_learning_and_measurement.Phase.Metrology

noncomputable section
namespace QuantumLearning.Reset

variable {n : Type}

/-- `herm` is given by `(1/2 : ℝ) • (X+Xᴴ)`. -/
def herm (X : Mat n) : Mat n := (1/2 : ℝ) • (X+Xᴴ)

lemma herm_self {X : Mat n} (hx : X.IsHermitian) : herm X = X := by
  rw [herm,hx.eq]
  module

lemma herm_adj (X : Mat n) : (herm X).IsHermitian := by
  rw [Matrix.IsHermitian,herm,conjTranspose_smul,star_trivial,conjTranspose_add,
    conjTranspose_conjTranspose,add_comm]

@[simp] lemma herm_zero : herm (0 : Mat n) = 0 := by simp [herm]
lemma herm_add (X Y : Mat n) : herm (X + Y) = herm X + herm Y := by
  rw [herm,herm,herm,conjTranspose_add]
  module

lemma herm_smul (t : ℝ) (X : Mat n) : herm (t • X) = t • herm X := by
  rw [herm,herm,conjTranspose_smul,star_trivial]
  module

lemma rp_herm [Fintype n] {X : Mat n} (hx : X.IsHermitian) (Y : Mat n) :
    rp X (herm Y) = rp X Y := by
  rw [herm,rp_smul,rp_add,rp_conj hx]
  ring

lemma radial_add {S : Set (Mat n)} (hs : Convex ℝ S)
    {s t : ℝ} (hs₀ : 0 ≤ s) (ht₀ : 0 ≤ t) {X Y : Mat n}
    (hx : X ∈ S) (hy : Y ∈ S) :
    ∃ Z ∈ S, (s+t) • Z = s • X + t • Y := by
  rcases (add_nonneg hs₀ ht₀).eq_or_lt with hz|hp
  · exact ⟨X,hx,by rw [show s = 0 by linarith,show t = 0 by linarith];simp⟩
  refine ⟨_,hs hx hy (div_nonneg hs₀ hp.le) (div_nonneg ht₀ hp.le)
    (by rw [← add_div,div_self hp.ne']),?_⟩
  rw [smul_add,smul_smul,smul_smul,mul_div_cancel₀ _ hp.ne',mul_div_cancel₀ _ hp.ne']

/-- Abbreviation for `ℝ × Mat n × Mat n`. -/
abbrev Args (n : Type) := ℝ × Mat n × Mat n

/-- `polarCone` in infimal convolution by positive extension. -/
def polarCone {S T : Set (Mat n)} (hs : Convex ℝ S) (ht : Convex ℝ T)
    (hs₀ : (0 : Mat n) ∈ S) (ht₀ : (0 : Mat n) ∈ T) : PointedCone ℝ (Args n) where
  carrier := {p | 0 ≤ p.1 ∧ (∃ X ∈ S, p.1 • X = herm p.2.1) ∧
    (∃ Y ∈ T, p.1 • Y = herm p.2.2)}
  zero_mem' := ⟨le_rfl,⟨0,hs₀,by simp⟩,⟨0,ht₀,by simp⟩⟩
  add_mem' := by
    rintro ⟨s,A,B⟩ ⟨t,C,D⟩ ⟨hs',⟨X,hx,hA⟩,⟨Y,hy,hB⟩⟩ ⟨ht',⟨Z,hz,hC⟩,⟨W,hw,hD⟩⟩
    obtain ⟨P,hp,hP⟩ := radial_add hs hs' ht' hx hz
    obtain ⟨Q,hq,hQ⟩ := radial_add ht hs' ht' hy hw
    refine ⟨add_nonneg hs' ht',⟨P,hp,?_⟩,⟨Q,hq,?_⟩⟩
    · exact hP.trans (by rw [hA,hC,← herm_add];rfl)
    · exact hQ.trans (by rw [hB,hD,← herm_add];rfl)
  smul_mem' := by
    rintro ⟨t,ht'⟩ ⟨s,A,B⟩ ⟨hs',⟨X,hx,hA⟩,⟨Y,hy,hB⟩⟩
    refine ⟨mul_nonneg ht' hs',⟨X,hx,?_⟩,⟨Y,hy,?_⟩⟩
    · change (t*s) • X = herm (t • A)
      rw [mul_smul,herm_smul,show s • X = herm A from hA]
    · change (t*s) • Y = herm (t • B)
      rw [mul_smul,herm_smul,show s • Y = herm B from hB]

/-- `sameArgs` in infimal convolution by positive extension. -/
def sameArgs (n : Type) : Submodule ℝ (Args n) where
  carrier := {p | p.2.1 = p.2.2}
  zero_mem' := rfl
  add_mem' := fun hx hy => congrArg₂ (· + ·) hx hy
  smul_mem' := fun s _ hx => congrArg (s • ·) hx

variable [Fintype n]

/-- `diagBound` in infimal convolution by positive extension. -/
def diagBound (D : Mat n) (d : ℝ) : Args n →ₗ[ℝ] ℝ where
  toFun p := d*p.1 - rp D p.2.1
  map_add' x y := by
    simp only [Prod.fst_add,Prod.snd_add,rp_add]
    ring
  map_smul' s x := by
    simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul,rp_smul,RingHom.id_apply]
    ring

theorem support_split {D : Mat n} {S T : Set (Mat n)} {d : ℝ}
    (hd : D.IsHermitian) (hs : Convex ℝ S) (ht : Convex ℝ T)
    (hs₀ : (0 : Mat n) ∈ S) (ht₀ : (0 : Mat n) ∈ T)
    (habs : ∀ X : Mat n, X.IsHermitian → ∃ a : ℝ, 0 ≤ a ∧ ∃ Y ∈ T, a • Y = X)
    (hh : ∀ X ∈ S, X ∈ T → rp D X ≤ d) :
    ∃ E R : Mat n, E.IsHermitian ∧ R.IsHermitian ∧ D = E+R ∧
      ∀ X ∈ S, X.IsHermitian → ∀ Y ∈ T, Y.IsHermitian → rp E X + rp R Y ≤ d := by
  let P := polarCone hs ht hs₀ ht₀
  have hpos (p : Args n) (hm : p ∈ sameArgs n) (hp : p ∈ P) :
      0 ≤ diagBound D d p := by
    rcases p with ⟨s,X,Y⟩
    change X = Y at hm
    subst Y
    change 0 ≤ d*s - rp D X
    rcases hp with ⟨h,⟨A,ha,ha'⟩,⟨B,hb,hb'⟩⟩
    change 0 ≤ s at h
    change s • A = herm X at ha'
    change s • B = herm X at hb'
    rw [← rp_herm hd X,← ha',rp_smul]
    rcases h.eq_or_lt with h₀|h₀
    · rw [← h₀]; simp
    have e := (smul_right_injective (Mat n) h₀.ne') (ha'.trans hb'.symm)
    subst B
    linarith only [mul_le_mul_of_nonneg_left (hh A ha hb) h]
  have hshift (p : Args n) : ∃ x : sameArgs n, (x : Args n) + p ∈ P := by
    rcases p with ⟨t,X,Y⟩
    obtain ⟨s,hs',Z,hz,he⟩ := habs _ (herm_adj (-X + Y))
    refine ⟨⟨(s-t,-X,-X),rfl⟩,?_,⟨0,hs₀,?_⟩,⟨Z,hz,?_⟩⟩
    · change 0 ≤ s-t+t
      linarith
    · change (s-t+t) • (0 : Mat n) = herm (-X+X)
      simp
    · change (s-t+t) • Z = herm (-X+Y)
      rw [sub_add_cancel,he]
  obtain ⟨g,hg,hg'⟩ := riesz_extension P ((diagBound D d).toPMap (sameArgs n))
    (fun x hx => hpos x x.property hx) hshift
  let a : Mat n →ₗ[ℝ] ℝ := {
    toFun := fun X => -g (0,X,0)
    map_add' := fun X Y => by
      rw [show ((0,X+Y,0) : Args n) = (0,X,0)+(0,Y,0) by simp,map_add,neg_add]
    map_smul' := fun t X => by
      rw [show ((0,t • X,0) : Args n) = t • (0,X,0) by simp,map_smul,smul_neg]
      rfl }
  obtain ⟨A,hA⟩ := trace_representation a
  refine ⟨herm A,D-herm A,herm_adj _,hd.sub (herm_adj _),by abel,?_⟩
  intro X hx hX Y hy hY
  have h := hg' (1,X,Y) ⟨zero_le_one,⟨X,hx,by change (1:ℝ) • X = herm X; rw [one_smul,
      herm_self hX]⟩,
    ⟨Y,hy,by change (1:ℝ) • Y = herm Y; rw [one_smul,herm_self hY]⟩⟩
  have hdi : g (1,Y,Y) = d - rp D Y := by
    have hi : g (1,Y,Y) = d*1 - rp D Y := hg ⟨(1,Y,Y),rfl⟩
    rwa [mul_one] at hi
  have haux (Z : Mat n) (hz : Z.IsHermitian) : rp (herm A) Z = -g (0,Z,0) := by
    rw [rp_comm,rp_herm hz,rp_comm,hA]
    rfl
  rw [show ((1,X,Y) : Args n) = (1,Y,Y)+(0,X,0)-(0,Y,0) by
    ext <;> simp, map_sub,map_add,hdi] at h
  rw [haux X hX,rp_comm _ Y,rp_sub,rp_comm Y D,rp_comm Y,haux Y hY]
  linarith only [h]

end QuantumLearning.Reset

end

end Papers.quantum_learning_and_measurement
