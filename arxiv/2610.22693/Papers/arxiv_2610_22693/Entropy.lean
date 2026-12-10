/-
Copyright (c) 2026 Thomas Nagler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Nagler
-/
module

public import Papers.arxiv_2610_22693.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog

/-!
# Covering numbers and metric entropy (arXiv:2610.22693v1, Definition 2.3, Lemma C.1)

Function classes are compared in the uniform norm on the unit cube `[0,1]^D`. To avoid
junk values for unbounded functions, the distance `cubeDist f g = sup_{x ∈ [0,1]^D} |f x - g x|`
takes values in `ℝ≥0∞`. The covering number `𝒩(ε, 𝓕, ‖·‖_∞)` of Definition 2.3 is the
smallest cardinality of a finite `ε`-cover by arbitrary functions (`⊤` if none exists), and
the metric entropy is its logarithm, valued in `EReal`.

Lemma C.1 (approximation and entropy) is `coveringNumber_le_of_approxError`.
-/

public section

noncomputable section

open scoped ENNReal

namespace Papers.arxiv_2610_22693

/-- The uniform distance `sup_{x ∈ [0,1]^D} |f x - g x|` on the unit cube, in `ℝ≥0∞`. -/
@[expose] def cubeDist {D : ℕ} (f g : (Fin D → ℝ) → ℝ) : ℝ≥0∞ :=
  ⨆ x ∈ unitCube D, ENNReal.ofReal |f x - g x|

/-- Definition 2.3: the covering number `𝒩(ε, 𝓕, ‖·‖_∞)`, the smallest cardinality of a
finite set `G` of functions such that every `f ∈ 𝓕` is within uniform distance `ε` (on the unit
cube) of some `g ∈ G`; it is `⊤` if no finite cover exists. -/
@[expose] def coveringNumber {D : ℕ} (ε : ℝ) (F : Set ((Fin D → ℝ) → ℝ)) : ℝ≥0∞ :=
  ⨅ (G : Finset ((Fin D → ℝ) → ℝ)) (_ : ∀ f ∈ F, ∃ g ∈ G, cubeDist f g ≤ ENNReal.ofReal ε),
    (G.card : ℝ≥0∞)

/-- Definition 2.3: the metric entropy `log 𝒩(ε, 𝓕, ‖·‖_∞)`, valued in `EReal` (it is `⊤`
when there is no finite cover). -/
@[expose] def metricEntropy {D : ℕ} (ε : ℝ) (F : Set ((Fin D → ℝ) → ℝ)) : EReal :=
  ENNReal.log (coveringNumber ε F)

/-- The uniform approximation error `sup_{f ∈ 𝓗} inf_{g ∈ 𝓖} ‖f - g‖_∞` of the class `𝓗` by
the class `𝓖`, on the unit cube. -/
@[expose] def approxError {D : ℕ} (H G : Set ((Fin D → ℝ) → ℝ)) : ℝ≥0∞ :=
  ⨆ f ∈ H, ⨅ g ∈ G, cubeDist f g

/-- The scalar-valued networks `𝓕_{D,1}(N, L, B)` of Definition 2.2, as a set of functions
`(Fin D → ℝ) → ℝ`. -/
@[expose] def netFns (D N L : ℕ) (B : ℝ) : Set ((Fin D → ℝ) → ℝ) :=
  {g | ∃ φ ∈ fnnClass D 1 N L B, ∀ x, g x = φ x 0}

/-- Triangle inequality for `cubeDist`. -/
theorem cubeDist_triangle {D : ℕ} (f g h : (Fin D → ℝ) → ℝ) :
    cubeDist f h ≤ cubeDist f g + cubeDist g h := by
  unfold cubeDist
  refine iSup₂_le fun x hx => ?_
  calc ENNReal.ofReal |f x - h x|
      ≤ ENNReal.ofReal (|f x - g x| + |g x - h x|) :=
        ENNReal.ofReal_le_ofReal (abs_sub_le _ _ _)
    _ ≤ ENNReal.ofReal |f x - g x| + ENNReal.ofReal |g x - h x| := ENNReal.ofReal_add_le
    _ ≤ _ := add_le_add (le_iSup₂ (f := fun x (_ : x ∈ unitCube D) =>
          ENNReal.ofReal |f x - g x|) x hx)
          (le_iSup₂ (f := fun x (_ : x ∈ unitCube D) => ENNReal.ofReal |g x - h x|) x hx)

/-- Lemma C.1 (approximation and entropy): if `sup_{f ∈ 𝓗} inf_{g ∈ 𝓖} ‖f - g‖_∞ ≤ ε` with
`ε > 0`, then `𝒩(ε, 𝓖, ‖·‖_∞) ≥ 𝒩(3ε, 𝓗, ‖·‖_∞)`. -/
theorem coveringNumber_le_of_approxError {D : ℕ} {H G : Set ((Fin D → ℝ) → ℝ)} {ε : ℝ}
    (hε : 0 < ε) (h : approxError H G ≤ ENNReal.ofReal ε) :
    coveringNumber (3 * ε) H ≤ coveringNumber ε G := by
  unfold coveringNumber
  refine le_iInf₂ fun C hC => iInf₂_le C fun f hf => ?_
  have hlt : ENNReal.ofReal ε < ENNReal.ofReal (2 * ε) :=
    (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith)
  have hf' : (⨅ g ∈ G, cubeDist f g) < ENNReal.ofReal (2 * ε) :=
    lt_of_le_of_lt (le_trans (le_iSup₂ (f := fun f (_ : f ∈ H) => ⨅ g ∈ G, cubeDist f g) f hf)
      h) hlt
  obtain ⟨g, hg⟩ := iInf_lt_iff.1 hf'
  obtain ⟨hgG, hfg⟩ := iInf_lt_iff.1 hg
  obtain ⟨c, hcC, hgc⟩ := hC g hgG
  refine ⟨c, hcC, ?_⟩
  calc cubeDist f c ≤ cubeDist f g + cubeDist g c := cubeDist_triangle f g c
    _ ≤ ENNReal.ofReal (2 * ε) + ENNReal.ofReal ε := add_le_add hfg.le hgc
    _ = ENNReal.ofReal (3 * ε) := by
        rw [← ENNReal.ofReal_add (by positivity) hε.le]
        ring_nf

/-- If every `f ∈ 𝓗` is within uniform distance `a` on the cube of some network
`φ ∈ 𝓕_{D,1}(N, L, B)`, then `sup_{f ∈ 𝓗} inf_{g ∈ netFns D N L B} ‖f - g‖_∞ ≤ a`. -/
theorem approxError_netFns_le {D N L : ℕ} {B a : ℝ} {H : Set ((Fin D → ℝ) → ℝ)}
    (h : ∀ f ∈ H, ∃ φ ∈ fnnClass D 1 N L B, ∀ x ∈ unitCube D, |f x - φ x 0| ≤ a) :
    approxError H (netFns D N L B) ≤ ENNReal.ofReal a := by
  unfold approxError
  refine iSup₂_le fun f hf ↦ ?_
  obtain ⟨φ, hφ, hb⟩ := h f hf
  refine (iInf₂_le (fun x ↦ φ x 0) ⟨φ, hφ, fun _ ↦ rfl⟩).trans ?_
  unfold cubeDist
  exact iSup₂_le fun x hx ↦ ENNReal.ofReal_le_ofReal (hb x hx)

end Papers.arxiv_2610_22693
