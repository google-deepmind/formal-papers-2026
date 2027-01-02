/-
Copyright (c) 2026 Pratik Patil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2612_50207.JointTraceExpansion
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-! # Joint analytic quadratic remainders for the two signed traces -/

@[expose] public section
namespace Papers.arxiv_2612_50207.SphericalDesign
open Filter Set
open scoped Topology ContDiff

private abbrev Z := (ℝ × ℝ) × ℝ
private noncomputable def discr (γ l w : ℝ) := Real.sqrt ((1+γ+l)^2-4*γ+4*l*w)

private theorem xi_increment {γ l w s : ℝ} (hγ : 0 < γ) (hl : 0 < l)
    (hw : 0 < w) (hv : 0 < w+s) :
    scalarXi γ l (w+s) - scalarXi γ l w =
      s * (2 / (discr γ l (w+s) + discr γ l w)) := by
  let d := discr γ l w
  let a := discr γ l (w+s)
  have hd : 0 < d := Real.sqrt_pos.mpr (scalar_root_spec hγ hl hw.le).1
  have ha : 0 < a := Real.sqrt_pos.mpr (scalar_root_spec hγ hl hv.le).1
  have sq : a^2-d^2 = 4*l*s := by
    dsimp only [a,d,discr]
    rw [Real.sq_sqrt (scalar_root_spec hγ hl hv.le).1.le,
      Real.sq_sqrt (scalar_root_spec hγ hl hw.le).1.le]
    ring
  change (γ-((1+γ+l)-a)/2)/l - (γ-((1+γ+l)-d)/2)/l = s*(2/(a+d))
  field_simp [hl.ne',(add_pos ha hd).ne']
  nlinarith only [sq]

-- Scalar algebra after rationalizing ξ and taking the divided difference of K.
private theorem trace_remainder_identity {x x₀ e t d h s r K K₀ J : ℝ}
    (he : e ≠ 0) (ht : t ≠ 0) (hd : d ≠ 0) (hr : r ≠ 0)
    (ht' : t = e+h^2) (hh : -s*r = h) (hx : x-x₀ = s*(2/d))
    (hK : K = 2/(d*r)) (hJ : K-K₀ = s*J) :
    x/t = x₀/e - (K₀/e)*h + h^2 * ((J/r - x₀/e + (K₀/e)*h)/t) := by
  have h₁ : x-x₀ = -h*K := by rw [hx,← hh,hK]; field
  have h₂ : -(h*(K-K₀)) = h^2*(J/r) := by rw [hJ,← hh]; field
  field_simp [he,ht,hr]
  rw [ht'] at *
  linear_combination (norm := (field_simp [hr]; ring)) (e*r)*h₁ + (e*r)*h₂

private theorem marginal_remainder {g k γ : ℝ} {p : ℝ × ℝ} {l : ℝ × ℝ → ℝ} {S : Z → ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx : 0 < p.1) (hy : 0 < p.2) (hγ : 0 < γ)
    (hl : 0 < l p) (al : ContDiffAt ℝ ω l p)
    (hS : AnalyticAt ℝ S (p,0)) (hz : S (p,0) = 0)
    (hi : ∀ᶠ a in 𝓝 (p,(0 : ℝ)), signedEdgeCoordinate g k (a.1,S a) = a.2 ∧
      scalarSpectral g k a.1.1 a.1.2 (stationaryPoint g k a.1 + S a) =
        (candidateEdgeValues g k a.1).1 + a.2^2) :
    let W := stationaryPoint g k
    let E := fun q ↦ (candidateEdgeValues g k q).1
    let m := fun q ↦ scalarXi γ (l q) (W q) / E q
    ∃ R : Z → ℝ, AnalyticAt ℝ R (p,0) ∧ ∀ᶠ a in 𝓝 (p,(0 : ℝ)),
      scalarXi γ (l a.1) (W a.1 + S a) / scalarSpectral g k a.1.1 a.1.2 (W a.1+S a) =
        m a.1 - signedTraceSlope g k γ (l a.1) a.1 * a.2 + a.2^2 * R a := by
  intro W E m
  let b := (p,(0 : ℝ))
  let B := edgeQuadraticFactor g k
  let G (a : Z) := (a.1,S a)
  let V (a : Z) := W a.1+a.2
  let D (a : Z) := discr γ (l a.1) (V a)
  let D₀ (q : ℝ × ℝ) := discr γ (l q) (W q)
  let K (a : Z) := 2 / ((D a + D₀ a.1) * Real.sqrt (B a))
  let C (q : ℝ × ℝ) := K (q,0)/E q
  have hGb : G b = b := Prod.ext rfl hz
  have aG : AnalyticAt ℝ G b := (contDiffAt_fst.prodMk hS.contDiffAt).analyticAt
  have lim : Tendsto G (𝓝 b) (𝓝 b) := by simpa only [hGb] using aG.continuousAt.tendsto
  have hW : ContDiffAt ℝ ω W p := (stationaryPoint_analyticOnNhd hg hk p ⟨hx,hy⟩).contDiffAt
  have hw : 0 < W p := (stationaryPoint_spec hg hk hx hy).1
  have hv : 0 < V b := by simpa [V,b] using hw
  have hV : HasAnalyticSecant V p := (HasAnalyticSecant.param hW).add (HasAnalyticSecant.coord p)
  have const (c : ℝ) : HasAnalyticSecant (fun _ ↦ c) p := HasAnalyticSecant.param contDiffAt_const
  have hL := HasAnalyticSecant.param al
  have hD : HasAnalyticSecant D p :=
    ((((const (1+γ)).add hL).sq.sub (const (4*γ))).add (((const 4).mul hL).mul hV)).sqrt
      (scalar_root_spec hγ hl hv.le).1
  have aD₀ : ContDiffAt ℝ ω D₀ p := by
    have h := (scalar_root_spec hγ hl hw.le).1
    dsimp only [D₀,discr]
    fun_prop (disch := exact h.ne')
  have hb : 0 < B b := (edgeQuadraticFactor_at_zero hg hk hx hy).2
  have hR := (edgeQuadraticFactor_hasAnalyticSecant hg hk hx hy).sqrt hb
  have hd : 0 < D b := Real.sqrt_pos.mpr (scalar_root_spec hγ hl hv.le).1
  have hd₀ : 0 < D₀ p := Real.sqrt_pos.mpr (scalar_root_spec hγ hl hw.le).1
  have hK : HasAnalyticSecant K p := (const 2).div ((hD.add (HasAnalyticSecant.param aD₀)).mul hR)
    (mul_pos (add_pos hd hd₀) (Real.sqrt_pos.mpr hb)).ne'
  obtain ⟨aK,J,aJ,hJ⟩ := hK
  have aE : ContDiffAt ℝ ω E p := contDiffAt_fst.comp p
    (candidateEdgeValues_analyticOnNhd hg hk p ⟨hx,hy⟩).contDiffAt
  have he : 0 < E p := (scalar_dyson_solution hg hk hx hy hw).1
  have am : ContDiffAt ℝ ω m p :=
    (((scalarXi_joint_analyticAt hγ hl hw.le).fun_comp_of_eq (al.prodMk hW).analyticAt rfl).fun_div
      aE.analyticAt he.ne').contDiffAt
  have aAxis : AnalyticAt ℝ (fun q : ℝ × ℝ ↦ (q,(0 : ℝ))) p := by fun_prop
  have aC : ContDiffAt ℝ ω C p :=
    ((aK.analyticAt.fun_comp_of_eq aAxis rfl).fun_div aE.analyticAt he.ne').contDiffAt
  have cb : ContinuousAt (fun q : ℝ × ℝ ↦ B (q,0)) p :=
    ((edgeQuadraticFactor_analyticAt hg hk hx hy (s := 0) (by simpa using hw)).fun_comp_of_eq
      aAxis rfl).continuousAt
  let T (a : Z) := E a.1 + a.2^2
  have aT : ContDiffAt ℝ ω T b := by dsimp only [T]; fun_prop
  have htb : 0 < T b := by simpa [T,b] using he
  have aj := aJ.analyticAt.fun_comp_of_eq aG hGb
  have ar := hR.1.analyticAt.fun_comp_of_eq aG hGb
  have hrb : Real.sqrt (B (G b)) ≠ 0 := by rw [hGb]; exact (Real.sqrt_pos.mpr hb).ne'
  refine ⟨fun a ↦ (J (G a)/Real.sqrt (B (G a)) - m a.1 + C a.1*a.2)/T a,?_,?_⟩
  · apply ContDiffAt.analyticAt
    exact (((aj.contDiffAt.div ar.contDiffAt hrb).sub (am.comp b contDiffAt_fst)).add
      ((aC.comp b contDiffAt_fst).mul contDiffAt_snd)).div aT htb.ne'
  have cfst : ContinuousAt (Prod.fst : Z → ℝ × ℝ) b := continuousAt_fst
  filter_upwards [hi,lim.eventually hJ,lim.eventually (edgeQuadraticFactor_near_zero hg hk hx hy),
    lim.eventually (hV.1.continuousAt.eventually (lt_mem_nhds hv)),
    cfst.tendsto.eventually (al.continuousAt.eventually (lt_mem_nhds hl)),
    cfst.tendsto.eventually (hW.continuousAt.eventually (lt_mem_nhds hw)),
    cfst.tendsto.eventually (aE.continuousAt.eventually (lt_mem_nhds he)),
    aT.continuousAt.eventually (lt_mem_nhds htb),
    cfst.tendsto.eventually (cb.eventually (lt_mem_nhds hb))]
    with a ha hj hba hv' hl' hw' he' ht' hb₀
  have rpos := Real.sqrt_pos.mpr hba.2.1
  have dp : 0 < D (G a) := Real.sqrt_pos.mpr (scalar_root_spec hγ hl' hv'.le).1
  have d₀p : 0 < D₀ a.1 := Real.sqrt_pos.mpr (scalar_root_spec hγ hl' hw'.le).1
  have hh := ha.1
  rw [signedEdgeCoordinate_apply] at hh
  have hc : signedTraceSlope g k γ (l a.1) a.1 = C a.1 := by
    change 1 / (E a.1 * D₀ a.1 * Real.sqrt (B (a.1,0))) =
      (2 / ((discr γ (l a.1) (W a.1+0) + D₀ a.1)*Real.sqrt (B (a.1,0)))) / E a.1
    rw [add_zero]
    change 1 / (E a.1 * D₀ a.1 * _) = (2/((D₀ a.1+D₀ a.1)*_))/_
    field_simp [he'.ne',d₀p.ne',(Real.sqrt_pos.mpr hb₀).ne',(add_pos d₀p d₀p).ne']
    norm_num
  rw [hc,ha.2]
  exact trace_remainder_identity (K := K (G a)) he'.ne' ht'.ne' (add_pos dp d₀p).ne' rpos.ne'
    rfl hh (xi_increment hγ hl' hw' hv') rfl hj

/-- Both traces have jointly real analytic quadratic remainders on one signed
chart around each positive penalty pair. The positive half of that chart is
the branch with scalar coordinate below the stationary point. -/
theorem exists_joint_signed_trace_expansions {g k : ℝ} {p : ℝ × ℝ}
    (hg : 0 < g) (hk : 0 < k) (hx : 0 < p.1) (hy : 0 < p.2) :
    let cx := fun q : ℝ × ℝ ↦ signedTraceSlope g k g q.1 q
    let cy := fun q : ℝ × ℝ ↦ signedTraceSlope g k k q.2 q
    let E := candidateEdgeValues g k
    let W := stationaryPoint g k
    ∃ S Rₓ Rᵧ : (ℝ × ℝ) × ℝ → ℝ,
      let T := fun a : (ℝ × ℝ) × ℝ ↦ displacedTraces g k a.1 (S a)
      AnalyticAt ℝ S (p,0) ∧ AnalyticAt ℝ T (p,0) ∧
      AnalyticAt ℝ Rₓ (p,0) ∧ AnalyticAt ℝ Rᵧ (p,0) ∧
      AnalyticAt ℝ cx p ∧ AnalyticAt ℝ cy p ∧ 0 < cx p ∧ 0 < cy p ∧
      HasDerivAt (fun h : ℝ ↦ (T (p,h)).1) (-cx p) 0 ∧
      HasDerivAt (fun h : ℝ ↦ (T (p,h)).2) (-cy p) 0 ∧
      ∀ᶠ a in 𝓝 (p,(0 : ℝ)), signedEdgeCoordinate g k (a.1,S a) = a.2 ∧
        scalarSpectral g k a.1.1 a.1.2 (W a.1+S a) = (E a.1).1+a.2^2 ∧
        (0 < a.2 ↔ W a.1+S a < W a.1) ∧
        (T a).1 = (E a.1).2.1 - cx a.1*a.2 + a.2^2*Rₓ a ∧
        (T a).2 = (E a.1).2.2 - cy a.1*a.2 + a.2^2*Rᵧ a := by
  intro cx cy E W
  obtain ⟨S,hs,ht,ac,ad,hc,hd,dx,dy,hz,hi⟩ := exists_joint_signed_traces hg hk hx hy
  have hz₀ := hz.self_of_nhds.1
  have hr : ∀ᶠ a in 𝓝 (p,(0 : ℝ)), signedEdgeCoordinate g k (a.1,S a) = a.2 ∧
      scalarSpectral g k a.1.1 a.1.2 (W a.1+S a) = (E a.1).1+a.2^2 :=
    hi.mono fun _ h ↦ ⟨h.1,h.2.1⟩
  obtain ⟨Rₓ,ax,ex⟩ := marginal_remainder hg hk hx hy hg hx contDiffAt_fst hs hz₀ hr
  obtain ⟨Rᵧ,ay,ey⟩ := marginal_remainder hg hk hx hy hk hy contDiffAt_snd hs hz₀ hr
  refine ⟨S,Rₓ,Rᵧ,hs,ht,ax,ay,ac,ad,hc,hd,dx,dy,?_⟩
  filter_upwards [hi,ex,ey] with a h x y
  exact ⟨h.1,h.2.1,h.2.2,x,y⟩

end Papers.arxiv_2612_50207.SphericalDesign
