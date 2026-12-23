module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chunyang Wang, Yitong Yin, Yixiao Yu, Yiyao
   Zhang, "Single-Variable Connectivity in Random $k$-SAT", arXiv:2611.05981 (v1),
   https://arxiv.org/abs/2611.05981. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
/- Released under Apache 2.0 license as described in the file LICENSE. -/

public import Papers.arxiv_2611_05981.BallLimitForward

/-!
# Rooted marked factor graphs up to isomorphism

The paper compares the ball of a random formula and the truncation of a random tree up to
rooted isomorphism. A `Shape` is a rooted factor graph with a bit at every variable and at
every incidence. Two shapes have the same `Kind` when a bijection of the variables and a
bijection of the clause occurrences preserve the root, the incidences and all the bits.
-/

namespace Papers.arxiv_2611_05981.BallLimit

public section

noncomputable section

open Finset GraphLaw Augmentation TreeUpdate

variable {n m m' d r : ℕ} {M : Type}

/-- A rooted factor graph with marks. Bits on pairs that are not incident are ignored. -/
structure Shape where
  /-- Variable vertices. -/
  Var : Type
  /-- Clause vertices, one for each occurrence. -/
  Row : Type
  /-- The distinguished variable. -/
  root : Var
  /-- Mark of a variable. -/
  spin : Var → Bool
  /-- Incidence of a clause and a variable. -/
  inc : Row → Set Var
  /-- Mark of an incidence. -/
  mark : Row → Var → Bool

/-- Rooted isomorphism preserving incidences and marks. -/
structure Shape.Iso (A B : Shape) where
  /-- Correspondence of the variables. -/
  var : A.Var ≃ B.Var
  /-- Correspondence of the clause occurrences. -/
  row : A.Row ≃ B.Row
  root : var A.root = B.root
  spin : ∀ u, B.spin (var u) = A.spin u
  inc : ∀ c u, var u ∈ B.inc (row c) ↔ u ∈ A.inc c
  mark : ∀ c u, u ∈ A.inc c → B.mark (row c) (var u) = A.mark c u

/-- Every shape is isomorphic to itself. -/
@[expose] def Shape.Iso.refl (A : Shape) : A.Iso A :=
  ⟨.refl _, .refl _, rfl, fun _ ↦ rfl, fun _ _ ↦ Iff.rfl, fun _ _ _ ↦ rfl⟩

/-- The inverse isomorphism. -/
@[expose] def Shape.Iso.symm {A B : Shape} (e : A.Iso B) : B.Iso A where
  var := e.var.symm
  row := e.row.symm
  root := by rw [← e.root, Equiv.symm_apply_apply]
  spin u := by rw [← e.spin, Equiv.apply_symm_apply]
  inc c u := by rw [← e.inc, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  mark c u h := by
    have hi : e.var.symm u ∈ A.inc (e.row.symm c) := by
      rwa [← e.inc, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    rw [← e.mark _ _ hi, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- Composition of isomorphisms. -/
@[expose] def Shape.Iso.trans {A B C : Shape} (e : A.Iso B) (f : B.Iso C) : A.Iso C where
  var := e.var.trans f.var
  row := e.row.trans f.row
  root := by rw [Equiv.trans_apply, e.root, f.root]
  spin u := by rw [Equiv.trans_apply, f.spin, e.spin]
  inc c u := by rw [Equiv.trans_apply, Equiv.trans_apply, f.inc, e.inc]
  mark c u h := by
    rw [Equiv.trans_apply, Equiv.trans_apply, f.mark _ _ ((e.inc c u).mpr h), e.mark c u h]

/-- Rooted isomorphism is an equivalence relation. -/
instance isoSetoid : Setoid Shape where
  r A B := Nonempty (A.Iso B)
  iseqv := ⟨fun A ↦ ⟨.refl A⟩, fun ⟨e⟩ ↦ ⟨e.symm⟩, fun ⟨e⟩ ⟨f⟩ ↦ ⟨e.trans f⟩⟩

/-- Rooted isomorphism classes of marked factor graphs. -/
@[expose] def Kind := Quotient isoSetoid

/-- Isomorphism class of a shape. -/
@[expose] def kind (A : Shape) : Kind := Quotient.mk isoSetoid A

theorem kind_eq {A B : Shape} : kind A = kind B ↔ Nonempty (A.Iso B) := Quotient.eq

/-- Replace every variable mark by `p` of it, and every incidence mark by `q` of it. -/
@[expose] def Shape.relabel (p q : Bool → Bool) (A : Shape) : Shape :=
  { A with spin := p ∘ A.spin, mark := fun c u ↦ q (A.mark c u) }

/-- Changing marks makes sense on isomorphism classes. -/
@[expose] def relabel (p q : Bool → Bool) : Kind → Kind :=
  Quotient.map (Shape.relabel p q) fun _ _ ⟨e⟩ ↦
    ⟨⟨e.var, e.row, e.root, fun u ↦ congrArg p (e.spin u), e.inc,
      fun c u h ↦ congrArg q (e.mark c u h)⟩⟩

theorem relabel_kind (p q : Bool → Bool) (A : Shape) :
    relabel p q (kind A) = kind (A.relabel p q) := rfl

/-- The marked ball `B_r` of an indexed formula. Its vertices are the ones at distance at
most `2r` from `v` in the factor graph, by `mem_factorBall_variables` and
`mem_factorBall_clauses`. -/
@[expose] def formulaBall (F : Formula n m) (x : Assignment n) (b : Fin m → Fin n → Bool)
    (r : ℕ) (v : Fin n) : Shape where
  Var := ↥(factorBall F univ r v).1
  Row := ↥(factorBall F univ r v).2
  root := ⟨v, root_mem_ball _ r v⟩
  spin u := x u
  inc c := {u | u.val ∈ (F c).vars}
  mark c u := b c u

/-- The depth-`r` truncation of a sampled Poisson tree. Position zero of a clause is its
parent, and `b` reads the marks at the positions. -/
@[expose] def treeBall (x : PoissonTree.Node d → Bool) (b : M → Fin (d + 1) → Bool)
    (ω : PoissonTree.Sample d M) (r : ℕ) : Shape where
  Var := ↥(PoissonTree.ball ω r)
  Row := ↥(PoissonTree.clauses ω r)
  root := ⟨[], PoissonTree.mem_ball.mpr ⟨mem_singleton_self _, Nat.zero_le _⟩⟩
  spin u := x u
  inc c := {u | ∃ i, PoissonTree.scope c.val.1 c.val.2 i = u.val}
  mark c u := decide (∃ i, PoissonTree.scope c.val.1 c.val.2 i = u.val ∧
    b ((ω c.val.1).2 c.val.2) i = true)

theorem treeBall_mark (x : PoissonTree.Node d → Bool) (b : M → Fin (d + 1) → Bool)
    (ω : PoissonTree.Sample d M) (r : ℕ) (c : (treeBall x b ω r).Row)
    (u : (treeBall x b ω r).Var) (i : Fin (d + 1))
    (h : PoissonTree.scope c.val.1 c.val.2 i = u.val) :
    (treeBall x b ω r).mark c u = b ((ω c.val.1).2 c.val.2) i := by
  change decide _ = _
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  constructor
  · rintro ⟨j, hj, hb⟩
    rwa [← PoissonTree.scope_injective _ _ (hj.trans h.symm)]
  · exact fun hb ↦ ⟨i, h, hb⟩

/-- Two isomorphic copies obtained from maps that are bijective on finite vertex sets. -/
theorem kind_of_bijOn {V W C D : Type} {S : Finset V} {S' : Finset W} {K : Finset C}
    {K' : Finset D} {o : V} {o' : W} (ho : o ∈ S) (ho' : o' ∈ S')
    {x : V → Bool} {x' : W → Bool} {i : C → V → Prop} {i' : D → W → Prop}
    {b : C → V → Bool} {b' : D → W → Bool} {f : V → W} {g : C → D}
    (hf : Set.BijOn f S S') (hg : Set.BijOn g K K') (hr : f o = o')
    (hx : ∀ u ∈ S, x' (f u) = x u) (hi : ∀ c ∈ K, ∀ u ∈ S, i' (g c) (f u) ↔ i c u)
    (hb : ∀ c ∈ K, ∀ u ∈ S, i c u → b' (g c) (f u) = b c u) :
    kind ⟨↥S, ↥K, ⟨o, ho⟩, fun u ↦ x u, fun c ↦ {u | i c u}, fun c u ↦ b c u⟩ =
      kind ⟨↥S', ↥K', ⟨o', ho'⟩, fun u ↦ x' u, fun c ↦ {u | i' c u}, fun c u ↦ b' c u⟩ :=
  kind_eq.mpr ⟨{
    var := hf.equiv f
    row := hg.equiv g
    root := Subtype.ext hr
    spin := fun u ↦ hx u u.2
    inc := fun c u ↦ hi c c.2 u u.2
    mark := fun c u h ↦ hb c c.2 u u.2 h }⟩

end

end

end Papers.arxiv_2611_05981.BallLimit
