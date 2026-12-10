import VIIIHyperbolicGeometry
import Mathlib.Analysis.Convex.Contractible

/-! Mostow conjugacy and actual finite-index covolume multiplication on
H³ give the knot-group volume law, including all changes of basepoint. -/
noncomputable section
open Function Set Topology MeasureTheory OAI.AlgebraicTopology.VanKampen
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
namespace EmbeddedSurfaces.Geometry.KnotChoice.Kleinian
open Rim Rim.RoofStep HyperbolicIndex

theorem upper_contractible : ContractibleSpace Upper :=
  (convex_halfSpace_gt (LinearMap.proj (R:=ℝ) (φ:=fun _ : Fin 3=>ℝ) 2).isLinear 0).contractibleSpace
    ⟨fun _=>1,show (0:ℝ)<1 from one_pos⟩

private theorem Model.connected {K : ClassicalKnot} (M : Model K) : PathConnectedSpace (OpenComplement K.val) := by
  letI := upper_contractible
  letI : PathConnectedSpace (Orbit M.lattice.rho) := inferInstanceAs (PathConnectedSpace (Quotient _))
  exact M.exterior.surjective.pathConnectedSpace M.exterior.continuous

def Model.based {K : ClassicalKnot} (M : Model K) (p : OpenComplement K.val) :
    Loops (OpenComplement K.val) p ≃* Loops (OpenComplement K.val) M.base :=
  letI := M.connected
  rebase (PathConnectedSpace.somePath M.base p)

theorem congruent_volume {G H : Type} [Group G] [Group H] (mostow : Mostow)
    (A : Lattice G) (B : Lattice H) (e : G ≃* H) : coVolume A.rho=coVolume B.rho := by
  obtain ⟨u,_,hm,eqn⟩:=mostow G H A B e
  exact A.coVolume_eq B e u hm eqn

/-- Every model of a given knot gives the same covolume. The model used
by knotVolume is just a choice from the actual marked lattice models. -/
theorem volume_model (mostow : Mostow) {K : ClassicalKnot} (M : Model K) :
    knotVolume K=(coVolume M.lattice.rho).toReal := by
  have hyper : Hyperbolic K := ⟨M⟩
  rw [knotVolume,dite_eq_left hyper]
  exact congrArg ENNReal.toReal (congruent_volume mostow hyper.some.lattice M.lattice (M.based hyper.some.base))

theorem positive {K : ClassicalKnot} (h : Hyperbolic K) : 0<knotVolume K := by
  rw [knotVolume,dite_eq_left h]
  exact ENNReal.toReal_pos h.some.lattice.positive.ne' h.some.lattice.finite

/-- Every abstract injection with finite-index image compares actual
covolumes via the restricted target lattice. -/
theorem finite_cover {o₁ : Orientation 1 (StandardSphere 1)} {o₃ : Orientation 3 (StandardSphere 3)}
    (mostow : Mostow) (A B : Covered o₁ o₃) (a : Hyperbolic A.knot) (b : Hyperbolic B.knot)
    (f : A.group →* B.group) (inj : Injective f) (fin : f.range.FiniteIndex) :
    knotVolume A.knot=(f.range.index:ℝ)*knotVolume B.knot := by
  let M:=a.some
  let N:=b.some
  let e:=N.based B.base
  let H:=f.range.map e.toMonoidHom
  have index : H.index=f.range.index := f.range.index_map_equiv e
  letI : H.FiniteIndex := ⟨index ▸ fin.index_ne_zero⟩
  let iso := (M.based A.base).symm.trans ((MonoidHom.ofInjective inj).trans (e.subgroupMap f.range))
  have eqn := congruent_volume mostow M.lattice (N.lattice.restrict H) iso
  have vol : coVolume M.lattice.rho=(H.index:ℝ≥0∞)*coVolume N.lattice.rho :=
    eqn.trans (N.lattice.subgroup_volume H).2
  rw [volume_model mostow M,volume_model mostow N,vol,ENNReal.toReal_mul,index]
  simp

private theorem bound_congr {G F : Type} [Group G] [Group F] (e : G ≃* F)
    (b : InfiniteIndexBetti F) : InfiniteIndexBetti G := by
  intro H fg ns infinite
  let J:=H.map e.toMonoidHom
  let s:=e.subgroupMap H
  letI := fg
  have jfg : Group.FG J := Group.fg_of_surjective (f:=s.toMonoidHom) s.surjective
  have jns : ¬Group.IsSolvable J := by
    intro h
    exact ns (@Group.isSolvable_of_surjective _ _ _ _ s.symm.toMonoidHom s.symm.surjective h)
  have ji : ¬J.FiniteIndex := fun h=>infinite ⟨(H.index_map_equiv e) ▸ h.index_ne_zero⟩
  have dim : firstBetti H = firstBetti J := s.abelianizationCongr.toAdditive.toIntLinearEquiv.finrank_eq
  rw [dim]
  exact b J jfg jns ji

/-- The geometric inputs concern arbitrary finite-volume concrete lattice
actions and no chosen knot, meridian, or pair of distinct knots. -/
theorem index_laws (mostow : Mostow)
    (fg : ∀ (G : Type) [Group G], Lattice G → Group.FG G)
    (rank : ∀ (G : Type) [Group G], Lattice G → InfiniteIndexBetti G)
    (o₁ : Orientation 1 (StandardSphere 1)) (o₃ : Orientation 3 (StandardSphere 3)) :
    Laws Hyperbolic knotVolume o₁ o₃ where
  fg A a := by
    letI:=fg _ a.some.lattice
    let e:=a.some.based A.base
    exact Group.fg_of_surjective (f:=e.symm.toMonoidHom) e.symm.surjective
  bound B b := bound_congr (b.some.based B.base) (rank _ b.some.lattice)
  positive _ := positive
  finiteCover := finite_cover mostow

end EmbeddedSurfaces.Geometry.KnotChoice.Kleinian
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.Kleinian.upper_contractible
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.Kleinian.congruent_volume
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.Kleinian.volume_model
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.Kleinian.positive
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.Kleinian.finite_cover
#print axioms EmbeddedSurfaces.Geometry.KnotChoice.Kleinian.index_laws
