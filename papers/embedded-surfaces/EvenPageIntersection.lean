import FramedEvenSeed
import EmbeddedSurfaces.Algebra.DoubleEmbedding
import EmbeddedSurfaces.Geometry.SeedParityPresentation
import EmbeddedSurfaces.Geometry.SeedEvenPeripheral

/-! The actual two horizontal pages meet in the oriented boundary subgroup
inside the closed surface group, and after its faithful normal push-off. -/
noncomputable section
open Set Function Topology Manifold ContinuousMap OAI.AlgebraicTopology.VanKampen
open scoped Manifold ContDiff OAI.AlgebraicTopology.VanKampen
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
namespace EmbeddedSurfaces.Geometry.Seed.EvenPageIntersection
open RimIncidence ProductMarking PageCover PageBoundary Amalgam
private theorem common {U : Type*} [Group U] (C : Subgroup U) :
    (left C.subtype C.subtype).range ⊓ (right C.subtype C.subtype).range =
      C.map (left C.subtype C.subtype) := by
  have h := Monoid.PushoutI.inf_of_range_eq_base_range
    (φ:=edge C.subtype C.subtype) (fun i => by cases i <;> exact Subtype.val_injective) (show false≠true by decide)
  have eqn : Monoid.PushoutI.base (edge C.subtype C.subtype)=(left C.subtype C.subtype).comp C.subtype :=
    MonoidHom.ext fun x => (Monoid.PushoutI.of_apply_eq_base _ false x).symm
  rw [eqn,MonoidHom.range_comp,Subgroup.range_subtype] at h
  exact h

variable (r : ℕ) (hr : 0<r) {q : surface (2*r)}
variable (a : Arrow q (Horizontal.upper (2*r) (south (2*r))))
local notation "topPage" => mapBasedLoops (Horizontal.upper (2*r)) a
local notation "lowPage" => mapBasedLoops (Horizontal.lower (2*r)) (a ▷ .mk (Horizontal.lambda (2*r)))
local notation "seam" => SeamLongitudes.main (2*r) (by omega)

include hr
/-- Equality in the fundamental group of the physical parameter surface at
any common approach, with the lower copy based down the south interval. -/
theorem source : (topPage).range ⊓ (lowPage).range = Subgroup.zpowers (topPage seam) := by
  let C : Subgroup (Loops (Page (2*r)) (south (2*r))) := (peripheral (evenRegions r hr) ()).range
  let e := evenPhysical r hr a
  let A := left C.subtype C.subtype
  let B := right C.subtype C.subtype
  have top : e.symm.toMonoidHom.comp A = topPage :=
    MonoidHom.ext fun z => e.symm_apply_eq.mpr (even_physical_upper r hr a z).symm
  have bottom : e.symm.toMonoidHom.comp B = lowPage :=
    MonoidHom.ext fun z => e.symm_apply_eq.mpr (even_physical_lower r hr a z).symm
  have h := congrArg (Subgroup.map e.symm.toMonoidHom) (common C)
  change (A.range ⊓ B.range).map e.symm.toMonoidHom=(C.map A).map e.symm.toMonoidHom at h
  rw [Subgroup.map_inf _ _ _ e.symm.injective,MonoidHom.map_range,MonoidHom.map_range,
    Subgroup.map_map,top,bottom] at h
  exact h.trans ((congrArg (Subgroup.map topPage) (even_peripheral_range r hr)).trans ((topPage).map_zpowers seam))

/-- The same equality in any group receiving an injection of the actual
based surface group. The generator itself is mapped, with its orientation. -/
theorem image {G : Type*} [Group G] (ρ : Loops (surface (2*r)) q →* G) (inj : Injective ρ) :
    (ρ.comp topPage).range ⊓ (ρ.comp lowPage).range = Subgroup.zpowers (ρ (topPage seam)) := by
  have h := congrArg (Subgroup.map ρ) (source r hr a)
  rwa [Subgroup.map_inf _ _ _ inj,MonoidHom.map_range,MonoidHom.map_range,MonoidHom.map_zpowers] at h

/-- The two based pages generate the entire surface image. -/
theorem generated_image {G : Type*} [Group G] (ρ : Loops (surface (2*r)) q →* G) :
    (ρ.comp topPage).range ⊔ (ρ.comp lowPage).range = ρ.range := by
  let C : Subgroup (Loops (Page (2*r)) (south (2*r))) := (peripheral (evenRegions r hr) ()).range
  let e := evenPhysical r hr a
  let A := left C.subtype C.subtype
  let B := right C.subtype C.subtype
  let j := ρ.comp e.symm.toMonoidHom
  have top : j.comp A=ρ.comp topPage :=
    MonoidHom.ext (fun z => congrArg ρ (e.symm_apply_eq.mpr (even_physical_upper r hr a z).symm))
  have bottom : j.comp B=ρ.comp lowPage :=
    MonoidHom.ext (fun z => congrArg ρ (e.symm_apply_eq.mpr (even_physical_lower r hr a z).symm))
  have h := congrArg (Subgroup.map j) (generated_by_vertices C.subtype C.subtype
    (A.range ⊔ B.range) le_sup_left le_sup_right)
  rw [Subgroup.map_sup,MonoidHom.map_range,MonoidHom.map_range,top,bottom] at h
  exact h.trans (by change (Subgroup.map (ρ.comp e.symm.toMonoidHom) ⊤)=ρ.range; rw [←Subgroup.map_map,Subgroup.map_top_of_surjective _ e.symm.surjective,←MonoidHom.range_eq_map])

open Rim Rim.NormalUpdate Rim.RoofStep PhysicalVerticalMarks MarkedAnnulusPaths VerticalSourceCore
open KnotAbelianization
attribute [local irreducible] ProductMarking.actual DiskWhiskers.base Horizontal.base
set_option maxHeartbeats 2300000

/-- A genuine smooth embedding of the fixed even parameter surface. The
surface group and its two physical pages use the same basepoint for all
three conclusions. An infinite-order preferred longitude is the sole
knot-group test. -/
theorem realized (k : LongArc) (s : Cutoff k) (T : FramedTube s)
    (infinite : orderOf (longitude T)=0) :
    let g := 2*r
    let q := Horizontal.upper g (south g)
    ∃ (f : surface g → StandardSphere 4), IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ f ∧
      ∃ B : ProductTube f,
        let ρ := onLoops (B.unitSection (.const _ 1)) q
        let U := ρ.comp (mapBasedLoops (Horizontal.upper g) (.refl q))
        let V := ρ.comp (mapBasedLoops (Horizontal.lower g) (.mk (Horizontal.lambda g)))
        ContMDiff ((𝓡 2).prod 𝓘(ℝ,ℂ)) (𝓡 4) ∞ B.chart ∧
        ContMDiffOn (𝓡 4) ((𝓡 2).prod 𝓘(ℝ,ℂ)) ∞ B.chart.symm B.chart.target ∧
        Injective ρ ∧ U.range ⊓ V.range=Subgroup.zpowers (U (SeamLongitudes.main g (by omega))) ∧
        U.range ⊔ V.range=ρ.range := by
  let g:=2*r
  have hg : 0<g := by dsimp [g]; omega
  let p:=FramedSeedGroups.pole
  let L:=FramedSeedGroups.chart
  let arcs : Fin g → LongArc:=fun _ => k
  let old := EvenVertical.preliminarySurface r p L arcs (integralOrientation g hg) fourSphereOrientation
  let β := strip hg 0 angleEquiv.symm
  obtain ⟨D,χ,fwd,inv,_,_,ready⟩ := OrientedEvenAnnuli.injective_from_annulus_normalized r hr p L arcs
    (fun _ => s) (fun _ => T) (fun _ => endCharacter T) (fun _ => end_positive T) (fun _ => infinite)
  obtain ⟨M⟩ := AnnulusSeparator.realization hg 0 angleEquiv.symm s.d s.hd
  let c := TubeBlock.coordinates (F:=old) M.chart M.onto D fwd inv s
  have eqn : c.annulus=M.chart := rfl
  obtain ⟨lo,supp⟩ := southern hg angleEquiv.symm (starting_point hg)
  obtain ⟨a,b,ha,hb,cross,_,core⟩ := marked_endpoints (F:=old) s β (strip_embedding hg 0 _) M c eqn
    (starting_point hg) lo (Horizontal.lambda g) supp
  have hu (x) := outside_access (F:=old) s β M c eqn (x:=Horizontal.upper g x)
    (fun z hz => (strip_pages hg 0 angleEquiv.symm z hz x).1)
  have hv (x) := outside_access (F:=old) s β M c eqn (x:=Horizontal.lower g x)
    (fun z hz => (strip_pages hg 0 angleEquiv.symm z hz x).2)
  let B := nextTube c s D (preferred T) (TubeBlock.aligned (F:=old) M.chart M.onto D fwd inv s)
  let q := Horizontal.upper g (south g)
  let f : surface g → StandardSphere 4 := c.replaceMap k
  let Z : ProductTube f := B
  let sec : C(surface g,OpenComplement f) := Z.unitSection (ContinuousMap.const (surface g) (1:Circle))
  let ρ := onLoops sec q
  obtain ⟨reg,invReg,hρ,_⟩ := ready M.chart M.onto k s (preferred T) 1 a b hu hv (fun t => (ha t).1)
    (fun t => (hb t).1) cross.symm (core.trans (main_word hg)) (centerCharacter T) (center_positive T)
    (longitude_null T) (((BasedDiskGroup.toCenter s).orderOf_eq _).trans infinite)
  refine ⟨f,c.replace_isSmoothEmbedding k,Z,reg,invReg,hρ,?_,?_⟩
  · have eqn := image r hr (.refl q) ρ hρ
    rw [Path.Homotopic.Quotient.refl_trans] at eqn
    exact eqn
  · have eqn := generated_image r hr (.refl q) ρ
    rw [Path.Homotopic.Quotient.refl_trans] at eqn
    exact eqn

end EmbeddedSurfaces.Geometry.Seed.EvenPageIntersection
#print axioms EmbeddedSurfaces.Geometry.Seed.EvenPageIntersection.source
#print axioms EmbeddedSurfaces.Geometry.Seed.EvenPageIntersection.image
#print axioms EmbeddedSurfaces.Geometry.Seed.EvenPageIntersection.generated_image
#print axioms EmbeddedSurfaces.Geometry.Seed.EvenPageIntersection.realized
