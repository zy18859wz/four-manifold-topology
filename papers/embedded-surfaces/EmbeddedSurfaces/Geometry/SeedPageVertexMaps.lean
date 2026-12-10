import EmbeddedSurfaces.Geometry.SeedHorizontal
import EmbeddedSurfaces.Geometry.SeedOddSurfaceGroup
import EmbeddedSurfaces.Geometry.SeedEvenSurfaceGroup

/-! Comparison between the generators in van Kampen's surface presentation
and the two actual horizontal inclusions, with the same downward vertical
and the same subsequent change of basepoint as the push-off computation. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
attribute [local irreducible] EmbeddedSurfaces.Geometry.Seed.ProductMarking.actual
open Set Topology Function OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen
namespace EmbeddedSurfaces.Geometry.Seed.PageCover
open PageBoundary ProductMarking Horizontal RimIncidence
variable {g : ℕ} {κ : Type*} (D : Regions g κ)
local notation "P" => cover D
local notation "E" => surfaceEquiv g

/-- In the preferred component the representative of the van Kampen
bridge is homotopic relative endpoints to the south vertical used for
the physical lower page. -/
theorem preferred_down (h : (D.point D.preferred).val=south g) :
    ((P).connectingPath () D.preferred).map ((E).symm : C(wall g,surface g))=.mk (Horizontal.lambda g) := by
  let p := bridgeRep D D.preferred
  let clock : Path (1:unitInterval) 0 :=
    p.map (by fun_prop : Continuous fun x : wall g => x.val.2)
  let f : C(unitInterval,surface g) := ⟨fun t => ⟨((actual g).symm (south g,t)).val,south_mem g t⟩,
    (continuous_subtype_val.comp ((actual g).symm.continuous.comp (continuous_const.prodMk continuous_id))).subtype_mk _⟩
  have ef : clock.map f.continuous=p.map (E).symm.continuous := by
    apply Path.ext
    funext t
    apply Subtype.ext
    exact congrArg (fun z : Page g × unitInterval => ((actual g).symm z).val)
      (Prod.ext (bridgeRep_south D D.preferred h t).symm rfl)
  let idDown : Path (1:unitInterval) 0 := (⟨ContinuousMap.id _,rfl,rfl⟩ : Path (0:unitInterval) 1).symm
  have eq : Path.Homotopic.Quotient.mk clock=.mk idDown := Subsingleton.elim _ _
  rw [←bridgeRep_class]
  change Path.Homotopic.Quotient.mk (p.map (E).symm.continuous)=_
  rw [←ef,Path.Homotopic.Quotient.mk_map (f:=f),eq]
  rfl

private theorem id_class {X : Type*} [TopologicalSpace X] {x y : X} (v : Arrow x y) :
    v.map (ContinuousMap.id X)=v := by induction v using Path.Homotopic.Quotient.ind with | mk v => rfl

private theorem map_side (b : Bool) (x : Loops (Page g) (south g)) :
    (vertex b).symm x=onLoops (side g b) _ x := by
  apply (vertex b).injective
  rw [MulEquiv.apply_symm_apply]
  change x=onLoops (retract g b) _ (onLoops (side g b) _ x)
  rw [←onLoops_comp]
  apply MulOpposite.unop_injective
  apply CategoryTheory.End.ext
  exact (id_class (toPathClass x)).symm

/-- Base-wall group to the physical surface at any prescribed approach. -/
def physical {q : surface g} (a : Arrow q (Horizontal.upper g (south g))) :
    Loops (wall g) (P).basepoint ≃* Loops (surface g) q :=
  Based.equivalence (E).symm a

theorem physical_upper {q : surface g} (a : Arrow q (Horizontal.upper g (south g))) (w : Loops (Page g) (south g)) :
    physical D a ((P).fromU ((vertex true).symm w))=mapBasedLoops (Horizontal.upper g) a w := by
  rw [map_side]
  change mapBasedLoops ((E).symm : C(wall g,surface g)) a
    (mapBasedLoops (into ((P).U)) (.refl _) (onLoops (side g true) _ w))=_
  rw [←Based.based_refl,Based.compose,Based.compose]
  simp only [map_refl,Path.Homotopic.Quotient.trans_refl]
  rfl

theorem physical_lower {q : surface g} (a : Arrow q (Horizontal.upper g (south g)))
    (h : (D.point D.preferred).val=south g) (w : Loops (Page g) (south g)) :
    physical D a ((P).fromV () ((vertex false).symm w))=
      mapBasedLoops (Horizontal.lower g) (a ▷ .mk (Horizontal.lambda g)) w := by
  rw [map_side]
  change mapBasedLoops ((E).symm : C(wall g,surface g)) a
    (mapBasedLoops (into ((P).V ())) ((P).connectingPath () D.preferred) (onLoops (side g false) _ w))=_
  rw [←Based.based_refl,Based.compose,Based.compose]
  simp only [map_refl,Path.Homotopic.Quotient.trans_refl,preferred_down D h]
  rfl

end EmbeddedSurfaces.Geometry.Seed.PageCover
#print axioms EmbeddedSurfaces.Geometry.Seed.PageCover.physical_upper
#print axioms EmbeddedSurfaces.Geometry.Seed.PageCover.physical_lower
