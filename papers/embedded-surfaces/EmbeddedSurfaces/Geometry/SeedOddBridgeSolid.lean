import EmbeddedSurfaces.Geometry.SeedParityPresentation
import EmbeddedSurfaces.Geometry.SeedSurfaceFactor

/-! Projecting a van Kampen wall connector to the page traverses the two
copies of the same access path, in opposite order. As a consequence the
actual odd stable loop is trivial in the original solid and under the
preliminary geometric push, for every chosen common basing. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
open Set Topology OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen
namespace EmbeddedSurfaces.Geometry.Seed.OddBridgeSolid
open PageCover PageBoundary ProductMarking RimIncidence
attribute [local irreducible] ProductMarking.actual
variable {g : ℕ} {κ : Type*} (D : Regions g κ)

/-- Forget the interval coordinate of the wall in the marked product solid. -/
def page (g : ℕ) : C(wall g,Page g) := ⟨fun x => x.val.1,by fun_prop⟩

private theorem half {g : ℕ} (b : Bool) (x : band g b) (a : Path (south g) ((retract g b) x)) :
    ((Path.Homotopic.Quotient.mk ((a.map (side g b).continuous).trans ((contraction g b).evalAt x))).map
      ((page g).comp (into (band g b)))) = .mk a := by
  let F:=(page g).comp (into (band g b))
  have first : (a.map (side g b).continuous).map F.continuous=a := by ext t; rfl
  have second : ((contraction g b).evalAt x).map F.continuous=Path.refl ((retract g b) x) := by ext t; rfl
  rw [←Path.Homotopic.Quotient.mk_map,Path.map_trans]
  change Path.Homotopic.Quotient.mk (((a.map (side g b).continuous).map F.continuous).trans (((contraction g b).evalAt x).map F.continuous))=_
  rw [first,second,Path.Homotopic.Quotient.mk_trans]
  exact Path.Homotopic.Quotient.trans_refl (.mk a)

/-- Both access choices in a wall connector cancel even for a component
whose chosen root path winds in the page. -/
theorem connector (j : κ) :
    ((cover D).connectingPath () j).map (page g)=.refl (south g) := by
  let P:=cover D
  let l := P.leftInclusion () j (P.overlapBasepoint () j)
  let r := P.rightInclusion () j (P.overlapBasepoint () j)
  have L : ((P.leftPath () j).map (into P.U)).map (page g)=.mk (rootPath D j) :=
    Path.Homotopic.Quotient.map_comp.symm.trans (half true l (rootPath D j))
  have R : ((P.rightPath () j).map (into (P.V ()))).map (page g)=.mk (rootPath D j) :=
    Path.Homotopic.Quotient.map_comp.symm.trans (half false r (rootPath D j))
  change ((P.leftPath () j).map (into P.U) ▷ ((P.rightPath () j).map (into (P.V ()))).symm).map (page g)=_
  rw [map_trans,map_rev,L,R,Path.Homotopic.Quotient.trans_symm]
  rfl

private theorem zero_product (j : κ) :
    onLoops (ContinuousMap.subtypeVal (wall g)) (cover D).basepoint ((cover D).stableLetter () j)=1 := by
  let P:=cover D
  let : ContractibleSpace unitInterval := (convex_Icc (0:ℝ) 1).contractibleSpace ⟨0,by simp⟩
  apply (product (south g) (1:unitInterval)).injective
  apply Prod.ext _ (Subsingleton.elim ..)
  have one : onLoops (page g) P.basepoint (P.stableLetter () j)=1 := by
    apply toPathClass_injective
    change ((P.connectingPath () j ▷ (P.connectingPath () P.preferred).symm).map (page g)) = .refl _
    rw [map_trans,map_rev,connector,connector]; simp
  let F:=ContinuousMap.subtypeVal (wall g)
  let π: C(Page g × unitInterval,Page g):=ContinuousMap.fst
  exact (onLoops_comp F π P.basepoint (P.stableLetter () j)).symm.trans one

private theorem based_one {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X,Y))
    {x : X} {y : Y} (p : Arrow y (f x)) (u : Loops X x) (h : onLoops f x u=1) :
    mapBasedLoops f p u=1 := by
  have e:=congrArg toPathClass h
  change (toPathClass u).map f=.refl _ at e
  apply toPathClass_injective
  rw [toPathClass_mapBasedLoops,e]; simp

private theorem follow {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (e : X ≃ₜ Y) (f : C(Y,Z)) {x : X} {y : Y} (a : Arrow y (e x)) (u : Loops X x)
    (h : onLoops (f.comp (e : C(X,Y))) x u=1) :
    onLoops f y (Based.equivalence e a u)=1 := by
  rw [Based.equivalence_apply,←Based.based_refl,Based.compose]
  exact based_one _ _ _ h

private theorem forward_null {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (f : C(X,Y)) (h : C(Y,Z)) (x : X) (u : Loops X x) (hu : onLoops f x u=1) :
    onLoops (h.comp f) x u=1 := by rw [onLoops_comp,hu,map_one]

set_option maxHeartbeats 2000000 in
private theorem physical_solid {q : surface g} (a : Arrow q (Horizontal.upper g (south g))) (j : κ) :
    onLoops (BoundaryDual.inclusion (g:=g)) q (physical D a ((cover D).stableLetter () j))=1 := by
  let P:=cover D
  let w:=P.stableLetter () j
  let E : C(wall g,surface g) := (surfaceEquiv g).symm
  let I := (BoundaryDual.inclusion (g:=g))
  let V:=ContinuousMap.subtypeVal (wall g)
  let S : C(Page g × unitInterval,body g):=(actual g).symm
  have atWall : onLoops (I.comp E) P.basepoint w=1 := by
    exact forward_null V S P.basepoint w (zero_product D j)
  exact follow (x:=P.basepoint) (y:=q) (surfaceEquiv g).symm I a w atWall

/-- The odd surface stable loop becomes trivial upon inclusion into the polynomial solid. -/
theorem solid (r : ℕ) {q : surface (2*r+1)}
    (a : Arrow q (Horizontal.upper (2*r+1) (south (2*r+1)))) :
    onLoops (BoundaryDual.inclusion (g:=2*r+1)) q (oddBridge r a)=1 :=
  physical_solid (oddRegions r) a true

/-- The preliminary disk-stage push-off kills the odd stable loop. -/
theorem preliminary (r : ℕ) (p : StandardSphere 4) (L : Euclid 4 ≃L[ℝ] Puncture.Four)
    (k : Fin (2*r+1) → Rim.LongArc) (s : ∀ i, Rim.Cutoff (k i)) (T : ∀ i, Rim.FramedTube (s i))
    (q : DiskAccess.outside p L (SectionTracks.widths k s))
    (a : Arrow q.val (Horizontal.upper (2*r+1) (south (2*r+1)))) :
    DiskPush.based p L k s T q (oddBridge r a)=1 := by
  rw [SurfaceFactor.factor]
  let W:=FreeGroup.lift (fun i => DiskWhiskers.knotMap p L k s i 1 (s i).d ((T i).constantLongitude 1))
  let E:=DiskDual.diskWord (DiskItinerary.toCut p L (SectionTracks.widths k s) (fun i => (s i).hd) q)
  exact (congrArg (W.comp E) (solid r a)).trans (map_one _)

end EmbeddedSurfaces.Geometry.Seed.OddBridgeSolid
#print axioms EmbeddedSurfaces.Geometry.Seed.OddBridgeSolid.connector
#print axioms EmbeddedSurfaces.Geometry.Seed.OddBridgeSolid.solid
#print axioms EmbeddedSurfaces.Geometry.Seed.OddBridgeSolid.preliminary
