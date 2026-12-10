import EmbeddedSurfaces.Geometry.SeedDiskBankLift
import EmbeddedSurfaces.Geometry.SeedPageWords

/-! The traversal from the negative to the positive side of an actual
compressing disk is exactly the false-to-true polygon bank generator. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Topology OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen
namespace EmbeddedSurfaces.Geometry.Seed.BankBasis
open CutBall HeightBall DiskBicollar DiskDual DiskBankLift ProductMarking PolygonTransport
variable {g : ℕ}
def based (a : HeightBall.Square) (x : Page g) (e : quotient g a=x) : Arrow (root g) x :=
  (whisker g a).cast rfl e.symm

private theorem natural {a b : HeightBall.Square} {x y : Page g} (p : Path x y) (q : Path a b)
    (h : ∀ t, quotient g (q t)=p t) (e : quotient g a=x) (f : quotient g b=y) :
    based a x e ▷ (.mk p : Arrow x y) = based b y f := by
  subst x; subst y
  have eqn : p=q.map (quotient g).continuous := Path.ext (funext fun t => (h t).symm)
  subst p
  simp only [based,Path.Homotopic.Quotient.cast_rfl_rfl,Path.Homotopic.Quotient.mk_map]
  exact PolygonTransport.traverse g _

def location (q : cutSet g) := polygon g (cleanLift g q)
theorem loc (q : cutSet g) : quotient g (location q)=PageProjection.project q.val :=
  (square_commutes g _).trans (congrArg PageProjection.project (collapses_clean g q))

/-- One based access at the south of the square for the entire solid group. -/
def basePath (q : cutSet g) : Arrow (root g) (PageProjection.project q.val) :=
  based (location q) _ (loc q)

theorem access {q z : cutSet g} (p : Arrow q z) :
    basePath q ▷ (p.map (into (cutSet g))).map PageProjection.project=basePath z := by
  induction p using Path.Homotopic.Quotient.ind with | mk p =>
  let f:C(cutSet g,HeightBall.Square) := (polygon g).comp (cleanLift g)
  exact natural ((p.map continuous_subtype_val).map PageProjection.project.continuous)
    (p.map f.continuous) (fun t => loc (p t)) (loc q) (loc z)

private def middle (i : Fin g) (w : closedDisk) : side i := ⟨_,disk_mem i w⟩
private def sideRay (i : Fin g) (b : Bool) (w : closedDisk) : Path (middle i w) (half i b w 1) :=
  ⟨half i b w,Subtype.ext (half_zero i b w),rfl⟩
private def landing (i : Fin g) (b : Bool) (w : closedDisk) : overlap i (!b) := ⟨_,end_overlap i b w⟩
private def landCut (p : cutSet g) (i : Fin g) (b : Bool) (w : closedDisk) : cutSet g :=
  (cover g p).leftInclusion i (!b) (landing i b w)
private theorem at_mid (i : Fin g) (b : Bool) (w : closedDisk) :
    quotient g (port i b (diskParameter w).1)=PageProjection.project (middle i w).val := by
  rw [←polygon_face]
  exact square_commutes g _
private def midPath (i : Fin g) (b : Bool) (w : closedDisk) :=
  based (port i b (diskParameter w).1) (PageProjection.project (middle i w).val) (at_mid i b w)

private theorem ray (p : cutSet g) (i : Fin g) (b : Bool) (w : closedDisk) :
    midPath i b w ▷ (((.mk (sideRay i b w) : Arrow _ _).map (into (side i))).map PageProjection.project)
      =basePath (landCut p i b w) := by
  let z:=landCut p i b w
  have X : lift i b w 1=cleanLift g z := injective_off ((collapses_clean g z).symm) z.property
  let q : Path (port i b (diskParameter w).1) (location z) :=
    { toFun := fun t => polygon g (lift i b w t)
      continuous_toFun := (polygon g).continuous.comp (lift i b w).continuous
      source' := by rw [lift_zero,polygon_face]
      target' := congrArg (polygon g) X }
  exact natural (((sideRay i b w).map continuous_subtype_val).map PageProjection.project.continuous)
    q (fun t => square_commutes g (lift i b w t)) (at_mid i b w) (loc z)

private theorem pair_middle (i : Fin g) (w : closedDisk) :
    toLoop (midPath i false w ▷ (midPath i true w).symm)=generator i := by
  have cast_pair {X : Type} [TopologicalSpace X] {p a b x : X} (A : Arrow p a) (B : Arrow p b)
      (e : a=x) (f : b=x) : toLoop ((A.cast rfl e.symm) ▷ (B.cast rfl f.symm).symm)=jump A B (e.trans f.symm) := by
    subst a; subst b; simp [jump]
  calc
    _ = generatorAt i false (diskParameter w).1 := cast_pair _ _ (at_mid i false w) (at_mid i true w)
    _ = _ := generator_constant _ _ _ _

private theorem cancel {X : Type} [TopologicalSpace X] {p q x y d : X}
    (w : Arrow p q) (a : Arrow q x) (b : Arrow q y) (n : Arrow d x) (s : Arrow d y)
    (f j : Arrow p d) (hn : w ▷ a = f ▷ n) (hs : w ▷ b = j ▷ s) :
    w ▷ a ▷ n.symm ▷ s ▷ b.symm ▷ w.symm = f ▷ j.symm := by
  have H : s ▷ b.symm ▷ w.symm=j.symm := by
    rw [←rev_trans,hs,rev_trans]
    simp
  rw [H,←Path.Homotopic.Quotient.trans_assoc w a,hn,Path.Homotopic.Quotient.trans_assoc]
  simp

/-- The canonical disk-dual stable letter projected to the page has
precisely the positive polygon bank switch with the common south basing. -/
theorem marked (p : cutSet g) (i : Fin g) :
    mapBasedLoops PageProjection.project (basePath p) (dual p i) = generator i := by
  let w : closedDisk := ⟨(0,0),by change (0:ℝ)^2+0^2≤1; norm_num⟩
  let P:=cover g p
  letI : SimplyConnectedSpace P.U:=inferInstanceAs (SimplyConnectedSpace (cutSet g))
  letI : SimplyConnectedSpace (P.V i):=inferInstanceAs (SimplyConnectedSpace (side i))
  let x : P.E i true := landing i false w
  let y : P.E i P.preferred := landing i true w
  let a : Arrow p (landCut p i false w):=.mk (PathConnectedSpace.somePath _ _)
  let b : Arrow p (landCut p i true w):=.mk (PathConnectedSpace.somePath _ _)
  let n : Arrow (middle i w) (half i false w 1):=.mk (sideRay i false w)
  let s : Arrow (middle i w) (half i true w 1):=.mk (sideRay i true w)
  have T:=BoundaryDual.traverse P i x y a b (n.symm ▷ s)
  change _=dual p i at T
  rw [←T,←pair_middle i w]
  apply toPathClass_injective
  rw [toPathClass_mapBasedLoops,toPathClass_toLoop,toPathClass_toLoop]
  simp only [map_trans,map_rev,Path.Homotopic.Quotient.trans_assoc]
  apply cancel
  · exact (access a).trans (ray p i false w).symm
  · exact (access b).trans (ray p i true w).symm

def projectionEquiv (p : cutSet g) : Loops (body g) p.val ≃* GroupAt g :=
  (PageWords.projected (actual g) p.val).trans (Based.equivalence (Homeomorph.refl (Page g)) (basePath p))

theorem projection_apply (p : cutSet g) (a : Loops (body g) p.val) :
    projectionEquiv p a=mapBasedLoops PageProjection.project (basePath p) a := by
  rw [projectionEquiv,MulEquiv.trans_apply,Based.equivalence_apply,PageWords.projected_apply]
  apply toPathClass_injective
  rw [toPathClass_mapBasedLoops,toPathClass_mapBasedLoops]
  have ident {x y : Page g} (q : Arrow x y) : q.map (ContinuousMap.id (Page g)) = q := by
    induction q using Path.Homotopic.Quotient.ind with | mk q => rfl
  change basePath p ▷ (((toPathClass a).map PageProjection.project).map (ContinuousMap.id (Page g))) ▷ (basePath p).symm = _
  rw [ident]

/-- The same based isomorphism identifies every free disk generator. -/
def equivalenceAt (p : cutSet g) : FreeGroup (Fin g) ≃* GroupAt g :=
  (DiskDual.freeBasis p).symm.trans (projectionEquiv p)

theorem equivalenceAt_of (p : cutSet g) (i : Fin g) : equivalenceAt p (FreeGroup.of i) = generator i := by
  have e : (DiskDual.freeBasis p).symm (FreeGroup.of i)=dual p i :=
    (DiskDual.freeBasis p).symm_apply_eq.mpr (freeBasis_dual p i).symm
  exact (congrArg (projectionEquiv p) e).trans ((projection_apply p _).trans (marked p i))

/-- The geometric bank switches freely generate in every genus. -/
def equivalence (g : ℕ) : FreeGroup (Fin g) ≃* GroupAt g :=
  equivalenceAt (Classical.choice (inferInstance : Nonempty (cutSet g)))

theorem equivalence_of (g : ℕ) (i : Fin g) : equivalence g (FreeGroup.of i)=generator i := equivalenceAt_of _ i

end EmbeddedSurfaces.Geometry.Seed.BankBasis
#print axioms EmbeddedSurfaces.Geometry.Seed.BankBasis.marked
#print axioms EmbeddedSurfaces.Geometry.Seed.BankBasis.equivalence_of
