import EmbeddedSurfaces.Geometry.SeedBankBasis
import EmbeddedSurfaces.Geometry.SeedHorizontal
import EmbeddedSurfaces.Geometry.SeedMainBoundaryTurn
import EmbeddedSurfaces.Geometry.SeedOddBoundaryWord
import EmbeddedSurfaces.Geometry.SeedPageCommutators

/-! Match the actual horizontal page basepath with the polygonal disk
basis, using the lift of its clean approach to the cut ball. -/
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
attribute [local irreducible] EmbeddedSurfaces.Geometry.Seed.ProductMarking.actual
open Function Set Topology OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen commutatorElement
namespace EmbeddedSurfaces.Geometry.Seed.HorizontalBank
open ProductMarking PolygonTransport PagePerimeter
variable {g : ℕ}

theorem rootSouth (g : ℕ) : root g = PageBoundary.south g := by
  apply congrArg (Quotient.mk _)
  exact Subtype.ext rim_south

def castGroup {X : Type} [TopologicalSpace X] {x y : X} (h : x=y) : Loops X x ≃* Loops X y := by
  subst y; exact MulEquiv.refl _

private def stay {X : Type} [TopologicalSpace X] {x y : X} (h : x=y) : Arrow x y :=
  (Path.Homotopic.Quotient.refl x).cast rfl h.symm

private theorem based_at_root (a : HeightBall.Square) (z : Page g) (e : quotient g a=z)
    (h : a=rim (-3)) : BankBasis.based a z e = stay ((congrArg (quotient g) h).symm.trans e) := by
  subst a; subst z; simp [BankBasis.based,stay,root_whisker]

private theorem clean_root (z : DiskDual.cutSet g) (h : PageProjection.project z.val=PageBoundary.south g) :
    BankBasis.basePath z=stay ((rootSouth g).trans h.symm) := by
  apply based_at_root
  have E := Quotient.exact (s:=pairing g) (a:=BankBasis.location z) (b:=rim (-3))
    ((BankBasis.loc z).trans (h.trans (rootSouth g).symm))
  rcases E with H|⟨i,b,t,_,H⟩
  · exact H
  have ne:=congrArg (fun v : HeightBall.Square => v.val.2) H
  rw [rim_south] at ne
  change (-1:ℝ)=1 at ne
  linarith

private theorem map_same {X : Type} [TopologicalSpace X] {x y : X}
    (f : C(X,X)) (hf : f=ContinuousMap.id _) (e : x=y) (b : Arrow x (f y))
    (hb : b = stay (e.trans (congrArg (fun k : C(X,X) => k y) hf).symm))
    (a : Loops X y) : mapBasedLoops f b a=castGroup e.symm a := by
  subst f; subst y; subst b
  apply toPathClass_injective
  rw [toPathClass_mapBasedLoops]
  change .refl x ▷ (toPathClass a).map (ContinuousMap.id X) ▷ (Path.Homotopic.Quotient.refl x).symm = toPathClass a
  have ident {u v : X} (q : Arrow u v) : q.map (ContinuousMap.id X)=q := by
    induction q using Path.Homotopic.Quotient.ind with | mk q => rfl
  simp [ident]

variable (p : StandardSphere 4) (L : Euclid 4 ≃L[ℝ] Puncture.Four)
  (arcs : Fin g → Rim.LongArc) (s : ∀ i, Rim.Cutoff (arcs i))
  (q : DiskAccess.outside p L (SectionTracks.widths arcs s))
local notation "D" => DiskItinerary.toCut p L (SectionTracks.widths arcs s) (fun i => (s i).hd) q
local notation "B" => Horizontal.pageBasis p L arcs s q
local notation "A" => (Path.Homotopic.Quotient.mk (Horizontal.approach p L arcs s q)).map BoundaryDual.inclusion

private theorem solid_back (v : Loops (Page g) (PageBoundary.south g)) :
    BankBasis.projectionEquiv D (PageWords.solidMap (actual g) _ (D).val 1 A v)=castGroup (rootSouth g).symm v := by
  rw [BankBasis.projection_apply, PageWords.solidMap_apply,Based.compose]
  let F:= PageWords.slice (actual g) 1
  let P : C(Page g,Page g) := PageProjection.project.comp F
  have pf : P=ContinuousMap.id _ := ContinuousMap.ext fun x => congrArg Prod.fst ((actual g).apply_symm_apply (x,1))
  apply map_same P pf (rootSouth g)
  have proj : PageProjection.project (F (PageBoundary.south g)) = PageBoundary.south g := congrArg (fun k : C(Page g,Page g) => k (PageBoundary.south g)) pf
  let Z : DiskDual.cutSet g:=⟨F (PageBoundary.south g),fun i h =>
    Horizontal.south_clear i (proj ▸ (PageProjection.disk_iff _ i).mp h)⟩
  let G : Arrow D Z := (Path.Homotopic.Quotient.mk (Horizontal.cleanApproach p L arcs s q)).map BoundaryDual.cutInclusion
  exact (BankBasis.access G).trans (clean_root Z (congrArg (fun k : C(Page g,Page g) => k (PageBoundary.south g)) pf))

/-- The positive switch of the polygon, transported only by the literal equality
of its south midpoint with the horizontal basepoint, is the horizontal disk letter. -/
theorem letter (i : Fin g) :
    (B).symm (FreeGroup.of i) = castGroup (rootSouth g) (generator i) := by
  let v := (B).symm (FreeGroup.of i)
  have x : PageWords.solidMap (actual g) _ (D).val 1 A v = DiskDual.dual D i := by
    apply (DiskDual.freeBasis D).injective
    exact ((B).apply_symm_apply _).trans (DiskDual.freeBasis_dual D i).symm
  have b := solid_back p L arcs s q v
  rw [x,BankBasis.projection_apply,BankBasis.marked] at b
  have back {X : Type} [TopologicalSpace X] {a z : X} (e : a=z) (w : Loops X z) :
      castGroup e (castGroup e.symm w)=w := by subst z; rfl
  exact (back (rootSouth g) v).symm.trans (congrArg (castGroup (rootSouth g)) b.symm)

end EmbeddedSurfaces.Geometry.Seed.HorizontalBank
#print axioms EmbeddedSurfaces.Geometry.Seed.HorizontalBank.letter
