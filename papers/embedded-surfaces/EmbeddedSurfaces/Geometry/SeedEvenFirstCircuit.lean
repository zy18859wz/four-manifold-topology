import EmbeddedSurfaces.Geometry.SeedFirstChords
import EmbeddedSurfaces.Geometry.SeedEvenFirstWord

/-! The upper and lower degree-one page chords close up across two
distinct fibers in the original smooth parameter surface. Sliding the
south-edge access gives their based class in the marked double. -/
noncomputable section
open Set Function Topology ContinuousMap OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
namespace EmbeddedSurfaces.Geometry.Seed.EvenFirstCircuit
open RimIncidence ProductMarking PageBoundary HeightBall FirstChords PolygonTransport
attribute [local irreducible] ProductMarking.actual Seed.level Seed.surface
variable {g : ℕ}

def southLine : C(unitInterval,Square) := ⟨southAt,Continuous.subtype_mk (continuous_subtype_val.prodMk continuous_const) _⟩
def southMap (g : ℕ) : C(unitInterval,Page g) := (quotient g).comp southLine
def along (a : unitInterval) : Path (0:unitInterval) a :=
  ⟨⟨fun t => t*a,continuous_id.mul continuous_const⟩,zero_mul _,one_mul _⟩
def approach (g : ℕ) (a : unitInterval) : Path (south g) (southMap g a) := (along a).map (southMap g).continuous

private theorem rootAccess (a : unitInterval) : ((Path.Homotopic.Quotient.mk (approach g a)).cast
    (HorizontalBank.rootSouth g) rfl)=whisker g (southAt a) := by
  let p := ((along a).map southLine.continuous).cast (Subtype.ext PagePerimeter.rim_south) rfl
  have h:=traverse g (Path.Homotopic.Quotient.mk p)
  rw [root_whisker,Path.Homotopic.Quotient.refl_trans] at h
  exact h

theorem based_arc (a b : unitInterval) (i : Fin g) (v : Bool) :
    toLoop (Path.Homotopic.Quotient.mk (approach g a) ▷ Path.Homotopic.Quotient.mk (arc a b i v) ▷ (Path.Homotopic.Quotient.mk (approach g b)).symm)=EvenFirstWord.pageLetter i v := by
  have η {X : Type} [TopologicalSpace X] {z y a b : X} (h : z=y)
      (p : Arrow y a) (q : Arrow a b) (l : Arrow y b) :
      toLoop (p ▷ q ▷ l.symm)=HorizontalBank.castGroup h (toLoop (p.cast h rfl ▷ q ▷ (l.cast h rfl).symm)) := by
    subst y; simp [HorizontalBank.castGroup]
  rw [η (HorizontalBank.rootSouth g),rootAccess,rootAccess,read_arc]; rfl

def height (g : ℕ) : ((Horizontal.upper g).comp (southMap g)).Homotopy ((Horizontal.lower g).comp (southMap g)) where
  toFun z := ⟨((actual g).symm (southMap g z.2,unitInterval.symm z.1)).val,FirstChords.south_boundary z.2 _⟩
  continuous_toFun := (continuous_subtype_val.comp ((actual g).symm.continuous.comp
    (((southMap g).continuous.comp continuous_snd).prodMk (unitInterval.continuous_symm.comp continuous_fst)))).subtype_mk _
  map_zero_left := by intro x; simp only [unitInterval.symm_zero]; rfl
  map_one_left := by intro x; simp only [unitInterval.symm_one]; rfl

private theorem south_height : (height g).evalAt 0=Horizontal.lambda g := by apply Path.ext; funext t; apply Subtype.ext; rfl

def circuit (a b : unitInterval) (i j : Fin g) :
    Path (Horizontal.upper g (south g)) (Horizontal.upper g (south g)) :=
  let U := Horizontal.upper g
  let L := Horizontal.lower g
  let p := (approach g a).map U.continuous
  p.trans (((arc a b i false).map U.continuous).trans (((height g).evalAt b).trans
    (((arc b a j true).map L.continuous).trans (((height g).evalAt a).symm.trans p.symm))))

private theorem close {X : Type} [TopologicalSpace X] {u l a b c d : X} (A : Arrow u a) (B : Arrow u b)
    (C : Arrow l c) (D : Arrow l d) (x : Arrow a b) (y : Arrow d c)
    (s : Arrow u l) (v : Arrow a c) (w : Arrow b d) (h : A ▷ v=s ▷ C) (k : B ▷ w=s ▷ D) :
    A ▷ x ▷ w ▷ y ▷ v.symm ▷ A.symm =
      (A ▷ x ▷ B.symm) ▷ s ▷ (D ▷ y ▷ C.symm) ▷ s.symm := by
  have last : v.symm ▷ A.symm=C.symm ▷ s.symm := by rw [←rev_trans,←rev_trans,h]
  have mid : B.symm ▷ (s ▷ D)=w := by rw [←k]; simp
  rw [last]
  simp only [Path.Homotopic.Quotient.trans_assoc]
  rw [←Path.Homotopic.Quotient.trans_assoc B.symm s,←Path.Homotopic.Quotient.trans_assoc (B.symm ▷ s) D,
    Path.Homotopic.Quotient.trans_assoc B.symm s D,mid]

/-- The exact based class of the two-fiber itinerary before pushing off. -/
theorem circuit_word (a b : unitInterval) (i j : Fin g) :
    toLoop (Path.Homotopic.Quotient.mk (circuit a b i j))=EvenFirstWord.mixed (EvenFirstWord.pageLetter i false) (EvenFirstWord.pageLetter j true) := by
  let U:=Horizontal.upper g
  let L:=Horizontal.lower g
  let P (a : unitInterval) := Path.Homotopic.Quotient.mk (approach g a)
  let d (a : unitInterval) := Path.Homotopic.Quotient.mk ((height g).evalAt a)
  have slide (v : unitInterval) : (P v).map U ▷ d v=(Path.Homotopic.Quotient.mk (Horizontal.lambda g)) ▷ (P v).map L := by
    rw [←south_height]
    exact (FundamentalGroupoidFunctor.homotopicMapsNatIso (height g)).naturality (Path.Homotopic.Quotient.mk (along v) : Arrow _ _)
  rw [←based_arc a b,←based_arc b a]
  apply toPathClass_injective
  simp only [circuit,EvenFirstWord.mixed,toPathClass_toLoop,toPathClass_mul,toPathClass_mapBasedLoops,
    Path.Homotopic.Quotient.mk_trans,Path.Homotopic.Quotient.mk_symm,map_trans,map_rev]
  rw [←Based.based_refl (Horizontal.upper g) (south g),toPathClass_mapBasedLoops,toPathClass_toLoop]
  simp only [Path.Homotopic.Quotient.refl_trans,rev_refl,Path.Homotopic.Quotient.trans_refl,map_trans,map_rev]
  apply close ((P a).map U) ((P b).map U) ((P a).map L) ((P b).map L)
      ((Path.Homotopic.Quotient.mk (arc a b i false) : Arrow _ _).map U) ((Path.Homotopic.Quotient.mk (arc b a j true) : Arrow _ _).map L)
      (Path.Homotopic.Quotient.mk (Horizontal.lambda g)) (d a) (d b) (slide a) (slide b)

end EmbeddedSurfaces.Geometry.Seed.EvenFirstCircuit
#print axioms EmbeddedSurfaces.Geometry.Seed.EvenFirstCircuit.based_arc
#print axioms EmbeddedSurfaces.Geometry.Seed.EvenFirstCircuit.circuit_word
