import EmbeddedSurfaces.Geometry.SeedDiskCrossing

/-! Boundary crossing at every chosen disk angle gives the same based generator
in the solid. Thus each collection of these actual surface loops spans a free
subgroup of the parameter surface group and splits the map to the solid. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Topology OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen
namespace EmbeddedSurfaces.Geometry.Seed.BoundaryDual
open DiskBicollar DiskDual
variable {g : ℕ}

private theorem leg {X ι : Type*} [TopologicalSpace X] (P : StarCover ι Bool X)
    [SimplyConnectedSpace P.U] (i : ι) [SimplyConnectedSpace (P.V i)]
    (b : Bool) (x : P.E i b)
    (a : Arrow P.center (P.leftInclusion i b x))
    (r : Arrow (P.sideBasepoint i) (P.rightInclusion i b x)) :
    a.map (into P.U) ▷ (r.map (into (P.V i))).symm = P.connectingPath i b := by
  let h : Arrow (P.overlapBasepoint i b) x := .mk (PathConnectedSpace.somePath _ _)
  have ha : a = P.leftPath i b ▷ h.map (P.leftInclusion i b) := Subsingleton.elim .. 
  have hr : r = P.rightPath i b ▷ h.map (P.rightInclusion i b) := Subsingleton.elim ..
  erw [ha,hr,map_trans,map_trans,rev_trans,P.bridge_map h]
  simp [StarCover.connectingPath,Path.Homotopic.Quotient.trans_assoc]

theorem traverse {X ι : Type*} [TopologicalSpace X] (P : StarCover ι Bool X)
    [SimplyConnectedSpace P.U] (i : ι) [SimplyConnectedSpace (P.V i)]
    (x : P.E i true) (y : P.E i P.preferred)
    (a : Arrow P.center (P.leftInclusion i true x))
    (b : Arrow P.center (P.leftInclusion i P.preferred y))
    (c : Arrow (P.rightInclusion i true x) (P.rightInclusion i P.preferred y)) :
    toLoop (a.map (into P.U) ▷ c.map (into (P.V i)) ▷ (b.map (into P.U)).symm) =
      P.stableLetter i true := by
  let r : Arrow (P.sideBasepoint i) (P.rightInclusion i true x) := .mk (PathConnectedSpace.somePath _ _)
  let s : Arrow (P.sideBasepoint i) (P.rightInclusion i P.preferred y) := .mk (PathConnectedSpace.somePath _ _)
  have hc : c = r.symm ▷ s := Subsingleton.elim ..
  rw [StarCover.stableLetter,←leg P i true x a r,←leg P i P.preferred y b s,hc]
  simp [Path.Homotopic.Quotient.trans_assoc]

def cutInclusion : C(clean g,cutSet g) :=
  ⟨fun p => ⟨inclusion p.val,p.property⟩,by apply Continuous.subtype_mk; exact inclusion.continuous.comp continuous_subtype_val⟩

private def landing (i : Fin g) (w : boundaryCircle) (b : Bool) : overlap i b :=
  ⟨inclusion (endpoint i w b).val,(station_side i w _).1,by
    cases b
    · change center i + (1 - (1/2:ℝ))*width i - center i ∈ Ioo 0 (width i)
      constructor <;> linarith [width_pos i]
    · change center i + (0 - (1/2:ℝ))*width i - center i ∈ Ioo (-(width i)) 0
      constructor <;> linarith [width_pos i]⟩

private def sidePath (i : Fin g) (w : boundaryCircle) :
    Path ((cover g (cutInclusion (endpoint i w true))).rightInclusion i true (landing i w true))
      ((cover g (cutInclusion (endpoint i w true))).rightInclusion i false (landing i w false)) where
  toFun s := ⟨inclusion (station i w s),station_side i w s⟩
  continuous_toFun := (inclusion.continuous.comp (station_continuous i w)).subtype_mk _
  source' := rfl
  target' := rfl

/-- Both signs of the height on a disk boundary, and indeed all its angles,
give exactly the same solid-group element at the chosen surface basepoint. -/
theorem inclusion_loop (p : clean g) (i : Fin g) (w : boundaryCircle) :
    RimIncidence.onLoops inclusion p.val (toLoop (.mk (loop p i w))) = dual (cutInclusion p) i := by
  let P := cover g (cutInclusion p)
  letI : SimplyConnectedSpace P.U := inferInstanceAs (SimplyConnectedSpace (cutSet g))
  letI : SimplyConnectedSpace (P.V i) := inferInstanceAs (SimplyConnectedSpace (side i))
  let a := ((Path.Homotopic.Quotient.mk (access p i w true)).map cutInclusion)
  let b := ((Path.Homotopic.Quotient.mk (access p i w false)).map cutInclusion)
  have h := traverse P i (landing i w true) (landing i w false) a b (.mk (sidePath i w))
  apply Eq.trans _ h
  apply congrArg toLoop
  change (Path.Homotopic.Quotient.mk (loop p i w)).map inclusion = _
  erw [loop,Path.Homotopic.Quotient.mk_trans,Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_symm,map_trans,map_trans,map_rev]
  rfl

def surfaceBasisMap (p : clean g) (w : Fin g → boundaryCircle) :
    FreeGroup (Fin g) →* Loops (surface g) p.val :=
  FreeGroup.lift (fun i => toLoop (.mk (loop p i (w i))))

/-- Projecting the boundary loops into the solid and reading disk words gives
the identity on the free group, for every choice of the crossing angles. -/
theorem splits (p : clean g) (w : Fin g → boundaryCircle) :
    (diskWord (cutInclusion p)).comp ((RimIncidence.onLoops inclusion p.val).comp
      (surfaceBasisMap p w)) = MonoidHom.id (FreeGroup (Fin g)) := by
  apply FreeGroup.ext_hom
  intro i
  change diskWord (cutInclusion p) (RimIncidence.onLoops inclusion p.val
    ((FreeGroup.lift _) (FreeGroup.of i))) = FreeGroup.of i
  erw [FreeGroup.lift_apply_of,inclusion_loop,word_dual]

theorem surface_injective (p : clean g) (w : Fin g → boundaryCircle) :
    Function.Injective (surfaceBasisMap p w) := by
  intro a b h
  have ha := DFunLike.congr_fun (splits p w) a
  have hb := DFunLike.congr_fun (splits p w) b
  exact ha.symm.trans ((congrArg (fun k => diskWord (cutInclusion p)
    (RimIncidence.onLoops inclusion p.val k)) h).trans hb)

end EmbeddedSurfaces.Geometry.Seed.BoundaryDual
