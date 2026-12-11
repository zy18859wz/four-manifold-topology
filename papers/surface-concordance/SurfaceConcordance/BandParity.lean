import SurfaceConcordance.BandCutoff
import SurfaceConcordance.CircleCount
import SurfaceConcordance.CoverLabels

/-! In the explicit local quotient, compute the actual pointed-cover label
and the Section 2 generic parity vector on the bounded track. -/
noncomputable section
namespace SurfaceConcordance.Band
open CategoryTheory CircleCount
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def cover : C(Chart,Quotient chartSetoid) := ⟨project,project_isCoveringMap.continuous⟩
def center (x : UnitAddCircle) : Chart := (x,0,0,0)
def H := pointedSubgroup cover (center 0)

def coreArc : Path (center 0) (center half) where
  toFun t := center ((t.val / 2 : ℝ) : UnitAddCircle)
  continuous_toFun := by unfold center; fun_prop
  source' := by simp [center]
  target' := by simp [center,half]

theorem ends_project : cover (center half) = cover (center 0) := by
  apply (project_eq _ _).mpr
  right
  simp [deck,center,half_add_half]

/-- Travel once positively around the core downstairs. Upstairs the angular
path goes from zero to a half-turn. -/
def coreLoop : FundamentalGroup (Quotient chartSetoid) (cover (center 0)) :=
  loopFromPaths (FundamentalGroupoid.map cover) (FundamentalGroupoid.fromPath ⟦coreArc⟧)
    (FundamentalGroupoid.fromPath ⟦Path.refl (center 0)⟧) (congrArg FundamentalGroupoid.mk ends_project)

theorem label_core : fiberPairLabel cover (center 0) (center half) (center 0) ends_project =
    label H coreLoop :=
  fiberPairLabel_eq_of_paths cover (center 0) _ coreArc (Path.refl _)

def angularPoint : C(UnitAddCircle,Chart) := ⟨center, by unfold center; fun_prop⟩
def angularPartner : C(UnitAddCircle,Chart) :=
  ⟨fun x => center (x+half), by unfold center; fun_prop⟩

theorem angular_proj (x : UnitAddCircle) : cover (angularPoint x) = cover (angularPartner x) := by
  apply (project_eq _ _).mpr
  exact Or.inr (by simp [deck,angularPoint,angularPartner,center])

theorem angular_label (x : UnitAddCircle) :
    fiberPairLabel cover (center 0) (angularPoint x) (angularPartner x) (angular_proj x) =
      label H coreLoop := by
  have h := fiberPairLabel_eq_of_joined cover (center 0) angularPoint angularPartner angular_proj
    (PathConnectedSpace.joined half x)
  refine h.trans ?_
  simpa only [angularPoint,angularPartner,ContinuousMap.coe_mk, half_add_half] using label_core

def coreCoordinate : Coordinate H :=
  ⟨label H coreLoop,by
      have h := fiberPairLabel_swap cover (center 0) ends_project
      rw [label_core] at h
      exact h.symm.trans (by simpa [angularPoint,angularPartner] using angular_label 0),
    by
      intro hid
      have he := (fiberPairLabel_identity_iff cover (center 0) project_isCoveringMap ends_project).mp
        (label_core.trans hid)
      exact half_ne_zero (congrArg Prod.fst he)⟩

def physicalLift (r ε : ℝ) (p : PhysicalPoint) : Chart :=
  liftMove cutoff r ε p.2 (p.1.1,p.1.2)

def physicalLabel (r ε : ℝ) (z : OrderedDouble (modelTrack cutoff r ε)) : Label H :=
  fiberPairLabel cover (center 0) (physicalLift r ε z.val.1) (physicalLift r ε z.val.2)
    (congrArg Prod.fst z.property.2)

theorem lift_on_circle (r ε : ℝ) (x : UnitAddCircle) :
    physicalLift r ε (circlePoint x) = center x := by
  simp [physicalLift,circlePoint,liftMove,cutoff_at_zero,center]

theorem physicalLabel_eq {r ε : ℝ} (hr : 0 < r) (he : 0 < ε)
    (z : OrderedDouble (modelTrack cutoff r ε)) : physicalLabel r ε z = coreCoordinate.val := by
  obtain ⟨x,rfl⟩ := (trackOrderedCircle cutoff_even cutoff_at_zero hr he).surjective z
  change fiberPairLabel cover (center 0) (physicalLift r ε (circlePoint x))
    (physicalLift r ε (circlePoint (x+half))) _ = label H coreLoop
  simpa only [lift_on_circle,angularPoint,angularPartner,ContinuousMap.coe_mk] using angular_label x

abbrev LocalCrossed (r ε : ℝ) := Crossed (modelTrack cutoff r ε) H (physicalLabel r ε)

@[instance_reducible] def uniqueCrossed {r ε : ℝ} (hr : 0 < r) (he : 0 < ε) : Unique (LocalCrossed r ε) := by
  let A := modelTrack cutoff r ε
  letI : PathConnectedSpace (OrderedDouble A) :=
    (trackOrderedCircle cutoff_even cutoff_at_zero hr he).pathConnectedSpace
  let u := modelUnorderedCircle hr he
  letI : PathConnectedSpace (UnorderedDouble A) := u.symm.pathConnectedSpace
  let k : ConnectedComponents (UnorderedDouble A) := ConnectedComponents.mk (u.symm 0)
  have hk : componentSet k = Set.univ := Set.eq_univ_of_forall (fun _ => Subsingleton.elim _ _)
  have ho : orderedOver k = Set.univ := by simp [orderedOver,hk]
  let v : LocalCrossed r ε := ⟨(k,coreCoordinate), ⟨(Homeomorph.setCongr hk).trans
      ((Homeomorph.Set.univ _).trans u)⟩, ho ▸ isConnected_univ, fun p _ => physicalLabel_eq hr he p⟩
  exact ⟨⟨v⟩, fun _ => component_injective (Subsingleton.elim _ _)⟩

/-- The checked parity of the actual local track is the basis element of the
double coset of one positive circuit of the core. -/
theorem local_parity {r ε : ℝ} (hr : 0 < r) (he : 0 < ε) :
    letI := uniqueCrossed hr he
    genericVector (physicalLabel r ε) = Finsupp.single coreCoordinate 1 := by
  let := uniqueCrossed hr he
  classical
  simp only [genericVector, Fintype.sum_unique]
  rfl

end SurfaceConcordance.Band
