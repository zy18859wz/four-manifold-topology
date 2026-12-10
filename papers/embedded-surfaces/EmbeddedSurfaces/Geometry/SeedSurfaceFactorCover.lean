import EmbeddedSurfaces.Geometry.SeedDiskItinerary

/-! A van Kampen cover of the entire parameter surface, with one annulus
per disk and two actual annular overlaps. Its base paths are chosen to
give the specified positive disk itineraries exactly. -/
noncomputable section
open Set Function Topology ContinuousMap
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
namespace EmbeddedSurfaces.Geometry.Seed.SurfaceFactor
open BoundaryDual DiskAccess OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen
variable {g : ℕ} (p : StandardSphere 4) (L : Euclid 4 ≃L[ℝ] Puncture.Four)
local notation "A" => DiskAccess.annulus p L
abbrev side (i : Fin g) := (A i).source

private def half : Bool → Set ℝ
  | true => Iio 0
  | false => Ioi 0

def overlap (i : Fin g) (b : Bool) : Set (surface g) :=
  (A i).source ∩ (A i) ⁻¹' (Prod.snd ⁻¹' half b)

private theorem half_ne {b : Bool} {r : ℝ} (h : r ∈ half b) : r ≠ 0 := by
  cases b
  · exact (show 0 < r from h).ne'
  · exact (show r < 0 from h).ne

private theorem overlap_open (i : Fin g) (b : Bool) : IsOpen (overlap p L i b) :=
  (A i).isOpen_inter_preimage ((show IsOpen (half b) by cases b <;> first | exact isOpen_Ioi | exact isOpen_Iio).preimage continuous_snd)

private theorem overlap_left (i : Fin g) (b : Bool) : overlap p L i b ⊆ clean g := by
  intro x hx
  apply (DiskAccess.clean_iff p L x).mpr
  intro j z he
  have hij : i=j := by
    by_contra h
    exact Set.disjoint_left.mp (DiskAccess.disjoint p L h) hx.1 (he ▸ in_source p L j (z,0))
  subst j
  apply half_ne hx.2
  exact congrArg Prod.snd ((congrArg (A i) he.symm).trans (read_write p L i (z,0)))

private theorem covered (x : surface g) : x ∈ clean g ∨ ∃ i, x ∈ side p L i := by
  classical
  by_cases h : x ∈ clean g
  · exact Or.inl h
  · rw [DiskAccess.clean_iff] at h
    push Not at h
    obtain ⟨i,z,he⟩ := h
    exact Or.inr ⟨i,he ▸ in_source p L i (z,0)⟩

def readSide (i : Fin g) : C(side p L i,Circle × ℝ) :=
  ⟨fun x => A i x.val,(A i).continuousOn.comp_continuous continuous_subtype_val (fun x => x.property)⟩
def writeSide (i : Fin g) : C(Circle × ℝ,side p L i) :=
  ⟨fun a => ⟨(A i).symm a,in_source p L i a⟩,(write_cont p L i).subtype_mk _⟩

private theorem side_connected (i : Fin g) : PathConnectedSpace (side p L i) :=
  (show Surjective (writeSide p L i) from fun w => ⟨A i w.val,Subtype.ext ((A i).left_inv w.property)⟩).pathConnectedSpace
    (writeSide p L i).continuous

private theorem overlap_connected (i : Fin g) (b : Bool) : PathConnectedSpace (overlap p L i b) := by
  letI : PathConnectedSpace (half b) := by
    apply isPathConnected_iff_pathConnectedSpace.mp
    cases b
    · exact (convex_Ioi (0:ℝ)).isPathConnected ⟨1,by norm_num⟩
    · exact (convex_Iio (0:ℝ)).isPathConnected ⟨-1,by norm_num⟩
  let f : C(Circle × (half b),overlap p L i b) := by
    refine ⟨fun w => ⟨(A i).symm (w.1,w.2.val),in_source p L i _,?_⟩,?_⟩
    · change (A i ((A i).symm (w.1,w.2.val))).2 ∈ half b
      rw [read_write]; exact w.2.property
    · exact ((write_cont p L i).comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _
  have sur : Surjective f := fun w =>
    ⟨((A i w.val).1,⟨(A i w.val).2,w.property.2⟩),Subtype.ext ((A i).left_inv w.property.1)⟩
  exact sur.pathConnectedSpace f.continuous

variable (d : Fin g → ℝ) (hd : ∀ i, 0 < d i)
local notation "O" => outside p L d

private def accessInClean (q : O) : clean g := ⟨q.val,outside_clean p L hd q.property⟩
private def liftAccess : C(O,clean g) :=
  ⟨accessInClean p L d hd,continuous_subtype_val.subtype_mk _⟩
private def contact (i : Fin g) (b : Bool) : overlap p L i b := by
  let t := if b then -(d i) else d i
  refine ⟨(A i).symm (1,t),in_source p L i _,?_⟩
  change (A i ((A i).symm (1,t))).2 ∈ half b
  rw [read_write]
  cases b <;> simp [half,t,hd]

private def sideTrack (i : Fin g) : Path
    (writeSide p L i (1,-d i)) (writeSide p L i (1,d i)) where
  toFun t := writeSide p L i (1,DiskItinerary.timeCoord d i t)
  continuous_toFun := (writeSide p L i).continuous.comp (by dsimp [DiskItinerary.timeCoord]; fun_prop)
  source' := by simp [DiskItinerary.timeCoord]
  target' := by simp [DiskItinerary.timeCoord]

/-- Positive crossings use the lower-to-upper axial direction. The
positive half-annulus is the preferred edge of each side. -/
def star (q : O) : StarCover (Fin g) Bool (surface g) where
  U := clean g
  V := side p L
  E := overlap p L
  center := accessInClean p L d hd q
  sideBasepoint i := writeSide p L i (1,d i)
  overlapBasepoint := contact p L d hd
  overlap_subset_left := overlap_left p L
  overlap_subset_right _ _ _ h := h.1
  common {x i} hu hv := by
    rcases lt_or_gt_of_ne (DiskAccess.coord_ne p L ⟨x,hu⟩ i hv) with hn|hp
    · exact ⟨true,hv,hn⟩
    · exact ⟨false,hv,hp⟩
  cover := covered p L
  disjoint_sides _ _ h := DiskAccess.disjoint p L h
  disjoint_overlaps i := by
    intro b c h
    apply Set.disjoint_left.mpr
    intro x h₁ h₂
    have e := h₁.2
    have f := h₂.2
    cases b <;> cases c <;> simp_all [half] <;> linarith
  openU := (DiskDual.cut_open g).preimage BoundaryDual.inclusion.continuous
  openV i := (A i).open_source
  openE := overlap_open p L
  connU := boundary_connected g
  connV := side_connected p L
  connE := overlap_connected p L
  preferred := false
  leftPath i b := by
    cases b
    · exact .mk ((DiskItinerary.access p L d hd q (DiskItinerary.exitPoint p L d i 1)).map (liftAccess p L d hd).continuous)
    · exact .mk ((DiskItinerary.access p L d hd q (DiskItinerary.entry p L d i 1)).map (liftAccess p L d hd).continuous)
  rightPath i b := by
    cases b
    · exact .refl _
    · exact .mk (sideTrack p L d i).symm

/-- The non-tree stable letters are the actual disk itineraries, including
the chosen access paths, one positive surface crossing, and the return. -/
theorem letter (q : O) (i : Fin g) :
    (star p L d hd q).stableLetter i true = toLoop (.mk (DiskItinerary.loop p L d hd q i 1)) := by
  let a := (DiskItinerary.access p L d hd q (DiskItinerary.entry p L d i 1)).map continuous_subtype_val
  let b := (DiskItinerary.access p L d hd q (DiskItinerary.exitPoint p L d i 1)).map continuous_subtype_val
  let c := DiskItinerary.track p L d i 1
  apply congrArg toLoop
  change ((Path.Homotopic.Quotient.mk a ▷ (Path.Homotopic.Quotient.mk c.symm).symm) ▷
    ((Path.Homotopic.Quotient.mk b) ▷ (Path.Homotopic.Quotient.refl _).symm).symm) =
    .mk (a.trans (c.trans b.symm))
  simp [Path.Homotopic.Quotient.trans_assoc]

end EmbeddedSurfaces.Geometry.Seed.SurfaceFactor
