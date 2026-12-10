import EmbeddedSurfaces.Geometry.SeedDiskDual
import EmbeddedSurfaces.Geometry.SeedTube

/-! The parameter surface with the full disk boundary curves removed is connected.
It supplies boundary access paths for every transverse segment of a disk collar. -/
noncomputable section
open Set Topology OAI.AlgebraicTopology.VanKampen
namespace EmbeddedSurfaces.Geometry.Seed.BoundaryDual
open DiskBicollar DiskDual
variable {g : ℕ}

def inclusion : C(surface g,body g) :=
  ⟨fun p => ⟨p.val,(show level g p.val = 0 from p.property).le⟩,by fun_prop⟩

def clean (g : ℕ) : Set (surface g) := inclusion ⁻¹' cutSet g

private theorem cut_iff {p : body g} : p ∈ cutSet g ↔ xy p.val ∈ slits g := by
  simp only [cutSet,mem_setOf_eq,VerticalDisk.range_eq_slice,mem_inter_iff,slits,xy]
  exact forall_congr' fun i => not_congr (and_iff_right p.property)

private theorem floor_connected (g : ℕ) : IsPathConnected (floorOver g (slits g)) := by
  let E := (Cut.floorSlitSpineEquiv g).trans (Cut.slitSegmentEquiv g)
  letI : ContractibleSpace (Set.Icc (-(radius g)) (radius g)) :=
    (convex_Icc ..).contractibleSpace ⟨0,by constructor <;> linarith [radius_pos g]⟩
  letI : ContractibleSpace (Cut.Floor g) := E.contractibleSpace
  exact isPathConnected_iff_pathConnectedSpace.mpr inferInstance

theorem boundary_connected (g : ℕ) : PathConnectedSpace (clean g) := by
  let S := surface g ∩ (xy ⁻¹' slits g)
  let e : clean g ≃ₜ S := {
    toFun := fun p => ⟨p.val.val,p.val.property,cut_iff.mp p.property⟩
    invFun := fun p => ⟨⟨p.val,p.property.1⟩,cut_iff.mpr p.property.2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop }
  have he : S = (upper g '' floorOver g (slits g)) ∪ (lower g '' floorOver g (slits g)) := by
    ext p
    constructor
    · rintro ⟨hp,hs⟩
      rw [surface_sheets] at hp
      rcases hp with ⟨q,hq,rfl⟩ | ⟨q,hq,rfl⟩
      · exact Or.inl ⟨q,⟨hq,hs⟩,rfl⟩
      · exact Or.inr ⟨q,⟨hq,hs⟩,rfl⟩
    · rintro (⟨q,hq,rfl⟩ | ⟨q,hq,rfl⟩)
      · exact ⟨surface_sheets g ▸ Or.inl ⟨q,hq.1,rfl⟩,hq.2⟩
      · exact ⟨surface_sheets g ▸ Or.inr ⟨q,hq.1,rfl⟩,hq.2⟩
  have hp := (profile_smooth g).continuous
  have hS : IsPathConnected S := by
    rw [he]
    apply IsPathConnected.union
    · exact (floor_connected g).image (show Continuous (upper g) by unfold upper point; fun_prop)
    · exact (floor_connected g).image (show Continuous (lower g) by unfold lower point; fun_prop)
    · let b : Plane := (-radius g,0)
      have hz : profile g b = 0 := by simp [profile,outer,b]
      have hb : b ∈ floorOver g (slits g) :=
        ⟨(profile_nonneg_iff g b).mp hz.ge,fun i h => (by have := h.2; norm_num [b] at this)⟩
      exact ⟨upper g b,⟨b,hb,rfl⟩,⟨b,hb,by simp [upper,lower,hz]⟩⟩
  letI : PathConnectedSpace S := isPathConnected_iff_pathConnectedSpace.mp hS
  exact e.symm.pathConnectedSpace

/-- One boundary point of each disk may be chosen freely. Its transverse line
is on the original surface, is directed from negative to positive, and meets
the designated compressing disk precisely at its midpoint. -/
def axial (i : Fin g) (w : boundaryCircle) (s : unitInterval) : interval i :=
  ⟨(s.val-(1/2:ℝ))*width i,by
    change -(width i) < _ ∧ _ < width i
    constructor <;> nlinarith [width_pos i,mul_nonneg s.property.1 (width_pos i).le,
      mul_nonneg (sub_nonneg.mpr s.property.2) (width_pos i).le]⟩

def station (i : Fin g) (w : boundaryCircle) (s : unitInterval) : surface g :=
  let q := (axial i w s, (⟨w.val,w.property.le⟩ : closedDisk))
  let h := source_full i q.1.val q.1.property q.2
  ⟨DiskChart.chart i (q.1.val,q.2.val),(DiskChart.surface_iff i h).mpr w.property⟩

theorem station_continuous (i : Fin g) (w : boundaryCircle) : Continuous (station i w) := by
  apply Continuous.subtype_mk
  apply (DiskChart.chart i).toOpenPartialHomeomorph.continuousOn.comp_continuous
  · unfold axial; fun_prop
  · intro s; exact source_full i _ (axial i w s).property ⟨w.val,w.property.le⟩

theorem station_side (i : Fin g) (w : boundaryCircle) (s : unitInterval) :
    inclusion (station i w s) ∈ side i := by
  have h := source_full i _ (axial i w s).property ⟨w.val,w.property.le⟩
  exact ⟨(DiskChart.chart i).map_source h,by
    change center i + (axial i w s).val - center i ∈ interval i
    simpa only [add_sub_cancel_left] using (axial i w s).property⟩

theorem station_disk (i j : Fin g) (w : boundaryCircle) (s : unitInterval) :
    (station i w s).val ∈ range (VerticalDisk.diskMap j) ↔ j = i ∧ s.val = 1/2 := by
  by_cases ij : j = i
  · subst j
    rw [and_iff_right rfl]
    change (inclusion (station i w s)).val ∈ _ ↔ _
    rw [mem_disk_iff i (station_side i w s)]
    change center i + (s.val-(1/2:ℝ))*width i = center i ↔ _
    simp [add_eq_left,mul_eq_zero,(width_pos i).ne',sub_eq_zero]
  · simp only [ij,false_and,iff_false]
    rintro ⟨v,hv⟩
    have h : (⟨_,VerticalDisk.in_body j v⟩ : body g) = inclusion (station i w s) := Subtype.ext hv
    exact Set.disjoint_left.mp (side_disjoint (Ne.symm ij)) (station_side i w s) (h ▸ disk_mem j v)

def crossing (i : Fin g) (w : boundaryCircle) : Path (station i w 0) (station i w 1) :=
  ⟨⟨_,station_continuous i w⟩,rfl,rfl⟩

def endpoint (i : Fin g) (w : boundaryCircle) (b : Bool) : clean g :=
  ⟨station i w (if b then 0 else 1),fun j hj => by
    have h := ((station_disk i j w _).mp hj).2
    cases b <;> norm_num at h⟩

def access (p : clean g) (i : Fin g) (w : boundaryCircle) (b : Bool) :
    Path p (endpoint i w b) := by
  letI := boundary_connected g
  exact PathConnectedSpace.somePath _ _

def loop (p : clean g) (i : Fin g) (w : boundaryCircle) : Path p.val p.val :=
  ((access p i w true).map continuous_subtype_val).trans
    ((crossing i w).trans ((access p i w false).map continuous_subtype_val).symm)

/-- Any disk-boundary angle gives a concrete based loop with a single positive
crossing, and the fourth-coordinate section kills it in the initial exterior. -/
theorem initial_push (p : clean g) (i : Fin g) (w : boundaryCircle)
    (pole : StandardSphere 4) (L : Euclid 4 ≃L[ℝ] Puncture.Four) :
    Boundary.sectionHom (Tube.framed g pole L).boundary p.val
      (toLoop (.mk (loop p i w))) = 1 :=
  Tube.section_trivial g pole L p.val _

end EmbeddedSurfaces.Geometry.Seed.BoundaryDual
