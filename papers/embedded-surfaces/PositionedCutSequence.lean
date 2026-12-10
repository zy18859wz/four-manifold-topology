import CompactPairPlacement
import ArcMarkedMeetOnce
import PolygonIsotopy

/-! Classification of a compact surface with a proper arc relative
to its two oriented boundary circles suffices for the entire preparation. The physical
cuts, their accesses and all the adjacency equations are derived here. -/
noncomputable section
open Function Set Topology ContinuousMap OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen unitInterval
set_option backward.isDefEq.respectTransparency false
namespace EmbeddedSurfaces.Geometry.Rim.History
open Labels RimIncidence ArcMarked
variable {S : ClosedOriented 2}

/-- Ordinary placement of a properly embedded arc in a compact cut of
the specified genus. The marked target is a polygonal surface. There are
no path-group equations, knots, or exteriors in the placement conclusion. -/
def RelativeSurfaceClassification (S : ClosedOriented 2) (r : ℕ) : Prop := ∀ A : Site S,
    IsPathConnected (range (AnnularCut.core A.cylinder))ᶜ →
    ∀ a : Path (bank A false) (bank A true), IsEmbedding a →
    (∀ t : I,0<(t:ℝ) → (t:ℝ)<1 → (a t).val∉AnnularCut.removed A.cylinder (A.cutoff.d+1)) →
    Nonempty (CompactPairPlacement A a r)

theorem Site.connected_of_nonseparating (A : Site S) (ns : Nonseparating S A.coreCurve.cls) :
    IsPathConnected (range (AnnularCut.core A.cylinder))ᶜ := by
  letI:=ChartedSpace.locallyPathConnectedSpace (Euclid 2) S.carrier
  obtain ⟨b,cls,conn⟩:=ns
  obtain ⟨h,_,pos⟩:=(curveClass_eq_iff S b A.coreCurve.image).mp cls
  have im:=congrArg Subtype.val pos
  change (h.atTime 1).val '' b.val=range (AnnularCut.core A.cylinder) at im
  apply ((isCompact_range (AnnularCut.core A.cylinder).continuous).isClosed.isOpen_compl.isConnected_iff_isPathConnected).mp
  rw [←im,←Homeomorph.image_compl]
  exact conn.image _ (h.atTime 1).val.continuous.continuousOn

theorem Site.scale_same_label (A : Site S) (s : ℝ) (hs : 0<s) :
    (A.scale s hs).coreCurve.cls=A.coreCurve.cls := by
  apply congrArg (curveClass S)
  apply Subtype.ext; exact congrArg (fun f : C(Circle,S.carrier)=>range f) (A.scale_core s hs)

theorem Site.scale_subset (A : Site S) (s : ℝ) (hs : 0<s) (bound : s≤1) :
    AnnularCut.removed (A.scale s hs).cylinder A.cutoff.d ⊆ AnnularCut.removed A.cylinder A.cutoff.d := by
  rintro _ ⟨⟨z,t⟩,⟨_,lo,hi⟩,rfl⟩
  refine ⟨(z,s*t),⟨mem_univ _,?_,?_⟩,rfl⟩
  · nlinarith [mul_nonneg (sub_nonneg.mpr bound) A.cutoff.hd.le,mul_nonneg hs.le (show 0≤t+A.cutoff.d by linarith)]
  · exact (mul_le_mul_of_nonneg_left hi hs.le).trans (mul_le_of_le_one_left A.cutoff.hd.le bound)

/-- Each local cut uses its own transverse representative of the next
class. All sites can be narrowed independently before any surgery.
The exact original coordinate knots, markings and parametrized cores are
retained by positive rescaling. -/
theorem prepare_cuts {J : Type} (A : J→Site S) (q : S.carrier) (outside : ∀ i,q∉AnnularCut.removed (A i).cylinder (A i).cutoff.d)
    (neighbor : J→J) (ns : ∀ i, Nonseparating S (A i).coreCurve.cls)
    (meet : ∀ i,MeetOnce S (A i).coreCurve.cls (A (neighbor i)).coreCurve.cls)
    (r : ℕ) (hr : r≠0) (classify : RelativeSurfaceClassification S r) :
    ∃ (width : J→ℝ) (hw : ∀ i,0<width i),
      let B:=fun i=>(A i).scale (width i) (hw i)
      ∃ C : ∀ i,CompactPage (B i), ∀ i,
        q∉AnnularCut.removed (B i).cylinder (B i).cutoff.d ∧
        (C i).genus=r ∧ (C i).successor (B (neighbor i)) := by
  have one (i) :
      ∃ (s : ℝ) (hs : 0<s),s≤1 ∧ ∃ C : CompactPage ((A i).scale s hs),
        C.genus=r ∧ C.successor (A (neighbor i)) := by
    have con:=(A i).connected_of_nonseparating (ns i)
    obtain ⟨s,hs,small,a,inj,inner,cls⟩:=meet_once_proper (A i) (A (neighbor i)) con (meet i) 1 zero_lt_one
    let B:=(A i).scale s hs
    have cc : IsPathConnected (range (AnnularCut.core B.cylinder))ᶜ := ((A i).scale_core s hs).symm ▸ con
    obtain ⟨place⟩:=classify B cc a inj inner
    let C : CompactPage B:=⟨a,r,hr,place.comparison⟩
    exact ⟨s,hs,small,C,rfl,cls⟩
  choose s hs bound C gen succ using one
  refine ⟨s,hs,C,fun i=>⟨fun h=>outside i ((A i).scale_subset _ _ (bound i) h),gen i,?_⟩⟩
  exact (C i).successor_of_isotopic ((A (neighbor i)).scale_same_label _ _) (succ i)

end EmbeddedSurfaces.Geometry.Rim.History
#print axioms EmbeddedSurfaces.Geometry.Rim.History.prepare_cuts
