module

public import Brunnian.Euclidean.Seam
public import Brunnian.Geometry.SphereTopology
public import Brunnian.Partner.ProductGroups
public import Brunnian.Appendix.Turn

/-!
# A generating circle in each product face

A fibre of the projection onto the two-sphere meets the whole normal
circle. Projection onto that circle has simply connected other factor.
The displayed section therefore induces an isomorphism on π₁.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Euclidean
open Set Function CategoryTheory FundamentalGroupoid Appendix
open KnotUnits KnotUnits.Stereo Packing

def faceSection : C(CircleMap.S,↥seam) := by
  refine ⟨fun z => ⟨pt (z.val 0) (z.val 1) 1 0 0,pt_plane _ _ _ _ _,?_,?_⟩,?_⟩
  · rw [squareSum02]
    exact (squareSum02 z.val).symm.trans z.property.2
  · rw [squareSum25]
    change (1:ℝ)^2 + 0^2 + 0^2 = 1
    norm_num
  · apply Continuous.subtype_mk
    apply continuous_pi
    intro j
    unfold pt
    split_ifs
    · exact (continuous_apply (0 : Fin 10)).comp continuous_subtype_val
    · exact (continuous_apply (1 : Fin 10)).comp continuous_subtype_val
    all_goals exact continuous_const

def faceProduct : ↥seam ≃ₜ CircleMap.S × ↥(sphere 2) :=
  unpackHomeo (m := 2) (n := 3) (by decide) (fun _ h => h.1) (fun _ h => h.1)
    prod_seam.symm

def faceFirst : C(↥seam,CircleMap.S) :=
  ContinuousMap.fst.comp ⟨faceProduct,faceProduct.continuous⟩

theorem face_section : faceFirst.comp faceSection = ContinuousMap.id _ := by
  ext1 z
  apply Subtype.ext
  change left 2 (pt (z.val 0) (z.val 1) 1 0 0) = z.val
  refine Eq.trans ?_ (Bing.unpack2 z.property.1)
  funext j
  fin_cases j <;> rfl

theorem face_iso (z : CircleMap.S) :
    Bijective ((FundamentalGroupoid.map faceSection).mapEnd (mk z)) := by
  let _ := SphereTopology.sphere_two
  have b : Bijective ((FundamentalGroupoid.map faceFirst).mapEnd (mk (faceSection z))) :=
    fst_after_homeomorph faceProduct (faceSection z)
  apply (Bijective.of_comp_iff' b _).mp
  change Bijective ((FundamentalGroupoid.map faceSection ⋙
    FundamentalGroupoid.map faceFirst).mapEnd (mk z))
  rw [← FundamentalGroupoid.map_comp,face_section,FundamentalGroupoid.map_id]
  exact bijective_id

theorem face_iff {ι : Type} (D : LinkData ι) (i : ι) {x : D.O.π}
    (t : ℝ) (hp : 0 < t) (hl : t ≤ 1) :
    Meridian D.O (D.u i) x ↔
    LocalGenerator ((D.radialFace i t hp hl).comp faceSection) D.O.base x := by
  let _ := seam_path
  let _ : PathConnectedSpace CircleMap.S := CircleMap.model.pc
  rw [Meridian.local_iff (D.in_open_face i), LocalGenerator.homotopy_iff
    (D.homotopy_face i t hp hl)]
  exact (LocalGenerator.precomp_iff _ _ CircleMap.start
    (LocalGenerator.paths _) (LocalGenerator.paths _) (face_iso _)).symm

theorem hollow_iff {n m : ℕ} {L : Link n m} {b : L.Complement}
    {μ : FundamentalGroup L.Complement b} (A : PairChart L) :
    LocalGenerator A.incl b μ ↔ LocalGenerator (A.incl.comp (Hollow.core n)) b μ := by
  let _ : PathConnectedSpace CircleMap.S := CircleMap.model.pc
  let f := FundamentalGroupoidFunctor.equivOfHomotopyEquiv (Hollow.coreEquiv n)
  let e : CircleMap.model.π ≃* FundamentalGroup (Hollow n) (Hollow.core n CircleMap.start) :=
    f.fullyFaithfulFunctor.mulEquivEnd (mk CircleMap.start)
  exact (LocalGenerator.precomp_iff A.incl (Hollow.core n) CircleMap.start
    (LocalGenerator.paths _) (Hollow.joined _) e.bijective).symm

end Brunnian.Euclidean
