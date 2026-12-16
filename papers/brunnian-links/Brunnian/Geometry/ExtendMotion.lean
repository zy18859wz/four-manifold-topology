module

public import Brunnian.Geometry.Transport
public import Brunnian.Geometry.Alexander
public import Brunnian.Geometry.Pasting
public import Brunnian.Units.SphereUnit

/-!
# Extending an isotopy by the identity

Both track maps are pasted on closed sets. Applied to the complementary
ball of an embedded disk, this gives an ambient isotopy of the sphere
from the identity to any homeomorphism fixed on that disk.
-/

@[expose] public section
noncomputable section
namespace Brunnian
open Function Set KnotUnits

variable {X Y Z R : Region} {F G : ℝ × V → ℝ × V} {a p : V → V}

theorem TrackMap.glue (h : TrackMap false X F)
    (cx : IsClosed X) (cy : IsClosed Y) (cov : X ∪ Y = Z)
    (fix : EqOn F id (TrackSpace (X ∩ Y))) :
    ∃ T, TrackMap false Z T ∧ EqOn T F (TrackSpace X) ∧ EqOn T id (TrackSpace Y) := by
  classical
  let T := (TrackSpace X).piecewise F id
  have a : EqOn T F (TrackSpace X) := piecewise_eqOn _ _ _
  have b : EqOn T id (TrackSpace Y) := by
    intro z hz
    by_cases e : z ∈ TrackSpace X
    · exact (a e).trans (fix ⟨e.1,e.2,hz.2⟩)
    exact piecewise_eqOn_compl _ _ _ e
  have u : TrackSpace Z = TrackSpace X ∪ TrackSpace Y := by
    rw [← cov,TrackSpace,prod_union]
  refine ⟨T,⟨?_,?_,?_,by simp⟩,a,b⟩
  · rw [u]
    rintro z (hz|hz)
    · rw [a hz]
      exact Or.inl (h.maps hz)
    · rw [b hz]
      exact Or.inr hz
  · rw [u]
    rintro z (hz|hz)
    · rw [a hz,h.level _ hz]
    · rw [b hz,id_eq]
  · rw [u]
    exact (h.continuous.congr a).union_of_isClosed (continuousOn_id.congr b)
      (isClosed_Icc.prod cx) (isClosed_Icc.prod cy)

theorem Motion.extend_by_identity (H : Motion false X R) (cx : IsClosed X) (cy : IsClosed Y)
    (cov : X ∪ Y = Z) (meet : X ∩ Y = R) :
    ∃ J : Motion false Z ∅, EqOn J.last H.last X ∧ EqOn J.last id Y := by
  subst R
  have f : EqOn H.F id (TrackSpace (X ∩ Y)) := fun _ hz => H.fixed _ hz.1 _ hz.2
  have g : EqOn H.G id (TrackSpace (X ∩ Y)) :=
    fun _ hz => (H.symm inter_subset_left).fixed _ hz.1 _ hz.2
  obtain ⟨A,a,ax,ay⟩ := H.forward.glue cx cy cov f
  obtain ⟨B,b,bx,by'⟩ := H.backward.glue cx cy cov g
  have u : TrackSpace Z = TrackSpace X ∪ TrackSpace Y := by
    rw [← cov,TrackSpace,prod_union]
  have hl : LeftInvOn B A (TrackSpace Z) := by
    rw [u]
    rintro z (hz|hz)
    · rw [ax hz,bx (H.forward.maps hz),H.left hz]
    · rw [ay hz,id_eq,by' hz,id_eq]
  have hr : LeftInvOn A B (TrackSpace Z) := by
    rw [u]
    rintro z (hz|hz)
    · rw [bx hz,ax (H.backward.maps hz),H.right hz]
    · rw [by' hz,id_eq,ay hz,id_eq]
  have h0 : ∀ x ∈ Z, A (0,x) = (0,x) := by
    rw [← cov]
    rintro x (hx|hx)
    · exact (ax ⟨left_mem_Icc.mpr zero_le_one,hx⟩).trans (H.start x hx)
    exact ay ⟨left_mem_Icc.mpr zero_le_one,hx⟩
  refine ⟨⟨A,B,a,b,hl,hr,h0,fun _ _ _ h => False.elim h⟩,?_,?_⟩
  · exact fun _ hx => congrArg Prod.snd (ax ⟨right_mem_Icc.mpr zero_le_one,hx⟩)
  exact fun _ hy => congrArg Prod.snd (ay ⟨right_mem_Icc.mpr zero_le_one,hy⟩)

theorem alexander_ball (ha : IsDiff a (disk 4) X) (hp : TopIso p X X)
    (h : EqOn p id (a '' sphere 3)) :
    ∃ J : Motion false X (a '' sphere 3), EqOn J.last p X := by
  obtain ⟨b,hb,hl,hr⟩ := ha.inverse_exists
  have d := hb.top.comp (hp.comp ha.top)
  have hd : EqOn (b ∘ p ∘ a) id (sphere 3) := by
    intro z hz
    exact (congrArg b (h ⟨z,hz,rfl⟩)).trans (hl (sphere_disk_subset 3 hz))
  obtain ⟨H,e⟩ := alexander_trick d hd
  obtain ⟨J,k⟩ := H.transport ha (sphere_disk_subset 3) rfl
  refine ⟨J,fun x hx => ?_⟩
  obtain ⟨z,hz,rfl⟩ := ha.onto hx
  exact (k hz).trans ((congrArg a (e hz)).trans (hr (hp.maps hx)))

theorem sphere_trick (r : RoundInputs) (s : SphereDisks)
    (ha : IsEmb a (disk 4) (sphere 4)) (hp : TopIso p (sphere 4) (sphere 4))
    (fix : EqOn p id (a '' disk 4)) :
    ∃ H : Motion false (sphere 4) ∅, EqOn H.last p (sphere 4) := by
  obtain ⟨b,hb,he⟩ := other_ball r s ha
  have hit : p '' (a '' int4 (disk 4)) = a '' int4 (disk 4) :=
    (image_congr (fix.mono (image_mono inside_subset))).trans (image_id _)
  have d := hp.sdiff ((image_mono inside_subset).trans ha.maps.image_subset) hit
  have e : b '' sphere 3 = a '' sphere 3 := image_congr he
  obtain ⟨H,hH⟩ := alexander_ball hb d
    (fix.mono (e.le.trans (image_mono (sphere_disk_subset 3))))
  have ca := (r.ballCompact.image_of_continuousOn ha.smooth.continuousOn).isClosed
  have cb : IsClosed (sphere 4 \ a '' int4 (disk 4)) := by
    rw [← hb.image]
    exact (r.ballCompact.image_of_continuousOn hb.smooth.continuousOn).isClosed
  have cov : (sphere 4 \ a '' int4 (disk 4)) ∪ a '' disk 4 = sphere 4 := by
    refine Subset.antisymm (union_subset sdiff_subset ha.maps.image_subset) (fun x hx => ?_)
    by_cases h : x ∈ a '' int4 (disk 4)
    · exact Or.inr (image_mono inside_subset h)
    exact Or.inl ⟨hx,h⟩
  have meet : (sphere 4 \ a '' int4 (disk 4)) ∩ a '' disk 4 = b '' sphere 3 := by
    rw [e,← r.ballFace,bd4,edge,ha.inj.image_sdiff_subset inside_subset]
    exact Set.ext fun _ => ⟨fun h => ⟨h.2,h.1.2⟩,
      fun h => ⟨⟨ha.maps.image_subset h.1,h.2⟩,h.1⟩⟩
  obtain ⟨J,eJ,fJ⟩ := H.extend_by_identity cb ca cov meet
  refine ⟨J,fun x hx => ?_⟩
  rcases cov.ge hx with h|h
  · exact (eJ h).trans (hH h)
  exact (fJ h).trans (fix h).symm

end Brunnian
