module

public import Brunnian.Relative.DiskLink
public import Brunnian.Relative.Target
public import Brunnian.Links.Movement

/-!
# Smooth relative isotopy for every proper sublink

In the positive half of a deleted complement, move a null tube separated
from all spanning balls to the given axis. The corresponding moved spanning
balls now avoid the axis. Their face coordinates agree near the equator
after applying the satellite identification, so the height compression
can be made in both systems with exactly the same terminal disks.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Relative

open Set Function KnotUnits

variable {ι : Type} {Δ : ι → Region} {M : Four} {K : Tubed M} {w : FreeGroup ι}
    {U D : LinkData ι} {c : StandardChart Δ} {S : Satellite K w U D}

def HalfBalls.restrict {X : Four} (B : HalfBalls ι X) (A : Set ι) : HalfBalls A X :=
  ⟨fun j => B.b j, fun j => B.emb j, fun _ _ hn => B.disjoint (Subtype.val_injective.ne hn),
    fun j => B.inside j, fun j => B.boundary j⟩

namespace InFront

variable (h : InFront c S)
include h

theorem north_in {A : Set ι} {B : Four} (P : AxisChoice)
    (hi : int4 B.pts = int4 plus \ omitted (fun i : A => c.t i)) :
    IsEmb S.t handle (int4 B.pts) := by
  rw [hi,inside_plus P.disk]
  apply S.tube.restrict Subset.rfl
  intro x hx
  refine ⟨h.north (mem_image_of_mem _ hx),?_⟩
  intro hn
  obtain ⟨i,hi⟩ := mem_iUnion.mp hn
  have hm : S.t x ∈ U.L i := by rw [h.source]; exact hi
  exact (S.pattern P.recognition.shapes.capFace i (image_mono belt_subset_cap hm)).2
    (mem_image_of_mem _ hx)

theorem null_in_front [Finite ι] (P : AxisChoice) {A : Set ι} (hw : retain A w = 1) :
    ∃ B : Four, B.pts = plus \ omitted (fun i : A => c.t i) ∧
      int4 B.pts = int4 plus \ omitted (fun i : A => c.t i) ∧
      IsEmb S.t handle (int4 B.pts) ∧ Represents B S.t 1 := by
  obtain ⟨C,hC⟩ := U.sublink P.recognition.link A
  have he : ∀ j : A, C.u j = U.u j := congrFun hC
  have hl : C.L = fun i : A => slice (c.t i) := by
    funext i
    rw [← congrFun h.source i.val, LinkData.L, LinkData.L, he]
  obtain ⟨B,j,hB,hi,hj,bj⟩ := front_group P (c.positive.subfamily A) hl
  have hr := U.deletion_null P.recognition S.b S.basis he S.axis hw
  have hu := h.north_in P hi
  have ht := Basis.through_puncture j hj bj hr
    (fun _ hz => inside_subset (hu.maps (Basis.core_subset hz)))
  rw [map_one] at ht
  exact ⟨B,hB,hi,hu,ht⟩

theorem place_balls [Finite ι] (P : AxisChoice) (move : CompactTubeMotion)
    {A : Set ι} (hw : retain A w = 1) :
    ∃ (Q : Region) (f : V → V), Placement Q f ∧
      (∀ i : A, spanBall (c.t i) '' halfBall ⊆ Q) ∧
      ∀ i : A, f '' front (c.t i) = upper D i := by
  obtain ⟨B,hB,hi,hu,ru⟩ := h.null_in_front P hw
  obtain ⟨v,hv,rv,neg⟩ := target P hB
  have vt : Tubes handle B.pts (fun _ : Unit => v) :=
    ⟨fun _ => hv, fun _ _ hne => (hne (Subsingleton.elim _ _)).elim⟩
  have ut : Tubes handle B.pts (fun _ : Unit => S.t) :=
    ⟨fun _ => hu, fun _ _ hne => (hne (Subsingleton.elim _ _)).elim⟩
  obtain ⟨g,C,hg,hc,hs,hfix,he⟩ := move_in_complement move hB (omitted_closed _) vt ut
    (x := fun _ => 1) (fun _ => rv) (fun _ => ru)
  have hsub := hs.trans (hi.le.trans sdiff_subset)
  have hd : Disjoint C equator :=
    disjoint_left.mpr fun _ hx hy => ((boundary_plus P.disk).ge hy).2 (hsub hx)
  have p := h.upper_placement.precompose hg hc hd hfix
  refine ⟨_,_,p,?_,?_⟩
  · intro i
    rintro _ ⟨x,hx,rfl⟩
    have hp := (span_plus_iff (c.small i) x).mpr hx.2
    refine ⟨hp,hg.maps hp,?_⟩
    intro hn
    have h' := (he ()).ge (image_mono inside_subset hn)
    obtain ⟨z,hz,hz'⟩ := h'
    have hzp : z ∈ plus := (hB.le ((Partner.emb_region hv).maps.image_subset hz)).1
    have eq := hg.inj hzp hp hz'
    exact (neg z hz).not_ge (eq.symm ▸ span_nonneg (c.small i) hx)
  · intro i
    have fix : EqOn g id (front (c.t i)) := by
      intro x hx
      exact hfix ⟨hx.2, fun hC => (hi.le (hs hC)).2 (mem_iUnion.mpr ⟨i,hx.1⟩)⟩
    rw [image_comp,image_congr fix,image_id,h.front_image P.recognition.shapes.capFace]

theorem proper [Finite ι] (P : AxisChoice) (move : CompactTubeMotion)
    (ext : FaceExtension) (hw : BrunnianWord w) (A : Set ι) (ha : A ≠ univ) :
    Isotopic true (disk 4) (sphere 3) (fun i : A => c.cut D i) (fun i : A => Δ i) := by
  obtain ⟨Q,f,p,hs,he⟩ := h.place_balls P move (hw.deleted ha)
  obtain ⟨X,hX⟩ := plus_model P.disk
  let B := (c.balls P.disk hX).restrict A
  have sub (i : A) : B.b i '' halfBall ⊆ Q := hs i
  have eq : B.disks = (fun i : A => front (c.t i)) := funext fun i => span_front (c.small i)
  have him : displayed f B.disks = (fun i : A => upper D i) := by
    rw [eq]; exact funext he
  have hiso := p.slide P.disk hX B sub ext
  rw [him,eq,hX,boundary_plus P.disk] at hiso
  exact c.return_isotopy P.disk D Subtype.val hiso

end InFront
end Brunnian.Relative

