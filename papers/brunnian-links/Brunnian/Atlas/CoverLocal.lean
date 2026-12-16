module

public import Brunnian.Atlas.CoverCalculus

/-!
# Smooth local diffeomorphisms and lifting in charts

Every local homeomorphism to a space with a smooth atlas pulls that
atlas back. The resulting structure is unique up to the identity
diffeomorphism. The smoothness test for lifts also holds on subsets.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Classifying.Atlas
open Set Function

variable {n m k : ℕ} {E F G : Type}
    [TopologicalSpace E] [TopologicalSpace F] [TopologicalSpace G]
    {A : Atlas n E} {B : Atlas m F} {C : Atlas k G}
    {s : Set G} {p : E → F} {l : G → E} {f : G → F}

/-- A local diffeomorphism in the topologies of the given atlases. -/
def LocalDiff (A : Atlas n E) (B : Atlas m F) (p : E → F) : Prop :=
  ∀ x, ∃ U W, IsOpen U ∧ IsOpen W ∧ x ∈ U ∧ A.Diffeomorphism B p U W

namespace LocalDiff

theorem of_diff (h : A.Diffeomorphism B p univ univ) : A.LocalDiff B p :=
  fun _ => ⟨univ,univ,isOpen_univ,isOpen_univ,trivial,h⟩

theorem isLocalHomeomorph (h : A.LocalDiff B p) : IsLocalHomeomorph p := by
  intro x
  obtain ⟨U,W,hU,hW,hx,hd⟩ := h x
  exact ⟨hd.partialHomeo hU hW,hx,rfl⟩

theorem smooth (h : A.LocalDiff B p) : A.Smooth B p univ := by
  apply Smooth.of_local
  intro x _
  obtain ⟨U,_,hU,_,hx,hd⟩ := h x
  exact ⟨U,hU,hx,hd.smooth.mono inter_subset_right⟩

/-- Smoothness is detected after projection through a local diffeomorphism. -/
theorem smooth_lift (h : A.LocalDiff B p) (hc : ContinuousOn l s)
    (hs : C.Smooth B (p ∘ l) s) : C.Smooth A l s := by
  apply Smooth.of_local
  intro x hx
  obtain ⟨U,W,hU,_,hxU,hd⟩ := h (l x)
  obtain ⟨v,hv,hl,_⟩ := hd.inverse_exists
  obtain ⟨O,hO,eO⟩ := continuousOn_iff'.mp hc _ hU
  have sub : MapsTo l (s ∩ O) U := fun _ hy => (eO.ge ⟨hy.2,hy.1⟩).1
  exact ⟨O,hO,(eO.le ⟨hxU,hx⟩).1,
    (hv.smooth.comp (hs.mono inter_subset_left) (hd.maps.comp sub)).congr
      (fun _ hy => (hl (sub hy)).symm)⟩

/-- The inverse on the lifted image is the original inverse after projection. -/
theorem embedding_lift (h : A.LocalDiff B p) (hc : ContinuousOn l s)
    (hf : C.Embedding B f s univ) (he : EqOn (p ∘ l) f s) :
    C.Embedding A l s univ := by
  obtain ⟨v,hv,sv⟩ := hf.inverse
  refine ⟨mapsTo_univ _ _,h.smooth_lift hc (hf.smooth.congr he),v ∘ p,
    fun _ hx => (congrArg v (he hx)).trans (hv hx),
    sv.comp (h.smooth.mono (subset_univ _)) ?_⟩
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨x,hx,(he hx).symm⟩

theorem unique_structure {A' : Atlas n E} (h : A.LocalDiff B p) (h' : A'.LocalDiff B p) :
    A.Diffeomorphism A' id univ univ := by
  refine ⟨⟨mapsTo_univ _ _,h'.smooth_lift continuousOn_id h.smooth,id,
    fun _ _ => rfl,?_⟩,fun x hx => ⟨x,hx,rfl⟩⟩
  rw [image_id]
  exact h.smooth_lift continuousOn_id h'.smooth

end LocalDiff

/-- Pull back an atlas along any local homeomorphism. The chart at x
first projects to the base, then uses the chart centered at its image. -/
theorem pullback (B : Atlas m F) (hp : IsLocalHomeomorph p) :
    ∃ A : Atlas m E, A.LocalDiff B p := by
  have hc := hp.continuous
  choose e he ep using hp
  let A : Atlas m E := {
    model := fun i => B.model (p i)
    chart := fun i => (e i).trans (B.chart (p i))
    center := fun i => ⟨he i,by
      change e i i ∈ (B.chart (p i)).source
      rw [← ep i]
      exact B.center _⟩
    transition := by
      intro i j
      obtain ⟨u,hu,eu⟩ := B.transition (p i) (p j)
      let S := ((e i).trans (B.chart (p i))).source ∩ ((e j).trans (B.chart (p j))).source
      have hm : MapsTo p S ((B.chart (p i)).source ∩ (B.chart (p j)).source) := by
        intro x hx
        exact ⟨(congrFun (ep i) x).symm ▸
          (show e i x ∈ (B.chart (p i)).source from hx.1.2),
          (congrFun (ep j) x).symm ▸ (show e j x ∈ (B.chart (p j)).source from hx.2.2)⟩
      refine ⟨u,hu.mono ?_,fun x hx => ?_⟩
      · rintro _ ⟨x,hx,rfl⟩
        exact ⟨p x,hm hx,congrArg (B.coord (p i)) (congrFun (ep i) x)⟩
      · rw [OpenPartialHomeomorph.trans_apply,OpenPartialHomeomorph.trans_apply,
          ← congrFun (ep i) x,← congrFun (ep j) x,eu _ (hm hx)] }
  have eq (i x : E) : A.coord i x = B.coord (p i) (p x) :=
    congrArg (B.coord (p i)) (congrFun (ep i) x).symm
  have sub {i x : E} (hx : x ∈ (A.chart i).source) : p x ∈ (B.chart (p i)).source := by
    rw [congrFun (ep i) x]
    exact hx.2
  have hs : A.Smooth B p univ := by
    refine ⟨hc.continuousOn,fun i j => ?_⟩
    obtain ⟨u,hu,eu⟩ := B.transition (p i) j
    refine ⟨u,hu.mono ?_,fun x hx => ?_⟩
    · rintro _ ⟨x,hx,rfl⟩
      exact ⟨p x,⟨sub hx.1.2,hx.2⟩,(eq i x).symm⟩
    · rw [eq]
      exact eu _ ⟨sub hx.1.2,hx.2⟩
  refine ⟨A,fun x => ⟨(e x).source,(e x).target,(e x).open_source,(e x).open_target,
    he x,?_⟩⟩
  have ep' : p '' (e x).source = (e x).target := by
    rw [ep x,(e x).image_source_eq_target]
  refine ⟨⟨fun y hy => ep'.le (mem_image_of_mem _ hy),
    hs.mono (subset_univ _),(e x).symm,?_,?_⟩,ep'.ge⟩
  · intro y hy
    rw [ep x,(e x).left_inv hy]
  · rw [ep']
    refine ⟨(e x).continuousOn_symm,fun i j => ?_⟩
    obtain ⟨u,hu,eu⟩ := B.transition i (p j)
    have hr (y : F) (hy : y ∈ (e x).target) : p ((e x).symm y) = y := by
      rw [ep x,(e x).right_inv hy]
    have hm : B.overlap A (e x).symm (e x).target i j ⊆
        (B.chart i).source ∩ (B.chart (p j)).source := by
      intro y hy
      have hsub := sub (i := j) (x := (e x).symm y) hy.2
      rw [hr _ hy.1.1] at hsub
      exact ⟨hy.1.2,hsub⟩
    refine ⟨u,hu.mono (image_mono hm),fun y hy => ?_⟩
    rw [eq,hr _ hy.1.1]
    exact eu _ (hm hy)

end Brunnian.Classifying.Atlas
