module

public import Brunnian.Background.Tubes
public import Brunnian.Links.Independence
public import Brunnian.Links.Rebase

/-!
# Changing tubes without moving a based axis

A full motion relative to the core link gives a homotopy of the identity on
its open complement. Thus meridians for two arbitrary systems of product
coordinates agree there with the same based group elements. A compact axis
avoiding the new tubes can be kept literally unchanged.
-/

@[expose] public section
noncomputable section
namespace Brunnian
open Set Function KnotUnits

theorem Motion.fixed_complement {X C R : Region} {O : Four}
    (H : Motion true X R) (s : R ⊆ X) (h : O.pts = X \ C)
    (fix : ∀ t ∈ Times, ∀ x ∈ C, H.F (t,x) = (t,x)) (sub : C ⊆ X) :
    IsDiff H.last O.pts O.pts ∧ Induces O O H.last (MonoidHom.id O.π) := by
  have he : EqOn H.last id C :=
    fun x hx => congrArg Prod.snd (fix 1 (right_mem_Icc.mpr zero_le_one) x hx)
  have d : IsDiff H.last O.pts O.pts := by
    rw [h]
    exact (H.diff s).sdiff sub ((image_congr he).trans (image_id _))
  refine ⟨d,(Induces.id O).homotopic (.id _) d.toIsEmb ?_⟩
  have sub' : O.pts ⊆ X := h.le.trans sdiff_subset
  have m (t : unitInterval) (x : O.pts) : (H.F (t.val,x.val)).2 ∈ O.pts := by
    have hm : (t.val,x.val) ∈ TrackSpace X := ⟨t.property,sub' x.property⟩
    apply h.ge
    refine ⟨(H.forward.maps hm).2,fun hz => ?_⟩
    have a := fix t t.property _ hz
    have e : (t.val,(H.F (t.val,x.val)).2) = H.F (t.val,x.val) :=
      Prod.ext (H.forward.level _ hm).symm rfl
    have l := H.left hm
    rw [← e] at l
    have k := H.left (show (t.val,(H.F (t.val,x.val)).2) ∈ TrackSpace X from
      ⟨t.property,sub hz⟩)
    rw [a] at k
    have ex : (H.F (t.val,x.val)).2 = x.val := congrArg Prod.snd (k.symm.trans l)
    exact (h.le x.property).2 (ex ▸ hz)
  refine ⟨⟨⟨fun z => ⟨_,m z.1 z.2⟩,?_⟩,?_,?_⟩⟩
  · apply Continuous.subtype_mk
    have a : Continuous (fun z : unitInterval × O.pts => (z.1.val,z.2.val)) := by fun_prop
    exact (H.forward.continuous.comp_continuous a (fun z =>
      ⟨z.1.property,sub' z.2.property⟩)).snd
  · intro x
    exact Subtype.ext (congrArg Prod.snd (H.start x.val (sub' x.property)))
  · intro x
    rfl

variable {ι : Type} [Finite ι] {D C : LinkData ι}

theorem LinkData.same_meridian (p : TubularUniqueness cap belt) (face : bd4 cap = seam)
    (e : D.L = C.L) {i : ι} {x : D.O.π} (h : Meridian D.O (D.u i) x) :
    Meridian D.O (C.u i) x := by
  obtain ⟨S,hS,_⟩ := sphere_body (n := 4) (by decide) (by decide)
  have a : Tubes cap S.pts D.u := by rw [hS]; exact D.tubes
  have b : Tubes cap S.pts C.u := by rw [hS]; exact C.tubes
  obtain ⟨_,_,_,H,fix,he⟩ := p a b (congrFun e)
  have hs : (⋃ i, D.L i) ⊆ S.pts := D.union_sub.trans hS.ge
  have ho : D.O.pts = S.pts \ ⋃ i, D.L i := by rw [hS,D.open_eq]
  have hf (t) (ht : t ∈ Times) (y) (hy : y ∈ ⋃ i, D.L i) : H.F (t,y) = (t,y) := by
    obtain ⟨j,hj⟩ := mem_iUnion.mp hy
    exact fix j t ht y hj
  obtain ⟨d,u⟩ := H.fixed_complement sdiff_subset ho hf hs
  let j : Emb D.O D.O := ⟨H.last,_,d.toIsEmb,u⟩
  have v : OnFaces D C j.f := by
    intro k
    obtain ⟨r,hr,er⟩ := coordinates_of_images (Partner.emb_region (a.emb k))
      (Partner.emb_region (b.emb k)) (H.diff sdiff_subset) (he k)
    exact ⟨r,by rw [← face]; exact hr.on_edge 4,er.mono seam_subset_cap⟩
  let t : Peripheral D.O D.O D.u C.u := ⟨j,d,v⟩
  exact t.meridian h

theorem LinkData.transfer_axis (p : TubularUniqueness cap belt) (P : LinkInputs)
    (face : bd4 cap = seam) (e : D.L = C.L) {b : FreeGroup ι ≃* D.X.π}
    (hb : MeridianBasis D.X D.u b) {w : FreeGroup ι} {t : V → V}
    (r : Represents D.X t (b w)) (ht : IsEmb t handle (int4 C.X.pts)) :
    ∃ a : FreeGroup ι ≃* C.X.π, MeridianBasis C.X C.u a ∧ Represents C.X t (a w) := by
  obtain ⟨j,hj,bj⟩ := D.in_open P face
  obtain ⟨l,hl,bl⟩ := C.in_open P face
  have ho : IsDiff id C.O.pts D.O.pts := by
    rw [C.open_eq,D.open_eq,e]
    exact .id _
  let k := Emb.ofMap C.O D.O ho.toIsEmb
  let i := k.comp l
  have hi : i.f = id := hl
  have bi := Partner.iso_comp k l (k.bijective ho) bl
  let c := b.trans (j.equiv bj)
  have hc : MeridianBasis D.O C.u c := by
    intro z
    exact LinkData.same_meridian p face e
      (((hb z).map j).congr (by rw [hj,id_comp]; exact fun _ _ => rfl))
  have h : Represents D.O t (c w) := by
    have a := r.map j
    rw [hj,id_comp] at a
    exact a
  refine ⟨c.trans (i.equiv bi).symm,fun z => ?_,
    Basis.through_puncture i hi bi h (fun _ hx =>
      inside_subset (ht.maps (Basis.core_subset hx)))⟩
  exact Meridian.reflect i bi (by rw [hi]; exact fun _ _ => rfl) (C.peripheral z) (hc z)

end Brunnian
