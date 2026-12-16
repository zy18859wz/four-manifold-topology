module

public import Brunnian.Geometry.SphereTopology
public import Brunnian.Background.Products
public import Brunnian.Links.Retraction
public import Brunnian.Partner.LinkCut
public import Brunnian.Branched.Pullback
public import Brunnian.Units.Meridian
public import Brunnian.Cyclic.Meridians
public import Brunnian.Algebra.Peripheral

/-!
# Independent characters on an arbitrary link exterior

Retain a single component. Its exterior has an integral character
that splits the boundary group, while the forgotten meridians bound
in the other caps. Every choice of orientations and basings is allowed.
-/

@[expose] public section
noncomputable section
namespace Brunnian.PeripheralEnds
open Set Function KnotUnits SphereTopology

variable {M : Four} {ι : Type}

theorem cap_null {E : Four} {u : V → V} {x : E.π} (h : Meridian E u x) (hu : IsEmb u cap E.pts) : x = 1 := by
  obtain ⟨B,hB,hsc⟩ := standard_cap_group SphereTopology.sphere_two
  obtain ⟨C,a,e,hC,ha,rfl⟩ := h
  let k := Emb.ofMap B E (f := u) (by rw [hB]; exact hu)
  let r := Emb.incl C B (by rw [hC,hB]; exact Basis.seam_cap)
  have he : EqOn (k.comp r).f a.f C.pts := fun _ hz => (ha (hC.le hz)).symm
  obtain ⟨g,hg⟩ := ((k.comp r).induced.congr he).conjugate a.induced
  rw [hg,Emb.comp_apply,hsc.elim (r.π _) 1,map_one,mul_one,mul_inv_cancel]

theorem onto_singleton {A : Body 3} (K : Tubed M) (hM : M.pts = sphere 4) (ad : MeridianDuality)
    (q : Emb A K.ext) (hq : IsDiff q.f A.pts (bd4 K.ext.pts)) :
    Bijective (Group.Abelianization.of.comp q.π) := by
  obtain ⟨T,t,_,hT,ht,hb⟩ := K.boundary_data ad hM
  have d : IsDiff q.f A.pts T.pts := hT.symm ▸ hq
  let a := Emb.ofMap A T d.toIsEmb
  have e : EqOn (t.comp a).f q.f A.pts := by
    change EqOn (t.f ∘ q.f) q.f _
    rw [ht,id_comp]
    exact fun _ _ => rfl
  obtain ⟨w,hw⟩ := ((t.comp a).induced.congr e).conjugate q.induced
  have eq : Group.Abelianization.of.comp q.π =
      (Group.Abelianization.of.comp t.π).comp a.π := by
    apply MonoidHom.ext
    intro z
    simp only [MonoidHom.comp_apply,hw,map_mul,map_inv,mul_comm (Group.Abelianization.of w),
      mul_inv_cancel_right,Emb.comp_apply]
  rw [eq]
  exact hb.comp (a.bijective d)

theorem single_cut {u : V → V} (h : IsEmb u cap (int4 (sphere 4))) :
    ∃ (S : Four) (K : Tubed S), S.pts = sphere 4 ∧ K.tube = u := by
  obtain ⟨S,hS,cs,_⟩ := standard_sphere sphere_four
  have t : Tubes cap S.pts (fun _ : Unit => u) := by
    rw [hS]
    exact ⟨fun _ => h,fun _ _ e => False.elim (e (Subsingleton.elim _ _))⟩
  obtain ⟨X,_,hX,_,hc,hb⟩ := standard_link_cut cs t
  rw [drill_single] at hX
  rw [iUnion_const] at hb
  exact ⟨S,⟨u,by rw [hS]; exact Basis.into_region h,X,hX,hc,hb⟩,hS,rfl⟩

theorem single_character (ad : MeridianDuality) (D : LinkData ι) (i : ι) :
    ∃ (x : D.X.π) (χ : D.X.π →* Zed), Meridian D.X (D.u i) x ∧ χ x = zGen ∧
      ∀ j, j ≠ i → ∀ z, Meridian D.X (D.u j) z → χ z = 1 := by
  obtain ⟨S,K,hS,hu⟩ := single_cut (D.tubes.emb i)
  have hY : K.ext.pts = sphere 4 \ D.u i '' int4 cap := by
    rw [← hS,← hu]
    exact K.extPts
  obtain ⟨A,hA,⟨b⟩⟩ := ad.product seam (.refl _)
  let a := Emb.ofMap A D.X (f := D.u i) (by rw [hA]; exact D.peripheral i)
  let j := Emb.incl D.X K.ext (by rw [hY]; exact Branched.exterior_sub D i)
  let q := j.comp a
  have d : IsDiff q.f A.pts (bd4 K.ext.pts) := by
    change IsDiff (D.u i) A.pts _
    rw [hA,← hu]
    exact K.tube_face
  have bi := onto_singleton K hS ad q d
  let B := b.trans (MulEquiv.ofBijective (Group.Abelianization.of.comp q.π) bi)
  let χ := B.symm.toMonoidHom.comp (Group.Abelianization.of.comp j.π)
  refine ⟨a.π (b zGen),χ,⟨A,a,b,hA,fun _ _ => rfl,rfl⟩,B.symm_apply_apply zGen,?_⟩
  intro l ne z h
  have zero : j.π z = 1 := cap_null (h.map j) (by
    rw [hY]
    exact Branched.other_cap D ⟨l,ne⟩)
  change B.symm (Group.Abelianization.of (j.π z)) = 1
  rw [zero,map_one,map_one]

theorem duals (ad : MeridianDuality) (D : LinkData ι)
    {x : ι → D.X.π} (h : ∀ i, Meridian D.X (D.u i) (x i)) : DualCharacters x := by
  intro i
  obtain ⟨w,χ,hw,one,zero⟩ := single_character ad D i
  have hz : Signed (χ (x i)) (χ w) :=
    ((h i).homology_signed hw).map (Group.Abelianization.lift χ)
  rw [one] at hz
  rcases hz with eq|eq
  · exact ⟨χ,eq,fun j hji => zero j hji _ (h j)⟩
  · refine ⟨(MulEquiv.inv Zed).toMonoidHom.comp χ,?_,?_⟩
    · change (χ (x i))⁻¹ = _
      rw [eq,inv_inv]
    · intro j hji
      change (χ (x j))⁻¹ = 1
      rw [zero j hji _ (h j),inv_one]

variable [Finite ι]

theorem open_inclusion (D : LinkData ι) :
    ∃ i : Emb D.X D.O, i.f = id ∧ Bijective i.π := by
  obtain ⟨S,hS,cs,_⟩ := standard_sphere sphere_four
  have t : Tubes cap S.pts D.u := by rw [hS]; exact D.tubes
  have h := Ends.retraction t cs.1
  unfold Ends.complement solids at h
  rw [hS,← D.Xpts,← D.Opts] at h
  obtain ⟨e,he⟩ := h
  let i := Emb.incl D.X D.O (D.exterior_open standard_shapes.capFace)
  exact ⟨i,rfl,Partner.iso_of_equivalence i e he⟩

theorem dual_character (ad : MeridianDuality) (D : LinkData ι) (i : ι) :
    ∃ (x : D.O.π) (χ : D.O.π →* Zed), Meridian D.O (D.u i) x ∧ χ x = zGen ∧
      ∀ j, j ≠ i → ∀ z, Meridian D.O (D.u j) z → χ z = 1 := by
  obtain ⟨x,χ,h,one,zero⟩ := single_character ad D i
  obtain ⟨k,hk,bk⟩ := open_inclusion D
  let F := (k.equiv bk).symm
  refine ⟨k.π x,χ.comp F.toMonoidHom,
    (h.map k).congr (by rw [hk,id_comp]; exact fun _ _ => rfl),?_,?_⟩
  · exact (congrArg χ ((k.equiv bk).symm_apply_apply x)).trans one
  · intro l ne z hz
    exact zero l ne _ (Meridian.reflect k bk
      (by rw [hk,id_comp]; exact fun _ _ => rfl) (D.peripheral l) hz)

end Brunnian.PeripheralEnds
