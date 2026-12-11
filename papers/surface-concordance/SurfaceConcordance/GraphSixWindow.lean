import SurfaceConcordance.GraphSixNonsep

/-! A compact patch in the actual double encompassing all cyclic surfaces.
The angular chart is injective on the patch, and interior on the surfaces
in both its ambient spaces, including the seams of the twisted annulus. -/
noncomputable section
namespace SurfaceConcordance.GraphBuild.Cyclic
open Topology Set
open Klein (Ann)
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

def window : Set N := range includeQ ∪ range column
theorem window_compact : IsCompact window :=
  (isCompact_range includeQ.continuous).union (isCompact_range column.continuous)
instance : CompactSpace ↥window := isCompact_iff_compactSpace.mp window_compact

theorem folds {x : N} (h : x ∈ window) : fold x ∈ range attach.L := by
  rcases h with ⟨q,rfl⟩|⟨⟨a,u⟩,rfl⟩
  · exact ⟨q,rfl⟩
  obtain ⟨t,ht⟩ := column_fold a u
  exact ⟨_,ht.symm⟩

def project : C(↥window,Q) :=
  let e := (attach.L.continuous.isClosedEmbedding attach.inj_left).isEmbedding.toHomeomorph
  ⟨fun x => e.symm ⟨fold x.val,folds x.property⟩,
    e.symm.continuous.comp ((fold.continuous.comp continuous_subtype_val).subtype_mk _)⟩

theorem project_eq (x : ↥window) : attach.L (project x) = fold x.val := by
  let e := (attach.L.continuous.isClosedEmbedding attach.inj_left).isEmbedding.toHomeomorph
  exact congrArg Subtype.val (e.apply_symm_apply ⟨fold x.val,folds x.property⟩)

def coords : C(↥window, Surface × Cycle) :=
  ⟨fun x => ((project x).1,vertical x.val),
    project.continuous.fst.prodMk (vertical.continuous.comp continuous_subtype_val)⟩

theorem coords_left {x : ↥window} (q : Q) (h : x.val = includeQ q) :
    coords x = (q.1,ang ((q.2:ℝ)/2)) := by
  have e : project x = q := attach.inj_left ((project_eq x).trans (congrArg fold h))
  change ((project x).1,vertical x.val) = _
  rw [e,h]
  rfl

theorem coords_column {x : ↥window} (a : Ann) (u : Cycle) (h : x.val = column (a,u)) :
    coords x = (B a,u) := by
  obtain ⟨t,ht⟩ := column_fold a u
  have e : project x = (B a,t) := attach.inj_left
    ((project_eq x).trans ((congrArg fold h).trans ht))
  change ((project x).1,vertical x.val) = _
  rw [e,h,column_read]

theorem coords_uniq (x : ↥window) (s : Surface) (t : I)
    (h : coords x = (s,ang ((t:ℝ)/2))) : x.val = includeQ (s,t) := by
  rcases x.property with ⟨⟨y,r⟩,e⟩|⟨⟨a,u⟩,e⟩
  · obtain ⟨rfl,h'⟩ := Prod.mk.inj ((coords_left _ e.symm).symm.trans h)
    have m (z : I) : (z:ℝ)/2 ∈ Ico (0:ℝ) (0+1) := by
      constructor <;> linarith [z.property.1,z.property.2]
    have hrt := (AddCircle.coe_eq_coe_iff_of_mem_Ico (p:=1) (m r) (m t)).mp h'
    rw [← show r = t from Subtype.ext (by linarith)]
    exact e.symm
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj ((coords_column a u e.symm).symm.trans h)
    exact e.symm.trans (column_left _ _)

theorem coords_emb : IsEmbedding coords := by
  apply (show Function.Injective coords → IsEmbedding coords from
    fun inj => (coords.continuous.isClosedEmbedding inj).isEmbedding)
  intro x y h
  apply Subtype.ext
  rcases x.property with ⟨⟨s,t⟩,e⟩|⟨⟨a,u⟩,e⟩
  · exact e.symm.trans (coords_uniq y s t (h.symm.trans (coords_left _ e.symm))).symm
  rcases y.property with ⟨⟨s,t⟩,k⟩|⟨⟨b,v⟩,k⟩
  · exact (coords_uniq x s t (h.trans (coords_left _ k.symm))).trans k
  have q := Prod.mk.inj ((coords_column a u e.symm).symm.trans
    (h.trans (coords_column b v k.symm)))
  obtain ⟨rfl,rfl⟩ := And.intro (B_closed.injective q.1) q.2
  exact e.symm.trans k

theorem over_B {z : N} {a : Ann} {t : I} (h : fold z = attach.L (B a,t)) :
    z ∈ range column := by
  have hz : z ∈ range duplicate.L ∪ range duplicate.R := by rw [duplicate.exhaust]; trivial
  rcases hz with ⟨m,rfl⟩|⟨m,rfl⟩
  · change m = _ at h
    subst m
    exact ⟨_,column_left a t⟩
  · change m = _ at h
    subst m
    obtain ⟨u,hu⟩ := column_right a t
    exact ⟨_,hu⟩

theorem window_open_near {d : ℕ} (hd : 0 < d) : sheets d ⊆ interior window := by
  let bad := fold ⁻¹' range attach.R ∪ (duplicate.R.comp attach.L) '' (rest ×ˢ (univ : Set I))
  have cl : IsClosed bad := ((isCompact_range attach.R.continuous).isClosed.preimage
      fold.continuous).union ((rest_compact.prod isCompact_univ).image
      (duplicate.R.comp attach.L).continuous).isClosed
  have sub : badᶜ ⊆ window := by
    intro z h
    have hz : z ∈ range duplicate.L ∪ range duplicate.R := by rw [duplicate.exhaust]; trivial
    rcases hz with ⟨m,rfl⟩|⟨m,rfl⟩
    · have hm : m ∈ range attach.L ∪ range attach.R := by rw [attach.exhaust]; trivial
      rcases hm with ⟨q,rfl⟩|k
      · exact .inl ⟨q,rfl⟩
      · exact (h (.inl k)).elim
    · have hm : m ∈ range attach.L ∪ range attach.R := by rw [attach.exhaust]; trivial
      rcases hm with ⟨⟨s,t⟩,rfl⟩|k
      · rcases cover_base s with hs|⟨a,rfl⟩
        · exact (h (.inr ⟨(s,t),⟨hs,mem_univ _⟩,rfl⟩)).elim
        · exact .inr (over_B (a:=a) (t:=t) rfl)
      · exact (h (.inl k)).elim
  intro z hz
  apply interior_maximal sub cl.isOpen_compl
  rintro (⟨v,hv⟩|⟨⟨s,t⟩,ht,rfl⟩)
  · exact over_V_free hd hv.symm hz
  · exact right_free hd ht.1 t hz

def in_window {d : ℕ} (hd : 0 < d) (x : ↥(sheets d)) : ↥window :=
  ⟨x.val,interior_subset (window_open_near hd x.property)⟩

theorem coords_sheet {d : ℕ} (hd : 0 < d) (x : ↥(sheets d)) :
    coords (in_window hd x) = (site d x,vertical x.val) := by
  have e : project (in_window hd x) = folded d x :=
    attach.inj_left ((project_eq _).trans (folded_eq d x).symm)
  exact Prod.ext (congrArg (fun q : Q => q.1) e) rfl

theorem coords_open_near {d : ℕ} (hd : 0 < d) (x : ↥(sheets d)) :
    coords (in_window hd x) ∈ interior (range coords) := by
  by_cases hs : site d x ∈ rest
  · obtain ⟨i,hi⟩ := rest_form hd x hs
    have op : IsOpen (ang '' Ioo (0:ℝ) (1/2)) :=
      (AddCircle.isCoveringMap_coe (1:ℝ)).isOpenMap _ isOpen_Ioo
    rw [coords_left (x:=in_window hd x) (site d x,times d i) hi]
    refine interior_maximal ?_ (isOpen_univ.prod op) ⟨mem_univ _,(times d i:ℝ)/2,?_,rfl⟩
    · rintro ⟨s,u⟩ ⟨_,r,hr,rfl⟩
      let t : I := ⟨2*r,by constructor <;> linarith [hr.1,hr.2]⟩
      refine ⟨⟨includeQ (s,t),.inl ⟨_,rfl⟩⟩,?_⟩
      rw [coords_left (s,t) rfl]
      dsimp [t]
      rw [show 2*r/2 = r by ring]
    · simp only [time_eq]
      constructor <;> linarith [level_pos d i,level_lt i.isLt]
  · rw [coords_sheet]
    refine interior_maximal ?_ (rest_compact.isClosed.isOpen_compl.prod isOpen_univ)
      ⟨hs,mem_univ _⟩
    rintro ⟨s,u⟩ h
    obtain ⟨a,rfl⟩ := (cover_base s).resolve_left h.1
    exact ⟨⟨column (a,u),.inr ⟨_,rfl⟩⟩,coords_column a u rfl⟩

end SurfaceConcordance.GraphBuild.Cyclic

