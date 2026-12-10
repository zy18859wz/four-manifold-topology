import EmbeddedSurfaces.Surface.LabelPolygon

/-! Homeomorphisms of a one-face cell decomposition lift to the closed cut
disk. Finite fibers of the quotient and connected neighborhoods on the disk
interior determine the lift on all the banks. -/
noncomputable section

namespace EmbeddedSurfaces.Geometry.Labels.PolygonLift
open Set Filter Topology LabelDisk

/-- A projected limit under a finite-fiber compact map lifts along a filter
with a basis of connected image sets. -/
theorem branch_limit {A B C : Type*} [TopologicalSpace B] [T2Space B]
    [TopologicalSpace C] [CompactSpace C] [T2Space C] (l : Filter A) [l.NeBot]
    (f : A → C) (π : C → B) (hc : Continuous π) (y : B)
    (lim : Tendsto (π ∘ f) l (𝓝 y)) (fin : (π ⁻¹' {y}).Finite)
    (basis : ∀ U ∈ l, ∃ V ∈ l, V ⊆ U ∧ IsPreconnected (f '' V)) :
    ∃ c, π c = y ∧ Tendsto f l (𝓝 c) := by
  obtain ⟨c, _, hcl⟩ := isCompact_univ.exists_mapClusterPt
    (f := l) (u := f) (by simp)
  have hc' : π c = y :=
    eq_of_nhds_neBot ((hcl.tendsto_comp (hc.tendsto c)).clusterPt.mono lim)
  refine ⟨c, hc', (nhds_basis_opens c).tendsto_right_iff.mpr ?_⟩
  rintro W ⟨hcW, hW⟩
  let K := (π ⁻¹' {y}) \ {c}
  have hK : IsCompact K := (fin.subset sdiff_subset).isCompact
  obtain ⟨V, U, hV, hU, hKV, hcU, hVU⟩ := hK.separation_of_notMem (x := c) (by simp [K])
  let O := U ∩ W
  have hO : IsOpen O := hU.inter hW
  have hcov : π ⁻¹' {y} ⊆ O ∪ V := by
    intro w hw
    by_cases hwc : w = c
    · subst w
      exact Or.inl ⟨hcU,hcW⟩
    · exact Or.inr (hKV ⟨hw, hwc⟩)
  have closedImage : IsClosed (π '' (O ∪ V)ᶜ) :=
    (((hO.union hV).isClosed_compl.isCompact).image hc).isClosed
  have outside : y ∈ (π '' (O ∪ V)ᶜ)ᶜ := by
    rintro ⟨w,hw,rfl⟩
    exact hw (hcov rfl)
  have good : f ⁻¹' (O ∪ V) ∈ l := by
    filter_upwards [lim (closedImage.isOpen_compl.mem_nhds outside)] with w hw
    by_contra h
    exact hw ⟨f w, h, rfl⟩
  obtain ⟨T, hT, hTU, hconn⟩ := basis _ good
  obtain ⟨w,hw,hTw⟩ := ((hcl.frequently (hO.mem_nhds ⟨hcU,hcW⟩)).and_eventually hT).exists
  have sub : f '' T ⊆ O := hconn.subset_left_of_subset_union hO hV
    (hVU.symm.mono_left inter_subset_left) (image_subset_iff.mpr hTU) ⟨_,⟨w,hTw,rfl⟩,hw⟩
  exact Filter.mem_of_superset hT <| fun w hw => (sub (mem_image_of_mem f hw)).2



variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : ClosedOriented 2}
def diskInterior (E : Type) [NormedAddCommGroup E] : Set (Ball E) := {p | ‖p.val‖ < 1}

theorem interior_dense : Dense (diskInterior E) := by
  intro p
  rw [closure_subtype]
  have im : Subtype.val '' diskInterior E = Metric.ball (0:E) 1 := by
    ext y
    constructor
    · rintro ⟨w,hw,rfl⟩
      simpa [Metric.mem_ball,dist_zero_right] using (show ‖w.val‖ < 1 from hw)
    · intro hy
      have hl : ‖y‖ < 1 := by simpa using hy
      exact ⟨⟨y,hl.le⟩,hl,rfl⟩
  rw [im,closure_ball _ one_ne_zero]
  simpa using p.property

private theorem sectors (p : Ball E) (T : Set (diskInterior E))
    (ht : T ∈ comap Subtype.val (𝓝 p)) :
    ∃ V ∈ comap Subtype.val (𝓝 p), V ⊆ T ∧ IsPreconnected V := by
  obtain ⟨W,hW,hWT⟩ := mem_comap.mp ht
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp hW
  let V : Set (diskInterior E) := Subtype.val ⁻¹' Metric.ball p r
  refine ⟨V,preimage_mem_comap (Metric.ball_mem_nhds p hr), (preimage_mono hsub).trans hWT, ?_⟩
  let incl : diskInterior E → E := fun w => w.val.val
  have hind : IsInducing incl := (IsInducing.subtypeVal (t := {x : E | ‖x‖ ≤ 1})).comp
    (IsInducing.subtypeVal (t := diskInterior E))
  rw [← hind.isPreconnected_image]
  have im : incl '' V = Metric.ball p.val r ∩ Metric.ball (0:E) 1 := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨hx, by simpa [incl,Metric.mem_ball] using (show ‖x.val.val‖ < 1 from x.property)⟩
    · rintro ⟨hy,ho⟩
      have hl : ‖y‖ < 1 := by simpa using ho
      exact ⟨⟨⟨y,hl.le⟩,hl⟩,hy,rfl⟩
  rw [im]
  exact ((convex_ball p.val r).inter (convex_ball (0:E) 1)).isPreconnected

/-- A continuous lift on the interior extends uniquely to the whole disk
if its projection extends and the compact target has finite fibers. -/
theorem extend_projected {Z Y : Type*} [TopologicalSpace Z] [T2Space Z] [CompactSpace Z]
    [TopologicalSpace Y] [T2Space Y] (π : C(Z,Y)) (fin : ∀ y, (π ⁻¹' {y}).Finite)
    (v : C(diskInterior E,Z)) (b : C(Ball E,Y)) (hv : ∀ x, π (v x)=b x.val) :
    ∃ F : C(Ball E,Z), (∀ p : diskInterior E, F p.val=v p) ∧ ∀ p, π (F p)=b p := by
  let i : diskInterior E → Ball E := Subtype.val
  have hd : IsDenseInducing i := interior_dense.isDenseInducing_val
  have existsLim (p : Ball E) : ∃ z, Tendsto v (comap i (𝓝 p)) (𝓝 z) := by
    have := hd.comap_nhds_neBot p
    have hl : Tendsto (π ∘ v) (comap i (𝓝 p)) (𝓝 (b p)) := by
      rw [show (π ∘ v) = b ∘ i from funext hv]
      exact (b.continuous.tendsto p).comp tendsto_comap
    obtain ⟨z,_,hz⟩ := branch_limit _ v π π.continuous _ hl (fin _) fun U hU => by
      obtain ⟨V,hV,sub,conn⟩ := sectors p U hU
      exact ⟨V,hV,sub,conn.image v v.continuous.continuousOn⟩
    exact ⟨z,hz⟩
  let F : C(Ball E,Z) := ⟨hd.extend v,hd.continuous_extend existsLim⟩
  have eqn (x : diskInterior E) : F x.val=v x := hd.extend_eq v.continuous x
  refine ⟨F,eqn,?_⟩
  apply congrFun
  exact Continuous.ext_on interior_dense (π.continuous.comp F.continuous) b.continuous
    (fun p hp => (congrArg π (eqn ⟨p,hp⟩)).trans (hv ⟨p,hp⟩))

variable (P : Polygon E S)

/-- Projection of the open disk into the physical one-face surface. -/
def interiorMap (p : diskInterior E) : S.carrier := P.glue p.val

/-- The physical open face, distinct from its compactification by cut banks. -/
def face : Set S.carrier := range (interiorMap P)

omit [NormedSpace ℝ E] in
private theorem onlyInterior {x : diskInterior E} {p : Ball E}
    (h : interiorMap P x = P.glue p) : x.val = p := by
  by_contra ne
  exact x.property.ne (P.boundary _ _ h ne).1

omit [NormedSpace ℝ E] in
/-- The actual quotient projection is an open embedding on the disk interior. -/
theorem interior_openEmbedding : IsOpenEmbedding (interiorMap P) := by
  apply IsOpenEmbedding.of_continuous_injective_isOpenMap
  · exact P.glue.continuous.comp continuous_subtype_val
  · intro x y h
    exact Subtype.ext (onlyInterior P h)
  · intro t ht
    rw [← P.quotient.isOpen_preimage]
    have im : P.glue ⁻¹' (interiorMap P '' t) = Subtype.val '' t := by
      ext p
      exact ⟨fun ⟨x,hx,he⟩ => ⟨x,hx,onlyInterior P he⟩,fun ⟨x,hx,he⟩ => ⟨x,hx,congrArg P.glue he⟩⟩
    rw [im]
    apply IsOpen.isOpenMap_subtype_val _ _ ht
    exact isOpen_lt (continuous_norm.comp continuous_subtype_val) continuous_const

private def faceEquiv : diskInterior E ≃ₜ face P :=
  (interior_openEmbedding P).toIsEmbedding.toHomeomorph

private def interiorAction (f : S.carrier ≃ₜ S.carrier) (h : f '' face P = face P) :
    diskInterior E ≃ₜ diskInterior E :=
  (faceEquiv P).trans <| (f.image (face P)).trans <|
    (Homeomorph.setCongr h).trans (faceEquiv P).symm

omit [NormedSpace ℝ E] in
private theorem proj_interiorAction (f : S.carrier ≃ₜ S.carrier) (h) (x : diskInterior E) :
    P.glue (interiorAction P f h x).val = f (P.glue x.val) := by
  exact congrArg Subtype.val ((faceEquiv P).apply_symm_apply _)

variable [ProperSpace E]

private instance : CompactSpace (Ball E) := by
  change CompactSpace ↥{x : E | ‖x‖ ≤ 1}
  apply isCompact_iff_compactSpace.mp
  convert isCompact_closedBall (0 : E) 1 using 1
  ext
  simp

private theorem extend_action (fin : ∀ y, (P.glue ⁻¹' {y}).Finite)
    (f : S.carrier ≃ₜ S.carrier) (h : f '' face P = face P) :
    ∃ F : C(Ball E,Ball E), ∀ x : diskInterior E, F x.val = (interiorAction P f h x).val := by
  let j := interiorAction P f h
  let v : diskInterior E → Ball E := fun a => (j a).val
  have hv : Continuous v := continuous_subtype_val.comp j.continuous
  let i : diskInterior E → Ball E := Subtype.val
  have hd : IsDenseInducing i := interior_dense.isDenseInducing_val
  refine ⟨⟨hd.extend v,hd.continuous_extend ?_⟩, hd.extend_eq hv⟩
  intro p
  let l := comap i (𝓝 p)
  have : l.NeBot := hd.comap_nhds_neBot p
  have hl : Tendsto (P.glue ∘ v) l (𝓝 (f (P.glue p))) := by
    have he : P.glue ∘ v = (f ∘ P.glue) ∘ i := funext (proj_interiorAction P f h)
    rw [he]
    exact ((f.continuous.comp P.glue.continuous).tendsto p).comp tendsto_comap
  obtain ⟨c,_,hc⟩ := branch_limit l v P.glue P.glue.continuous _ hl (fin _) fun U hU => by
    obtain ⟨V,hV,sub,hc⟩ := sectors p U hU
    exact ⟨V,hV,sub,hc.image v hv.continuousOn⟩
  exact ⟨c,hc⟩


/-- Every face-preserving surface homeomorphism has a unique homeomorphic
lift to the closed disk. No assumption on what it does to individual banks
is needed. -/
theorem closed_lift (fin : ∀ y, (P.glue ⁻¹' {y}).Finite)
    (f : S.carrier ≃ₜ S.carrier) (h : f '' face P = face P) :
    ∃! F : Ball E ≃ₜ Ball E, ∀ p, P.glue (F p) = f (P.glue p) := by
  have h' : f.symm '' face P = face P := by
    calc
      _ = f.symm '' (f '' face P) := congrArg (f.symm '' ·) h.symm
      _ = _ := f.toEquiv.symm_image_image _
  obtain ⟨F,hF⟩ := extend_action P fin f h
  obtain ⟨G,hG⟩ := extend_action P fin f.symm h'
  have proj {a : S.carrier ≃ₜ S.carrier} {ha : a '' face P = face P}
      {H : C(Ball E,Ball E)} (he : ∀ x : diskInterior E, H x.val = (interiorAction P a ha x).val) :
      ∀ p, P.glue (H p) = a (P.glue p) := by
    apply congrFun
    exact Continuous.ext_on interior_dense (P.glue.continuous.comp H.continuous)
      (a.continuous.comp P.glue.continuous) fun p hp => (congrArg P.glue (he ⟨p,hp⟩)).trans
        (proj_interiorAction P a ha ⟨p,hp⟩)
  have eF := proj hF
  have eG := proj hG
  have recov (T : C(Ball E,Ball E)) (hc : ∀ p, P.glue (T p) = P.glue p) : ∀ p, T p = p := by
    apply congrFun
    exact Continuous.ext_on interior_dense T.continuous continuous_id fun p hp =>
      (onlyInterior P (x := ⟨p,hp⟩) (hc p).symm).symm
  let k : Ball E ≃ₜ Ball E := {
    toFun := F, invFun := G
    left_inv := recov (G.comp F) (fun p => (eG _).trans (by rw [eF,f.symm_apply_apply]))
    right_inv := recov (F.comp G) (fun p => (eF _).trans (by rw [eG,f.apply_symm_apply]))
    continuous_toFun := F.continuous, continuous_invFun := G.continuous }
  refine ⟨k,eF,?_⟩
  intro v hv
  apply Homeomorph.ext
  intro p
  apply k.symm.injective
  rw [k.symm_apply_apply]
  exact recov (G.comp (v : C(_, _))) (fun w => (eG _).trans ((congrArg f.symm (hv w)).trans (f.symm_apply_apply _))) p

#print axioms branch_limit
#print axioms closed_lift
end EmbeddedSurfaces.Geometry.Labels.PolygonLift
