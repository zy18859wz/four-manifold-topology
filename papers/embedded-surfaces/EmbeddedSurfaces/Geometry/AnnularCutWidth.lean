import EmbeddedSurfaces.Geometry.AnnularCutCover

/-! Path connectedness survives deleting a closed subannulus around a
nonseparating collared circle. A proper change of the height coordinate
maps the punctured surface onto the thick cut complement. -/
noncomputable section
open Function Set Topology ContinuousMap Filter
set_option backward.isDefEq.respectTransparency false
namespace EmbeddedSurfaces.Geometry.AnnularCut
variable {X : Type} [TopologicalSpace X] [T2Space X] (j : C(Rim.Annulus,X))
    (emb : IsOpenEmbedding j) (d : ℝ) (hd : 0 ≤ d)

private def stretch (t : ℝ) := if t<0 then min t (-d+t/2) else max t (d+t/2)
private theorem stretch_large {t : ℝ} (ht : 2*d ≤ |t|) : stretch d t=t := by
  by_cases h : t<0
  · rw [abs_of_neg h] at ht; simp [stretch,h,min_eq_left (by linarith : t≤ -d+t/2)]
  · rw [abs_of_nonneg (not_lt.mp h)] at ht; simp [stretch,h,max_eq_left (by linarith : d+t/2≤t)]
private theorem stretch_misses {t : ℝ} (ht : t≠0) : stretch d t ∉ Icc (-d) d := by
  rcases lt_or_gt_of_ne ht with h|h
  · exact fun m => (show stretch d t < -d by
      rw [stretch,if_pos h]; exact (min_le_right ..).trans_lt (by linarith)) |>.not_ge m.1
  · exact fun m => (show d < stretch d t by
      rw [stretch,if_neg h.not_gt]; exact (show d<d+t/2 by linarith).trans_le (le_max_right ..)) |>.not_ge m.2
include hd in
private theorem stretch_onto {t : ℝ} (ht : t ∉ Icc (-d) d) : ∃ u : ℝ,u≠0 ∧ stretch d u=t := by
  by_cases h : 2*d≤|t|
  · exact ⟨t,fun he => ht (he ▸ ⟨neg_nonpos.mpr hd,hd⟩),stretch_large d h⟩
  push_neg at h
  by_cases neg : t < -d
  · refine ⟨2*(t+d),by linarith,?_⟩
    rw [abs_of_neg (by linarith)] at h
    simp only [stretch,if_pos (show 2*(t+d)<0 by linarith)]
    rw [min_eq_right (by linarith)]; ring
  · have pos : d<t := lt_of_not_ge (fun e => ht ⟨not_lt.mp neg,e⟩)
    refine ⟨2*(t-d),by linarith,?_⟩
    rw [abs_of_pos (by linarith)] at h
    simp only [stretch,if_neg (show ¬2*(t-d)<0 by linarith)]
    rw [max_eq_right (by linarith)]; ring

private theorem stretch_cont {t : ℝ} (ht : t≠0) : ContinuousAt (stretch d) t := by
  rcases lt_or_gt_of_ne ht with neg|pos
  · exact (continuous_id.min ((continuous_const (y:=-d)).add (continuous_id.div_const 2))).continuousAt.congr_of_eventuallyEq
      (by filter_upwards [gt_mem_nhds neg] with v hv; simp [stretch,hv])
  · exact (continuous_id.max ((continuous_const (y:=d)).add (continuous_id.div_const 2))).continuousAt.congr_of_eventuallyEq
      (by filter_upwards [lt_mem_nhds pos] with v hv; simp [stretch,hv.not_gt])

private abbrev read := (emb.toOpenPartialHomeomorph j).symm
private def widened (x : ↥((range (core j))ᶜ)) : X := by
  classical
  exact if x.val∈range j then j ((read j emb x.val).1,stretch d (read j emb x.val).2) else x.val

private theorem widen_on {q : Rim.Annulus} (hx : j q ∉ range (core j)) :
    widened j emb d ⟨j q,hx⟩=j (q.1,stretch d q.2) := by
  simp only [widened,if_pos (mem_range_self q),read,emb.toOpenPartialHomeomorph_left_inv j]
private theorem widen_off {x : ↥((range (core j))ᶜ)} (hx : x.val ∉ removed j (2*d)) :
    widened j emb d x=x.val := by
  by_cases inside : x.val∈range j
  · obtain ⟨q,hq⟩ := inside
    have ht : 2*d ≤ |q.2| := le_of_not_gt (fun w => hx ⟨q,⟨mem_univ _,abs_le.mp w.le⟩,hq⟩)
    obtain ⟨v,hv⟩ := x; change j q=v at hq; subst v
    rw [widen_on,stretch_large d ht]
  · simp [widened,inside]

private theorem widen_cont : Continuous (widened j emb d) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  let cv : Continuous (fun y : ↥((range (core j))ᶜ) => y.val) := continuous_subtype_val
  by_cases h : x.val ∈ range j
  · let f := read j emb
    have hc : ContinuousAt (fun y : ↥((range (core j))ᶜ) => f y.val) x :=
      (f.continuousAt (by simpa [f,read] using h)).comp cv.continuousAt
    have rt : j (f x.val)=x.val := emb.toOpenPartialHomeomorph_right_inv j h
    have nz : (f x.val).2≠0 := by
      intro eqn
      exact x.property ⟨(f x.val).1,(congrArg j (show ((f x.val).1,(0:ℝ))=f x.val from Prod.ext rfl eqn.symm)).trans rt⟩
    have ht : ContinuousAt (fun y : ↥((range (core j))ᶜ) => stretch d (f y.val).2) x :=
      ContinuousAt.comp (f:=fun y : ↥((range (core j))ᶜ) => (f y.val).2) (stretch_cont d nz) hc.snd
    have hs : ContinuousAt (fun y : ↥((range (core j))ᶜ) => j ((f y.val).1,stretch d (f y.val).2)) x :=
      j.continuous.continuousAt.comp (hc.fst.prodMk ht)
    apply hs.congr_of_eventuallyEq
    filter_upwards [(emb.isOpen_range.preimage cv).mem_nhds (x:=x) h] with y hy
    change y.val ∈ range j at hy
    exact if_pos hy
  · have hx : x.val∉removed j (2*d) := fun ⟨q,_,e⟩ => h ⟨q,e⟩
    have closed : IsClosed (removed j (2*d)) := ((isCompact_univ.prod isCompact_Icc).image j.continuous).isClosed
    apply cv.continuousAt.congr_of_eventuallyEq
    filter_upwards [(closed.isOpen_compl.preimage cv).mem_nhds (x:=x) hx] with y hy
    exact widen_off j emb d hy

include emb hd in
/-- A nonseparating collared core has a connected cut complement at
every finite width in the same chart. -/
theorem thick_connected (connected : IsPathConnected (range (core j))ᶜ) :
    IsPathConnected (removed j d)ᶜ := by
  have lands (x : ↥((range (core j))ᶜ)) : widened j emb d x ∉ removed j d := by
    by_cases h : x.val ∈ range j
    · obtain ⟨q,hq⟩ := h
      obtain ⟨v,hv⟩ := x; change j q=v at hq; subst v
      have nz : q.2≠0 := fun eqn => hv ⟨q.1,congrArg j (show (q.1,(0:ℝ))=q from Prod.ext rfl eqn.symm)⟩
      rw [widen_on]
      rintro ⟨z,hz,e⟩
      have same : z.2=stretch d q.2 := congrArg Prod.snd (emb.injective e)
      exact stretch_misses d nz (same ▸ hz.2)
    · simp only [widened,if_neg h]
      exact fun ⟨q,_,e⟩ => h ⟨q,e⟩
  let f : C(↥((range (core j))ᶜ),↥((removed j d)ᶜ)) :=
    ⟨fun x => ⟨widened j emb d x,lands x⟩,(widen_cont j emb d).subtype_mk _⟩
  letI := isPathConnected_iff_pathConnectedSpace.mp connected
  apply isPathConnected_iff_pathConnectedSpace.mpr
  apply Surjective.pathConnectedSpace (f:=f) _ f.continuous
  rintro ⟨x,hx⟩
  by_cases h : x∈range j
  · obtain ⟨⟨z,t⟩,rfl⟩ := h
    obtain ⟨u,ne,eqn⟩ := stretch_onto d hd (show t∉Icc (-d) d from fun ht => hx ⟨_,⟨mem_univ _,ht⟩,rfl⟩)
    have miss : j (z,u) ∉ range (core j) := fun ⟨_,h⟩ => ne (congrArg Prod.snd (emb.injective h)).symm
    refine ⟨⟨_,miss⟩,Subtype.ext ?_⟩
    change widened j emb d ⟨_,miss⟩=_
    rw [widen_on,eqn]
  · have miss : x ∉ range (core j) := fun ⟨z,e⟩ => h ⟨_,e⟩
    refine ⟨⟨x,miss⟩,Subtype.ext ?_⟩
    exact widen_off j emb d (fun ⟨z,_,e⟩ => h ⟨z,e⟩)

end EmbeddedSurfaces.Geometry.AnnularCut
#print axioms EmbeddedSurfaces.Geometry.AnnularCut.thick_connected
