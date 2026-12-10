import IXSurfaceModelReversal
import CompactCutSurface

/-! Interior and frontier of the actual polygon page as a compact region
in the polynomial surface. Radial paths in the defining square recognize
the interior side and the two individual banks as nonseparating circles. -/
noncomputable section
open Set Function Topology ContinuousMap
open scoped unitInterval
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
namespace EmbeddedSurfaces.Geometry.SurfaceBanks.PageRegion
open Seed HeightBall ProductMarking PageBoundary SurfaceSlit.Reflection
local notation "G" r => (2*r+1)

private def horizon (g : ℕ) (t : I) (ht : t=0 ∨ t=1) : C(Page g,wall g) :=
  ⟨fun p=>⟨(p,t),Or.inl ht⟩,(continuous_id.prodMk continuous_const).subtype_mk _⟩
private def line (g : ℕ) (p : perimeter g) : C(I,wall g) :=
  ⟨fun t=>⟨(p.val,t),Or.inr p.property⟩,(continuous_const.prodMk continuous_id).subtype_mk _⟩
def roof (g : ℕ) : C(Page g,surface g) :=
  ((surfaceEquiv g).symm:C(_, _)).comp (horizon g 0 (Or.inl rfl))
theorem roof_embedding (g : ℕ) : IsEmbedding (roof g) := by
  have h : IsEmbedding (horizon g 0 (Or.inl rfl)) :=
    IsEmbedding.subtypeVal.of_comp_iff.mp (isEmbedding_prodMkLeft (0:I))
  exact (surfaceEquiv g).symm.isEmbedding.comp h

private theorem rim_closed (r : ℕ) : IsClosed (perimeter (G r)) := by
  let :=PerimeterArcs.page_t2 (G r)
  let : CompactSpace (perimeter (G r)) := (bankParam r).compactSpace
  simpa only [Subtype.range_coe] using (isCompact_range (continuous_subtype_val (p:=(·∈perimeter (G r))))).isClosed

theorem in_roof {g : ℕ} (p : surface g) : p∈range (roof g) ↔ ((surfaceEquiv g p).val.2=0) := by
  constructor
  · rintro ⟨q,rfl⟩; exact congrArg (fun v : wall g=>v.val.2) ((surfaceEquiv g).apply_symm_apply _)
  · intro h; refine ⟨((surfaceEquiv g p).val.1),?_⟩
    apply (surfaceEquiv g).injective
    change (surfaceEquiv g) ((surfaceEquiv g).symm _) = _
    rw [Homeomorph.apply_symm_apply]
    exact Subtype.ext (Prod.ext rfl h.symm)

private theorem outside {g : ℕ} (x : perimeter g) :
    roof g x.val ∈ closure (range (roof g))ᶜ := by
  let k : C(I,surface g) := ((surfaceEquiv g).symm:C(_,_)).comp (line g x)
  have near : (0:I)∈closure (Ioi (0:I)) := by rw [closure_Ioi' (a:=(0:I)) ⟨1,zero_lt_one⟩]; exact self_mem_Ici
  have small : k '' Ioi (0:I) ⊆ (range (roof g))ᶜ := by
    rintro _ ⟨t,ht,rfl⟩
    rw [mem_compl_iff,in_roof]
    change ((surfaceEquiv g ((surfaceEquiv g).symm _)).val.2)≠0
    rw [Homeomorph.apply_symm_apply]; exact ne_of_gt ht
  exact closure_mono small (mem_closure_image k.continuous.continuousAt near)

theorem interior_iff (r : ℕ) (x : Page (G r)) :
    roof (G r) x ∈ interior (range (roof (G r))) ↔ x∉perimeter (G r) := by
  constructor
  · intro ins h; exact (show roof (G r) x∉closure (range (roof (G r)))ᶜ by simpa only [closure_compl,mem_compl_iff,not_not] using ins) (outside ⟨x,h⟩)
  · intro h
    let s:=surfaceEquiv (G r)
    let U : Set (surface (G r)) := {p | (s p).val.1∉perimeter (G r) ∧ (s p).val.2≠1}
    have op : IsOpen U:=((rim_closed r).isOpen_compl.preimage (continuous_fst.comp (continuous_subtype_val.comp s.continuous))).inter
      (isClosed_singleton.isOpen_compl.preimage (continuous_snd.comp (continuous_subtype_val.comp s.continuous)))
    apply mem_interior.mpr
    refine ⟨U,?_,op,?_⟩
    · intro p hp; rw [in_roof]
      rcases (s p).property with (hz|ho)|rim
      · exact hz
      · exact (hp.2 ho).elim
      · exact (hp.1 rim).elim
    · change ((s (s.symm _)).val.1∉_) ∧ (s (s.symm _)).val.2≠1
      rw [s.apply_symm_apply]; exact ⟨h,zero_ne_one⟩

theorem frontier (r : ℕ) : frontier (range (roof (G r))) = roof (G r) '' perimeter (G r) := by
  have closedR: IsClosed (range (roof (G r))) := (isCompact_range (roof _).continuous).isClosed
  rw [closedR.frontier_eq]
  ext p; constructor
  · rintro ⟨⟨x,rfl⟩,out⟩; exact ⟨x,Classical.not_not.mp (out ∘ (interior_iff r x).mpr),rfl⟩
  · rintro ⟨x,h,rfl⟩; exact ⟨mem_range_self x,fun bad=>(interior_iff r x).mp bad h⟩

private def center (g : ℕ) : Page g:=Quotient.mk _ (⟨0,by simp⟩:Square)
private def scale (q : Square) (t : I) : Square:=⟨t.val • q.val,by
  rw [Metric.mem_closedBall, dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg t.property.1]
  have hq:=q.property; rw [Metric.mem_closedBall,dist_zero_right] at hq
  exact (mul_le_mul_of_nonneg_left hq t.property.1).trans (by simpa using t.property.2)⟩
private theorem scale_inner (q : Square) {t : I} (ht : t<1) : ‖(scale q t).val‖<1 := by
  change ‖t.val • q.val‖<1
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg t.property.1]
  have hq:=q.property; rw [Metric.mem_closedBall,dist_zero_right] at hq
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hq t.property.1) (by simpa using ht)
private def spoke (g : ℕ) (q : Square) : Path (center g) (Quotient.mk _ q : Page g) where
  toFun t := Quotient.mk _ (scale q t)
  continuous_toFun := continuous_quotient_mk'.comp ((continuous_subtype_val.smul continuous_const).subtype_mk _)
  source' := congrArg (Quotient.mk _) (Subtype.ext (zero_smul ℝ q.val))
  target' := congrArg (Quotient.mk _) (Subtype.ext (one_smul ℝ q.val))
private theorem inner_off {g : ℕ} {q : Square} (hq : ‖q.val‖<1) : (Quotient.mk _ q : Page g) ∉perimeter g := by
  rintro ⟨a,ea,na,_⟩
  rcases Quotient.exact ea with rfl|⟨i,b,t,_,h⟩
  · exact (ne_of_lt hq) na
  · have low := norm_snd_le (E:=ℝ) (F:=ℝ) q.val
    rw [h] at low
    change ‖(1:ℝ)‖ ≤ ‖(port i (!b) t).val‖ at low
    rw [←h,norm_one] at low; linarith

theorem dense_interior (r : ℕ) (x : Page (G r)) : roof (G r) x∈closure (interior (range (roof (G r)))) := by
  obtain ⟨q,rfl⟩:=Quotient.mk_surjective x
  let k : C(I,surface (G r)) := (roof (G r)).comp (spoke (G r) q).toContinuousMap
  have small : k '' Iio (1:I) ⊆ interior (range (roof (G r))) := by
    rintro _ ⟨t,ht,rfl⟩; exact (interior_iff r _).mpr (inner_off (scale_inner q ht))
  have near : (1:I)∈closure (Iio (1:I)) := by rw [closure_Iio' (a:=(1:I)) ⟨0,zero_lt_one⟩]; exact self_mem_Iic
  have final : k 1=roof (G r) (Quotient.mk _ q):=congrArg (roof (G r)) (spoke (G r) q).target
  exact final ▸ closure_mono small (mem_closure_image k.continuous.continuousAt near)

end EmbeddedSurfaces.Geometry.SurfaceBanks.PageRegion
#print axioms EmbeddedSurfaces.Geometry.SurfaceBanks.PageRegion.interior_iff
#print axioms EmbeddedSurfaces.Geometry.SurfaceBanks.PageRegion.frontier
#print axioms EmbeddedSurfaces.Geometry.SurfaceBanks.PageRegion.dense_interior
