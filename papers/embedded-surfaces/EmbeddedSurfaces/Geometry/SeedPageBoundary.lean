import EmbeddedSurfaces.Geometry.SeedMarkedProduct

/-! Location of the horizontal pages and a connecting vertical on the actual
boundary surface. The proof tracks interior points through the marked cube. -/
noncomputable section
open Set Topology Function
namespace EmbeddedSurfaces.Geometry.Seed.PageBoundary
open HeightBall ProductMarking

private theorem box_inner (g : ℕ) (z : ℂ) : z ∈ interior (CubeRows.box g) ↔
    |z.re| < 16*radius g ∧ |z.im| < 16 := by
  let e := Complex.equivRealProdCLM.toHomeomorph
  have boxeq : CubeRows.box g = e ⁻¹' (Icc (-(16*radius g)) (16*radius g) ×ˢ Icc (-16:ℝ) 16) := by
    ext v
    change (|v.re| ≤ _ ∧ |v.im| ≤ _) ↔ (_ ≤ v.re ∧ v.re ≤ _) ∧ (_ ≤ v.im ∧ v.im ≤ _)
    rw [abs_le,abs_le]
  rw [boxeq,←e.preimage_interior,interior_prod_eq,interior_Icc,interior_Icc]
  change ((_ < z.re ∧ z.re < _) ∧ _ < z.im ∧ z.im < _) ↔ _
  rw [abs_lt,abs_lt]

private theorem lift_inner_iff (g : ℕ) (F : ℂ ≃ₜ ℂ) (fixes : ∀ z ∉ CubeRows.box g, F z=z)
    (p : Cube) : ‖(CubeRows.lift g F fixes p).val‖ < 1 ↔ ‖p.val‖<1 := by
  have stable : F ⁻¹' CubeRows.box g = CubeRows.box g := by
    ext z
    change (F z ∈ CubeRows.box g) ↔ z ∈ CubeRows.box g
    constructor
    · intro h; by_contra hn; exact hn ((fixes z hn) ▸ h)
    · intro h; by_contra hn; exact hn ((F.injective (fixes (F z) hn)).symm ▸ h)
  have keep (z : ℂ) : F z ∈ interior (CubeRows.box g) ↔ z ∈ interior (CubeRows.box g) := by
    change z ∈ F ⁻¹' interior _ ↔ _
    rw [F.preimage_interior,stable]
  let q := CubeRows.lift g F fixes p
  have hr : 0<16*radius g := by linarith [radius_pos g]
  have bounds (v : Cube) : ‖v.val‖<1 ↔ (|v.val.1.1|<1 ∧ |v.val.1.2|<1) ∧ |v.val.2|<1 := by
    simp [Prod.norm_def,Real.norm_eq_abs,max_lt_iff]
  have rowBounds (v : Cube) : CubeRows.row g v ∈ interior (CubeRows.box g) ↔
      |v.val.1.1| < 1 ∧ |v.val.2| < 1 := by
    rw [box_inner]
    change |16*radius g*v.val.1.1| < 16*radius g ∧ |16*v.val.2|<16 ↔ _
    simp only [abs_mul,abs_of_pos (radius_pos g),abs_of_pos (by norm_num : (0:ℝ)<16)]
    constructor
    · rintro ⟨a,b⟩
      exact ⟨lt_of_mul_lt_mul_left (a.trans_eq (mul_one _).symm) hr.le,by linarith⟩
    · rintro ⟨a,b⟩
      exact ⟨(mul_lt_mul_of_pos_left a hr).trans_eq (mul_one _),by linarith⟩
  have rowh : CubeRows.row g q ∈ interior (CubeRows.box g) ↔ CubeRows.row g p ∈ interior (CubeRows.box g) := by
    rw [CubeRows.lift_row]; exact keep _
  rw [rowBounds,rowBounds] at rowh
  have Y : q.val.1.2=p.val.1.2 := CubeRows.lift_y g F fixes p
  change ‖q.val‖<1 ↔ ‖p.val‖<1
  rw [bounds,bounds,Y]
  tauto

set_option maxHeartbeats 1800000 in
private theorem matched_inner (g : ℕ) (F : ℂ ≃ₜ ℂ) (fixes : ∀ z ∉ CubeRows.box g, F z=z)
    (v : Cube) (h : ‖(CutBall.straighten g v).val‖<1) :
    ‖(matchedCube g F fixes v).1.val‖ < 1 ∧
      (matchedCube g F fixes v).2.val ∈ Ioo (0:ℝ) 1 := by
  let q := CubeRows.lift g F fixes (CutBall.straighten g v)
  let w := CubeRows.reheight 16 (by norm_num) q
  have small : ‖w.val‖ < 1 := (CubeRows.reheight_norm 16 (by norm_num) q).trans_lt ((lift_inner_iff g F fixes _).mpr h)
  simp only [Prod.norm_def,Real.norm_eq_abs,max_lt_iff] at small
  change max |w.val.1.1| |w.val.1.2| < 1 ∧ (0 < (w.val.2+1)/2 ∧ (w.val.2+1)/2 < 1)
  exact ⟨max_lt small.1.1 small.1.2,by have hz := abs_lt.mp small.2; constructor <;> linarith only [hz.1,hz.2]⟩

private abbrev Off (g : ℕ) (q : Square) := ∀ (i : Fin g) (b : Bool) (u : unitInterval), q ≠ port i b u
private theorem off_below (g : ℕ) {q : Square} (h : q.val.2<1) : Off g q :=
  fun _ _ _ he => h.ne (congrArg (fun x : Square => x.val.2) he)

private theorem single_eq {g : ℕ} (q r : Square) (hq : Off g q)
    (he : (Quotient.mk (pairing g) q) = Quotient.mk _ r) : q=r := by
  rcases Quotient.exact he with he|⟨i,b,t,h,_⟩
  · exact he
  · exact False.elim (hq i b t h)

private abbrev ModelInterior (g : ℕ) := ∀ (p : CutBall.model g),
  level g (CutBall.collapse g p).val < 0 →
  (∀ i : Fin g, (CutBall.collapse g p).val ∉ range (VerticalDisk.diskMap i)) →
  ‖(CutBall.aligned g p).val‖<1

private theorem body_inner {g : ℕ} (geo : ModelInterior g) (q : Square) (hq : Off g q)
    (t : unitInterval) (hs : level g ((actual g).symm (Quotient.mk _ q,t)).val < 0) :
    ‖q.val‖ < 1 ∧ t.val ∈ Ioo (0:ℝ) 1 := by
  let x := (actual g).symm (Quotient.mk _ q,t)
  have hh : actual g x = (Quotient.mk _ q,t) := (actual g).apply_symm_apply _
  have none (i : Fin g) : x.val ∉ range (VerticalDisk.diskMap i) := by
    rintro ⟨w,hw⟩
    have xe : x=⟨VerticalDisk.diskMap i w,VerticalDisk.in_body i w⟩ := Subtype.ext hw.symm
    have hp := (congrArg Prod.fst (hh.symm.trans ((congrArg (actual g) xe).trans (actual_disk i false w))))
    exact hq i false _ (single_eq _ _ hq hp)
  obtain ⟨p,e⟩ := (CutBall.quotientMap g).surjective x
  let v := CutBall.ball g p
  have hv : ‖(CutBall.straighten g v).val‖ < 1 := by
    change ‖(CutBall.aligned g ((CutBall.ball g).symm (CutBall.ball g p))).val‖<1
    rw [Homeomorph.symm_apply_apply]; exact geo p (e ▸ hs) (e ▸ none)
  have hg : CutBall.glue g v=x := by
    change CutBall.collapse g ((CutBall.ball g).symm (CutBall.ball g p))=x
    rw [Homeomorph.symm_apply_apply]; exact e
  have H : ‖(cutMarking g v).1.val‖<1 ∧ (cutMarking g v).2.val ∈ Ioo (0:ℝ) 1 := matched_inner _ _ _ _ hv
  have E := ((congrArg (actual g) hg).trans hh).symm.trans (descend_glue g _ _ cutMarking_disk v)
  have eqQ := single_eq _ _ hq (congrArg Prod.fst E)
  have eqT : t=(cutMarking g v).2 := congrArg Prod.snd E
  rw [eqQ,eqT]
  exact H

private theorem inner_dense : Dense {q : Square | ‖q.val‖ < 1} := by
  intro q
  rw [closure_subtype]
  change q.val ∈ closure _
  have img : Subtype.val '' {q : Square | ‖q.val‖ < 1} = Metric.ball 0 1 := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩; exact mem_ball_zero_iff.mpr hy
    · intro h; exact ⟨⟨x,Metric.ball_subset_closedBall h⟩,mem_ball_zero_iff.mp h,rfl⟩
  rw [img,closure_ball _ (by norm_num : (1:ℝ)≠0)]
  exact q.property

private theorem endpoint_of {g : ℕ} (geo : ModelInterior g) (q : Page g) (t : unitInterval)
    (ht : t=0 ∨ t=1) : ((actual g).symm (q,t)).val ∈ surface g := by
  obtain ⟨v,rfl⟩ := Quotient.mk_surjective q
  let f (u : Square) := level g ((actual g).symm (Quotient.mk _ u,t)).val
  have cf : Continuous f := (level_smooth g).continuous.comp (continuous_subtype_val.comp
    ((actual g).symm.continuous.comp (continuous_quotient_mk'.prodMk continuous_const)))
  have zero (u : Square) (hu : ‖u.val‖<1) : f u=0 := by
    apply le_antisymm ((actual g).symm (Quotient.mk _ u,t)).property
    by_contra! hs
    have yy := (le_abs_self u.val.2).trans_lt ((le_max_right _ _).trans_lt hu)
    have v := (body_inner geo u (off_below g yy) t hs).2
    rcases ht with rfl|rfl <;> simpa using v
  exact (Set.EqOn.closure (s := {u : Square | ‖u.val‖<1}) (fun u hu => zero u hu) cf continuous_const) (inner_dense v)

private def southSquare : Square := ⟨(0,-1),by simp [Metric.mem_closedBall,Prod.norm_def]⟩
/-- The south midpoint of the square descends to a point away from all ports. -/
def south (g : ℕ) : Page g := Quotient.mk _ southSquare

private theorem south_of {g : ℕ} (geo : ModelInterior g) (t : unitInterval) :
    ((actual g).symm (south g,t)).val ∈ surface g := by
  apply le_antisymm ((actual g).symm (south g,t)).property
  by_contra! hs
  have h := (body_inner geo southSquare (off_below g (by change (-1:ℝ)<1; norm_num)) t hs).1
  norm_num [southSquare,Prod.norm_def] at h

/-- Both entire horizontal pages lie in the actual polynomial surface. -/
theorem endpoint (g : ℕ) (q : Page g) (t : unitInterval) (ht : t=0 ∨ t=1) :
    ((actual g).symm (q,t)).val ∈ surface g := endpoint_of CutBall.aligned_interior q t ht

/-- The south vertical joins the two pages inside the actual boundary. -/
theorem south_mem (g : ℕ) (t : unitInterval) : ((actual g).symm (south g,t)).val ∈ surface g :=
  south_of CutBall.aligned_interior t

/-- Over any unpaired perimeter point, the whole interval fiber is on the boundary surface. -/
theorem edge_mem (g : ℕ) (q : Square) (hq : ‖q.val‖=1)
    (off : ∀ (i : Fin g) (b : Bool) (u : unitInterval), q ≠ port i b u) (t : unitInterval) :
    ((actual g).symm (Quotient.mk _ q,t)).val ∈ surface g := by
  apply le_antisymm ((actual g).symm (Quotient.mk _ q,t)).property
  by_contra! hs
  exact (body_inner CutBall.aligned_interior q off t hs).1.ne hq

private theorem cube_reflect (v : Cube) (h : ‖v.val.1‖ < 1)
    (ht : (v.val.2+1)/2 ∈ Ioo (0:ℝ) 1) : ‖v.val‖ < 1 :=
  max_lt h (abs_lt.mpr ⟨by linarith only [ht.1],by linarith only [ht.2]⟩)

set_option maxHeartbeats 1800000 in
private theorem matched_reflect (g : ℕ) (F : ℂ ≃ₜ ℂ) (fixes : ∀ z ∉ CubeRows.box g, F z=z)
    (v : Cube) (h : ‖(matchedCube g F fixes v).1.val‖ < 1)
    (ht : (matchedCube g F fixes v).2.val ∈ Ioo (0:ℝ) 1) :
    ‖(CutBall.straighten g v).val‖<1 := by
  let q := CubeRows.lift g F fixes (CutBall.straighten g v)
  let w := CubeRows.reheight 16 (by norm_num) q
  have small : ‖w.val‖ < 1 := cube_reflect w h ht
  exact (lift_inner_iff g F fixes _).mp ((CubeRows.reheight_norm 16 (by norm_num) q).symm.trans_lt small)

set_option maxHeartbeats 1800000 in
private theorem actual_inner (g : ℕ) (q : Square) (hq : ‖q.val‖<1) (t : unitInterval)
    (ht : t.val ∈ Ioo (0:ℝ) 1) : level g ((actual g).symm (Quotient.mk _ q,t)).val<0 := by
  let x := (actual g).symm (Quotient.mk _ q,t)
  obtain ⟨p,e⟩ := (CutBall.quotientMap g).surjective x
  let v := CutBall.ball g p
  have hg : CutBall.glue g v=x := by
    change CutBall.collapse g ((CutBall.ball g).symm (CutBall.ball g p))=x
    rw [Homeomorph.symm_apply_apply]; exact e
  have hh : actual g x = (Quotient.mk _ q,t) := (actual g).apply_symm_apply _
  have E := ((congrArg (actual g) hg).trans hh).symm.trans (descend_glue g _ _ cutMarking_disk v)
  have below : q.val.2<1 := (le_abs_self _).trans_lt ((le_max_right _ _).trans_lt hq)
  have eqQ : q=(cutMarking g v).1 := single_eq _ _ (off_below _ below) (congrArg Prod.fst E)
  have eqT : t=(cutMarking g v).2 := congrArg Prod.snd E
  rw [eqQ] at hq; rw [eqT] at ht
  have hv : ‖(CutBall.straighten g v).val‖ < 1 := matched_reflect _ _ _ _ hq ht
  change ‖(CutBall.aligned g ((CutBall.ball g).symm (CutBall.ball g p))).val‖<1 at hv
  rw [Homeomorph.symm_apply_apply] at hv
  change level g x.val<0
  rw [←e]
  exact CutBall.aligned_reflect_interior p hv

private theorem coord_bound (s : unitInterval) : |2*s.val-1|≤1 :=
  abs_le.mpr ⟨by linarith only [s.property.1],by linarith only [s.property.2]⟩

private theorem coord_end (s : unitInterval) : |2*s.val-1|=1 ↔ s=0 ∨ s=1 := by
  constructor
  · intro h
    rcases (abs_eq (by norm_num : (0:ℝ)≤1)).mp h with a|a
    · exact Or.inr (Subtype.ext (by change s.val=1; linarith only [a]))
    · exact Or.inl (Subtype.ext (by change s.val=0; linarith only [a]))
  · rintro (rfl|rfl) <;> norm_num

private theorem disk_rim (w : closedDisk) : w.val ∈ boundaryCircle ↔
    ((diskParameter w).1=0 ∨ (diskParameter w).1=1) ∨ ((diskParameter w).2=0 ∨ (diskParameter w).2=1) := by
  let z : ℂ := ⟨w.val.1,w.val.2⟩
  have radius : w.val ∈ boundaryCircle ↔ ‖z‖=1 := by
    have hz : ‖z‖^2 = w.val.1^2+w.val.2^2 := by rw [Complex.sq_norm]; change w.val.1*w.val.1+w.val.2*w.val.2=_; ring
    change w.val.1^2+w.val.2^2=1 ↔ _
    rw [←hz]
    constructor <;> intro h <;> nlinarith only [h,norm_nonneg z]
  rw [radius,← FaceSquare.parameter_radius w,←coord_end,←coord_end]
  let s := (FaceSquare.parameter w).1
  let t := (FaceSquare.parameter w).2
  change max |2*s.val-1| |2*t.val-1|=1 ↔ |2*(1-s.val)-1|=1 ∨ |2*t.val-1|=1
  rw [show 2*(1-s.val)-1= -(2*s.val-1) by ring,abs_neg]
  have a := coord_bound s; have b := coord_bound t
  rcases le_total |2*s.val-1| |2*t.val-1| with h|h
  · rw [max_eq_right h]; constructor
    · exact Or.inr
    · rintro (e|e)
      · linarith only [h,b,e]
      · exact e
  · rw [max_eq_left h]; constructor
    · exact Or.inl
    · rintro (e|e)
      · exact e
      · linarith only [h,a,e]

/-- On a paired interval of the polygon the boundary of the physical body
is precisely the perimeter of the parametrized compressing disk. -/
theorem port_iff {g : ℕ} (i : Fin g) (b : Bool) (s t : unitInterval) :
    ((actual g).symm (Quotient.mk _ (port i b s),t)).val ∈ surface g ↔
      (s=0 ∨ s=1) ∨ (t=0 ∨ t=1) := by
  let w := diskParameter.symm (s,t)
  have hw : diskParameter w=(s,t) := diskParameter.apply_symm_apply _
  have P := actual_disk i b w
  rw [hw] at P
  rw [←P,Homeomorph.symm_apply_apply,VerticalDisk.meets_surface_iff,disk_rim,hw]

/-- Exact boundary locus in the marked page product, including the port endpoints. -/
theorem surface_iff (g : ℕ) (q : Square) (t : unitInterval) :
    ((actual g).symm (Quotient.mk _ q,t)).val ∈ surface g ↔
      (t=0 ∨ t=1) ∨ (‖q.val‖=1 ∧ ∀ (i : Fin g) (b : Bool) (u : unitInterval),
        q=port i b u → u=0 ∨ u=1) := by
  by_cases ht : t=0 ∨ t=1
  · exact iff_of_true (endpoint g _ t ht) (Or.inl ht)
  have ti : t.val ∈ Ioo (0:ℝ) 1 := ⟨lt_of_le_of_ne t.property.1 (fun e => ht (Or.inl (Subtype.ext e.symm))),
    lt_of_le_of_ne t.property.2 (fun e => ht (Or.inr (Subtype.ext e)))⟩
  rw [or_iff_right ht]
  constructor
  · intro h
    constructor
    · apply (mem_closedBall_zero_iff.mp q.property).eq_of_not_lt
      intro inner
      exact (actual_inner g q inner t ti).ne h
    · rintro i b u rfl
      exact ((port_iff i b u t).mp h).resolve_right ht
  · rintro ⟨norm,perimeter⟩
    by_cases off : Off g q
    · exact edge_mem g q norm off t
    · unfold Off at off; push_neg at off
      obtain ⟨i,b,s,he⟩ := off
      exact he ▸ (port_iff i b s t).mpr (Or.inl (perimeter i b s he))

end EmbeddedSurfaces.Geometry.Seed.PageBoundary
#print axioms EmbeddedSurfaces.Geometry.Seed.PageBoundary.endpoint
#print axioms EmbeddedSurfaces.Geometry.Seed.PageBoundary.south_mem

#print axioms EmbeddedSurfaces.Geometry.Seed.PageBoundary.edge_mem

#print axioms EmbeddedSurfaces.Geometry.Seed.PageBoundary.surface_iff
#print axioms EmbeddedSurfaces.Geometry.Seed.PageBoundary.port_iff
