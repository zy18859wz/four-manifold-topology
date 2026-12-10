import ChainVIISlitDisk
import ChainVIIPolygonKernel
import EmbeddedSurfaces.Surface.FillOrdered

/-! The one-face chain on the polynomial genus-g surface admits a finite-fiber
closed polygon presentation. The squared transverse coordinate extends across
the slit, and compactness gives the unique continuous choice of banks. -/
noncomputable section
open Set Function Topology
namespace EmbeddedSurfaces.Geometry.Seed.FillChain.ClosedPolygon
open Labels Labels.PolygonLift LabelDisk ClosedSlit Column

private instance : CompactSpace Disk := by
  change CompactSpace ↥{x : ℂ | ‖x‖ ≤ 1}
  apply isCompact_iff_compactSpace.mp
  convert isCompact_closedBall (0 : ℂ) 1 using 1
  ext; simp

private def shadow (M : Set Space) : C(M,Plane) :=
  ⟨fun p => (p.val.1,p.val.2.1^2),by fun_prop⟩

private theorem from_square {x y : ℝ} (eqn : x^2=y^2) (sgn : 0 ≤ x ↔ 0 ≤ y) : x=y := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp eqn with e|e
  · exact e
  · by_cases hx : 0≤x <;> first | linarith [sgn.mp hx] | linarith [mt sgn.mpr hx]

private theorem shadow_finite {M : Set Space} (roof : Plane → ℝ)
    (h : ∀ p : M, p.val.2.2^2=roof (p.val.1,p.val.2.1)) (y : Plane) :
    ((shadow M) ⁻¹' {y}).Finite := by
  classical
  let test (p : ↥(shadow M ⁻¹' {y})) := (decide (0 ≤ p.val.val.2.1),decide (0 ≤ p.val.val.2.2))
  apply Finite.of_injective test
  rintro ⟨p,hp⟩ ⟨q,hq⟩ e
  have eqn := (show shadow M p = y from hp).trans (show shadow M q = y from hq).symm
  have ex : p.val.1 = q.val.1 := congrArg (fun v : Plane => v.1) eqn
  have ey := from_square (show p.val.2.1^2=q.val.2.1^2 from congrArg Prod.snd eqn)
    (by simpa [test] using congrArg Prod.fst e)
  have ez := from_square (show p.val.2.2^2=q.val.2.2^2 by rw [h,h,ex,ey])
    (by simpa [test] using congrArg Prod.snd e)
  exact Subtype.ext (Subtype.ext (Prod.ext ex (Prod.ext ey ez)))

private def stretch (g : ℕ) (xy : Plane) : Plane :=
  (xy.1,xy.2*scale g xy.1^2+floor g xy.1)

private theorem stretch_inj (g : ℕ) : Injective (stretch g) := by
  rintro ⟨x,a⟩ ⟨y,b⟩ eqn
  have ex : x=y := congrArg Prod.fst eqn
  subst y
  have e : a*scale g x^2+floor g x=b*scale g x^2+floor g x := congrArg Prod.snd eqn
  exact Prod.ext rfl (mul_right_cancel₀ (pow_ne_zero _ (scale_pos ..).ne') (add_right_cancel e))

private def footprint (g : ℕ) : C(Disk,Plane) :=
  ⟨stretch g ∘ (shadow _) ∘ folded g,by
    have hs : Continuous (stretch g) := continuous_fst.prodMk
      ((continuous_snd.mul (((scale_cont g).comp continuous_fst).pow 2)).add ((floor_cont g).comp continuous_fst))
    exact hs.comp ((shadow _).continuous.comp (folded_cont g))⟩

private theorem footprint_finite (g : ℕ) (v : Plane) : (footprint g ⁻¹' {v}).Finite := by
  have sf (y) : ((shadow (sphere (radius g))) ⁻¹' {y}).Finite :=
    shadow_finite (fun q => (radius g)^2-q.1^2-q.2^2) (fun p => by
      have h := p.property; change _^2+_^2+_^2=(radius g)^2 at h; dsimp; linarith) y
  have q := (finite_singleton v).preimage (stretch_inj g).injOn
  exact (q.preimage' (fun y _ => sf y)).preimage' (fun y _ => folded_finite g y)

private def slitMap (g : ℕ) (u : diskInterior ℂ) : roundSlit g :=
  ⟨(folded g u.val).val,(folded g u.val).property,(folded_face g _).mp u.property⟩

private theorem slit_bij (g : ℕ) : Bijective (slitMap g) := by
  constructor
  · intro x y h
    exact Subtype.ext (folded_interior_unique g x.property (Subtype.ext (congrArg (fun u : roundSlit g => u.val) h)))
  · rintro ⟨w,h₁,h₂⟩
    obtain ⟨p,hp⟩ := folded_surj g ⟨w,h₁⟩
    have h : ‖p.val‖<1 := (folded_face g p).mpr (hp ▸ h₂)
    exact ⟨⟨p,h⟩,Subtype.ext (congrArg (fun u : sphere (radius g) => u.val) hp)⟩

private def physical {g : ℕ} (hg : 0<g) : C(diskInterior ℂ,surface g) :=
  ⟨fun p => ((Straighten.equivalence hg).symm (slitMap g p)).val,by
    apply continuous_subtype_val.comp
    apply (Straighten.equivalence hg).symm.continuous.comp
    exact (continuous_subtype_val.comp ((folded_cont g).comp continuous_subtype_val)).subtype_mk _⟩

private theorem physical_shadow {g : ℕ} (hg : 0<g) (p : diskInterior ℂ) :
    shadow (surface g) (physical hg p)=footprint g p.val := by
  let x := (folded g p.val).val.1
  let y := (folded g p.val).val.2.1
  change (x,signed y ((y*scale g x)^2+floor g x)^2)=(x,y^2*scale g x^2+floor g x)
  rw [signed_sq (add_nonneg (sq_nonneg _) (floor_nonneg ..)),mul_pow]

private theorem physical_bij {g : ℕ} (hg : 0<g) :
    Injective (physical hg) ∧ range (physical hg) = complement g := by
  refine ⟨Subtype.val_injective.comp ((Straighten.equivalence hg).symm.injective.comp (slit_bij g).injective),?_⟩
  ext y
  constructor
  · rintro ⟨x,rfl⟩; exact ((Straighten.equivalence hg).symm (slitMap g x)).property
  · intro hy
    obtain ⟨x,hx⟩ := (slit_bij g).surjective ((Straighten.equivalence hg) ⟨y,hy⟩)
    exact ⟨x,congrArg Subtype.val ((congrArg (Straighten.equivalence hg).symm hx).trans
      ((Straighten.equivalence hg).symm_apply_apply _))⟩

private theorem cleanFootprint {g : ℕ} (hg : 0<g) (p : Disk) (y : complement g)
    (eqn : shadow (surface g) y.val = footprint g p) : ‖p.val‖<1 := by
  let x := (folded g p).val.1
  let b := (folded g p).val.2.1
  have ex : y.val.val.1=x := congrArg (fun v : Plane => v.1) eqn
  have ey : y.val.val.2.1^2=b^2*scale g x^2+floor g x := congrArg Prod.snd eqn
  obtain ⟨holes,side⟩ := (coordinates hg y.val).mp y.property
  apply (folded_face g p).mpr
  change x<2 ∨ b≠0
  by_contra! h
  rw [h.2,zero_pow (by decide : 2≠0),zero_mul,zero_add] at ey
  have ny := side.resolve_left (by simpa [ex] using not_lt.mpr h.1)
  have lt : floor g x<y.val.val.2.1^2 := floor_lt.mpr ⟨sq_pos_of_ne_zero ny,fun i => by
    have hi := holes i
    change 0<(y.val.val.1-center i)^2+y.val.val.2.1^2-1 at hi
    rw [ex] at hi; linarith⟩
  linarith

/-- A compact polygon for the actual labelled chain. Its open face is the
precise complement of the 2g curves and every cut-bank fiber is finite. -/
theorem presentation {g : ℕ} (hg : 0<g) (o : Orientation 2 (surface g)) :
    ∃ P : Polygon ℂ (orientedSurface g o), face P = complement g ∧ ∀ y, (P.glue ⁻¹' {y}).Finite := by
  have finiteShadow (v) : (shadow (surface g) ⁻¹' {v}).Finite :=
    shadow_finite (profile g) (fun p => sub_eq_zero.mp p.property) v
  obtain ⟨F,eqn,proj⟩ := extend_projected (shadow (surface g)) finiteShadow (physical hg)
    (footprint g) (physical_shadow hg)
  have cf : ∀ p, F p ∈ complement g ↔ ‖p.val‖<1 := by
    intro p
    refine ⟨fun hy => cleanFootprint hg p ⟨_,hy⟩ (proj p),fun h => ?_⟩
    rw [eqn ⟨p,h⟩,← (physical_bij hg).2]
    exact mem_range_self _
  have im : range (fun p : diskInterior ℂ => F p.val) = complement g := by
    simpa only [funext eqn] using (physical_bij hg).2
  have surj : Surjective F := by
    intro y
    have sub : complement g ⊆ range F := by rw [← im]; rintro _ ⟨p,rfl⟩; exact mem_range_self _
    exact closure_minimal sub (isCompact_range F.continuous).isClosed (dense hg y)
  have onlyInterior (p q : Disk) (h : F p=F q) (hp : ‖p.val‖<1) : p=q := by
    have hq : ‖q.val‖<1 := (cf q).mp (h ▸ (cf p).mpr hp)
    exact congrArg Subtype.val ((physical_bij hg).1 ((eqn ⟨p,hp⟩).symm.trans (h.trans (eqn ⟨q,hq⟩))))
  let P : Polygon ℂ (orientedSurface g o) :=
    { glue := F, quotient := F.continuous.isClosedMap.isQuotientMap F.continuous surj
      boundary := fun p q h ne => ⟨eq_of_le_of_not_lt p.property (fun hp => ne (onlyInterior _ _ h hp)),
        eq_of_le_of_not_lt q.property (fun hq => ne.symm (onlyInterior _ _ h.symm hq))⟩ }
  refine ⟨P,im,fun y => (footprint_finite g (shadow _ y)).subset ?_⟩
  intro p hp
  exact (proj p).symm.trans (congrArg (shadow _) (show F p=y from hp))

private def roundRim : MarkedCircle.C₁ ≃ₜ rim ℂ :=
  (AddCircle.homeomorphCircle one_ne_zero).trans
    { toFun := fun z => ⟨⟨z.val,z.norm_coe.le⟩,z.norm_coe⟩
      invFun := fun p => ⟨p.val.val,mem_sphere_zero_iff_norm.mpr p.property⟩
      left_inv := fun _ => rfl, right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
      continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }

/-- Finiteness in the actual oriented mapping class group, with pointwise
graph fixation by a simultaneous representative. -/
theorem finite_pointwise_chain {g : ℕ} (hg : 0<g) (o : Orientation 2 (surface g)) :
    {q : MappingClass (orientedSurface g o) |
      ∃ f : positive (orientedSurface g o), QuotientGroup.mk f=q ∧
        ∀ y ∉ complement g, f.val y=y}.Finite := by
  obtain ⟨P,faceEq,finite⟩ := presentation hg o
  apply (finite_graphPointwise P finite roundRim).subset
  rintro q ⟨f,eqn,h⟩
  exact ⟨f,eqn,fun y hy => h y (faceEq ▸ hy)⟩

#print axioms presentation
#print axioms finite_pointwise_chain
end EmbeddedSurfaces.Geometry.Seed.FillChain.ClosedPolygon
