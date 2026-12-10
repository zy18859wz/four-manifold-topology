import EmbeddedSurfaces.Surface.LabelDisk
import EmbeddedSurfaces.Surface.LabelRecovery
import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance

/-! Pass a boundary-relative disk isotopy through an actual polygon
identification and into the oriented mapping class group. -/
noncomputable section
namespace EmbeddedSurfaces.Geometry.Labels
open LabelDisk Topology CategoryTheory
open scoped unitInterval
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {S : ClosedOriented 2}

/-- A surface obtained by gluing boundary points of a disk. The quotient
parameter map is injective away from all pairs of boundary points. -/
structure Polygon (E : Type) [NormedAddCommGroup E] (S : ClosedOriented 2) where
  glue : C(Ball E,S.carrier)
  quotient : IsQuotientMap glue
  boundary : ∀ x y, glue x = glue y → x ≠ y → ‖x.val‖ = 1 ∧ ‖y.val‖ = 1

variable (P : Polygon E S)

private def descend (f : Ball E ≃ₜ Ball E) (hf : BoundaryFixed f) : C(S.carrier,S.carrier) :=
  P.quotient.lift (P.glue.comp (f : C(Ball E,Ball E))) (by
    intro x y h
    by_cases hxy : x=y
    · rw [hxy]
    · obtain ⟨hx,hy⟩ := P.boundary x y h hxy
      simpa [hf x hx,hf y hy] using h)

omit [NormedSpace ℝ E] in
private theorem descend_glue (f : Ball E ≃ₜ Ball E) (hf : BoundaryFixed f) (x : Ball E) :
    descend P f hf (P.glue x) = P.glue (f x) := by
  have h : (descend P f hf).comp P.glue = P.glue.comp (f : C(Ball E,Ball E)) := by
    unfold descend
    apply IsQuotientMap.lift_comp
  exact DFunLike.congr_fun h x

private def descendHomeo (f : Ball E ≃ₜ Ball E) (hf : BoundaryFixed f) : S.carrier ≃ₜ S.carrier :=
  { toFun := descend P f hf
    invFun := descend P f.symm (boundary_symm f hf)
    left_inv := by
      intro x
      obtain ⟨y,rfl⟩ := P.quotient.surjective x
      rw [descend_glue,descend_glue,f.symm_apply_apply]
    right_inv := by
      intro x
      obtain ⟨y,rfl⟩ := P.quotient.surjective x
      rw [descend_glue,descend_glue,f.apply_symm_apply]
    continuous_toFun := (descend P f hf).continuous
    continuous_invFun := (descend P f.symm (boundary_symm f hf)).continuous }

/-- The complete descended isotopy has jointly continuous inverses. -/
private def descendFamily (a : Family (⊤ : Subgroup (Ball E ≃ₜ Ball E)))
    (fixed : ∀ t, BoundaryFixed (a.atTime t).val) : Family (⊤ : Subgroup (S.carrier ≃ₜ S.carrier)) where
  atTime t := ⟨descendHomeo P _ (fixed t),Subgroup.mem_top _⟩
  forward := by
    apply P.quotient.continuous_lift_prod_right
    change Continuous fun z : I × Ball E => descend P _ (fixed z.1) (P.glue z.2)
    simp only [descend_glue]
    exact P.glue.continuous.comp a.forward
  backward := by
    apply P.quotient.continuous_lift_prod_right
    change Continuous fun z : I × Ball E => descend P _ (boundary_symm _ (fixed z.1)) (P.glue z.2)
    simp only [descend_glue]
    exact P.glue.continuous.comp a.backward

/-- Every time slice of an isotopy from the identity preserves the
integral fundamental class, by singular homology homotopy invariance. -/
theorem preserves_slice (a : Family (⊤ : Subgroup (S.carrier ≃ₜ S.carrier)))
    (h0 : (a.atTime 0).val = 1) (t : I) : Preserves (X := S) (Y := S) (a.atTime t).val := by
  let F : TopCat.of S.carrier ⟶ TopCat.of S.carrier := TopCat.ofHom ((a.atTime t).val : C(_, _))
  let H : TopCat.Homotopy (𝟙 (TopCat.of S.carrier)) F :=
    { toFun := fun z => (a.atTime (z.1*t)).val z.2
      continuous_toFun := a.forward.comp ((continuous_fst.mul continuous_const).prodMk continuous_snd)
      map_zero_left := by intro x; simp [h0]
      map_one_left := by intro x; simp [F] }
  have e : (integralHomology 2).map (𝟙 (TopCat.of S.carrier)) = (integralHomology 2).map F :=
    H.congr_homologyMap_singularChainComplexFunctor (ModuleCat.of ℤ ℤ) 2
  unfold Preserves
  change (integralHomology 2).map F _ = _
  rw [← e,(integralHomology 2).map_id]
  rfl

/-- If a positive representative lifts to its polygon cut as a disk
homeomorphism fixing the full boundary, its actual mapping class is trivial. -/
theorem trivial_of_disk_lift (f : positive S) (k : Ball E ≃ₜ Ball E) (hk : BoundaryFixed k)
    (lift : ∀ x, f.val (P.glue x) = P.glue (k x)) :
    (QuotientGroup.mk f : MappingClass S) = 1 := by
  obtain ⟨a,h0,h1,hb⟩ := alexander k hk
  let b := descendFamily P a hb
  have he (t : I) (x : Ball E) : (b.atTime t).val (P.glue x) = P.glue ((a.atTime t).val x) :=
    descend_glue P _ (hb t) x
  have b0 : (b.atTime 0).val = 1 := by
    apply Homeomorph.ext
    intro x
    obtain ⟨y,rfl⟩ := P.quotient.surjective x
    rw [he,h0]
    rfl
  have b1 : (b.atTime 1).val = f.val := by
    apply Homeomorph.ext
    intro x
    obtain ⟨y,rfl⟩ := P.quotient.surjective x
    rw [he,h1,lift]
  apply (QuotientGroup.eq_one_iff f).mpr
  let positivePath : Family (positive S) :=
    { atTime := fun t => ⟨_,preserves_slice b b0 t⟩
      forward := b.forward
      backward := b.backward }
  exact ⟨positivePath,Subtype.ext b0,Subtype.ext b1⟩

/-- A mapping class represented on a cut polygon with the indicated
boundary values. This specifies only the boundary action of the disk lift. -/
def RealizesBoundary (q : MappingClass S) (b : Ball E → Ball E) : Prop :=
  ∃ (f : positive S) (k : Ball E ≃ₜ Ball E),
    (QuotientGroup.mk f : MappingClass S) = q ∧
    (∀ x, f.val (P.glue x) = P.glue (k x)) ∧ (∀ x : Ball E, ‖x.val‖=1 → k x = b x)

/-- Two straightened surface representatives with the same values on the
boundary of the cut disk represent the same mapping class. -/
theorem class_determined_on_polygon_boundary {q r : MappingClass S} {b : Ball E → Ball E}
    (hq : RealizesBoundary P q b) (hr : RealizesBoundary P r b) : q = r := by
  obtain ⟨f,k,rfl,hf,hk⟩ := hq
  obtain ⟨g,l,rfl,hg,hl⟩ := hr
  let e : Ball E ≃ₜ Ball E := k.trans l.symm
  have eb : BoundaryFixed e := by
    intro x hx
    change l.symm (k x) = x
    exact (l.symm_apply_eq).mpr ((hk x hx).trans (hl x hx).symm)
  have he := trivial_of_disk_lift P (g⁻¹*f) e eb (by
    intro x
    apply g.val.injective
    change g.val (g.val.symm (f.val (P.glue x))) = _
    rw [g.val.apply_symm_apply,hf,hg]
    change P.glue (k x) = P.glue (l (l.symm (k x)))
    rw [l.apply_symm_apply])
  change (QuotientGroup.mk' _) (g⁻¹*f) = 1 at he
  rw [map_mul,map_inv,inv_mul_eq_one] at he
  exact he.symm

/-- Finite combinatorial boundary data bound the stabilizer in the actual
mapping class group whenever each of its elements can be straightened to
one of the listed boundary actions. -/
theorem finite_stabilizer_of_polygon {ι : Type*} [Finite ι] (D : List (CurveClass S))
    (boundaryAction : ι → Ball E → Ball E)
    (straighten : ∀ q ∈ stabilizer S D, ∃ i, RealizesBoundary P q (boundaryAction i)) :
    (stabilizer S D : Set (MappingClass S)).Finite := by
  classical
  let index (q : stabilizer S D) := (straighten q.val q.property).choose
  have inj : Function.Injective index := by
    intro q r he
    have hq := (straighten q.val q.property).choose_spec
    have hr := (straighten r.val r.property).choose_spec
    change RealizesBoundary P q.val (boundaryAction (index q)) at hq
    rw [he] at hq
    exact Subtype.ext (class_determined_on_polygon_boundary P hq hr)
  exact Finite.of_injective index inj

/-- The finite initial stabilizer in the test theorem follows from finitely
many boundary actions after simultaneous straightening on the actual polygon. -/
theorem tests_of_polygon {Y : ClosedOriented 4} (F : SurfaceIn Y) (p : F.surface.carrier)
    (P : Polygon E F.surface) (start : List (CurveClass F.surface)) (c : CurveClass F.surface)
    (distinct : (start ++ [c]).Nodup) (successive : (start ++ [c]).IsChain (MeetOnce F.surface))
    (nonsep : ∀ d ∈ start ++ [c], Nonseparating F.surface d)
    {ι : Type*} [Finite ι] (b : ι → Ball E → Ball E)
    (straighten : ∀ q ∈ stabilizer F.surface (start ++ [c]), ∃ i, RealizesBoundary P q (b i))
    (detect : DualDetection F.surface) (simple : SimpleIsotopy F.surface) :
    ∃ (D : List (BasedCurve F.surface p)) (tail : List (CurveClass F.surface)),
      let classes := D.map fun d => d.cls
      classes = start ++ [c] ++ tail ∧ classes.Nodup ∧ classes.IsChain (MeetOnce F.surface) ∧
      (∀ d ∈ classes, Nonseparating F.surface d) ∧ stabilizer F.surface classes = ⊥ ∧
      ((∀ h ∈ compatible F, ∃ δ : OAI.AlgebraicTopology.VanKampen.Arrow p (h.2.val p), ∀ d ∈ D, ∃ g,
        Based.equivalence h.2.val δ d.element = MulAut.conj g d.element ∨
        Based.equivalence h.2.val δ d.element = MulAut.conj g d.element⁻¹) →
      topExtendable F = ⊥ ∧ smoothExtendable F = ⊥) :=
  finite_rigidity_tests F p start c distinct successive nonsep
    (finite_stabilizer_of_polygon P _ b straighten) detect simple

end EmbeddedSurfaces.Geometry.Labels
