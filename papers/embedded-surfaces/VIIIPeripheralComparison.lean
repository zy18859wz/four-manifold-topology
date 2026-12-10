import VIIISolidTorusLevels

/-! Detect peripheral injectivity on every embedded solid torus from a
single representative. The only openness input is ordinary invariance of
domain on the open solid torus. -/
noncomputable section
open Function Set Topology CategoryTheory ContinuousMap OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace EmbeddedSurfaces.Geometry.Rim.OrientedCap.TorusLevels
open RimIncidence RoofStep

variable {K : ClassicalKnot} (E D : Tube K)

private def track : C(Torus × unitInterval,StandardSphere 3) :=
  ⟨fun w=>E.map (w.1.1,Tube.point w.2 w.1.2),E.map.continuous.comp
    ((continuous_fst.comp continuous_fst).prodMk
      (Tube.continuous_point.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst))))⟩

private theorem small (inv : InteriorOpenness) : ∃ r : unitInterval, 0<r.val ∧
    ∀ x : Torus, track E (x,r) ∈ range D.map := by
  obtain ⟨U,op,core,inside⟩:=D.open_core inv
  have at0 : (univ : Set Torus) ×ˢ ({0} : Set unitInterval) ⊆ track E ⁻¹' U := by
    rintro ⟨x,t⟩ ⟨_,ht⟩
    obtain rfl : t=0:=ht
    apply core
    rw [←E.core]
    refine ⟨x.1,?_⟩
    change E.map _ = E.map (x.1,Tube.point 0 x.2)
    rw [Tube.point_zero]
  obtain ⟨V,W,_,wo,v,w,inc⟩:=generalized_tube_lemma isCompact_univ isCompact_singleton
    (op.preimage (track E).continuous) at0
  obtain ⟨δ,dpos,ball⟩:=Metric.isOpen_iff.mp wo 0 (w (mem_singleton _))
  let r : unitInterval:=⟨min 1 (δ/2),le_min zero_le_one (by positivity),min_le_left ..⟩
  refine ⟨r,lt_min one_pos (by positivity),fun x=>inside (inc ⟨v (mem_univ x),ball ?_⟩)⟩
  change |r.val-0|<δ
  rw [sub_zero,abs_of_nonneg r.2.1]
  exact (min_le_right 1 (δ/2)).trans_lt (half_lt_self dpos)

private def coordinates (f : C(Torus,OpenComplement K.val)) (h : ∀x,(f x).val∈range D.map) :
    C(Torus,Solid) :=
  (D.embedded.toHomeomorph.symm : C(range D.map,Solid)).comp
    ⟨fun x=>⟨(f x).val,h x⟩,(continuous_subtype_val.comp f.continuous).subtype_mk _⟩

private theorem coordinates_apply (f : C(Torus,OpenComplement K.val)) (h : ∀x,(f x).val∈range D.map) (x : Torus) :
    D.map (coordinates D f h x)=(f x).val :=
  congrArg Subtype.val (D.embedded.toHomeomorph.apply_symm_apply ⟨(f x).val,h x⟩)

theorem angular_factor (f : C(Torus,OpenComplement K.val)) (h : ∀x,(f x).val∈range D.map) :
    ∃ m : C(Torus,Torus), Nonempty (f.Homotopy (D.boundary.comp m)) := by
  let coords:=coordinates D f h
  let b : C(Torus,Circle):=ContinuousMap.fst.comp coords
  let z : C(Torus,ℂ):=⟨fun x=>(coords x).2.val,continuous_subtype_val.comp (continuous_snd.comp coords.continuous)⟩
  have nz (x : Torus) : z x≠0 := by
    intro e
    apply (f x).2
    apply D.core.subset
    refine ⟨(coords x).1,?_⟩
    rw [←coordinates_apply D f h x]
    apply congrArg D.map
    exact Prod.ext rfl (Subtype.ext e.symm)
  let s : C(Torus,Circle):=⟨fun x=>⟨‖z x‖⁻¹ • z x, mem_sphere_zero_iff_norm.mpr
    (by simp [norm_ne_zero_iff.mpr (nz x)])⟩,
    ((z.continuous.norm.inv₀ (fun x=>norm_ne_zero_iff.mpr (nz x))).smul z.continuous).subtype_mk _⟩
  let r : C(Torus,unitInterval) := ⟨fun x=>⟨‖z x‖,norm_nonneg _,by
    change ‖((coords x).2 : ℂ)‖≤1
    simpa only [dist_zero_right] using Metric.mem_closedBall.mp (coords x).2.property⟩,z.continuous.norm.subtype_mk _⟩
  have pos (x : Torus) : 0<(r x).val:=norm_pos_iff.mpr (nz x)
  have same : D.parametrized b s r pos=f := by
    apply ContinuousMap.ext
    intro x
    apply Subtype.ext
    change D.map (b x,Tube.point (r x) (s x))=(f x).val
    rw [←coordinates_apply D f h x]
    apply congrArg D.map
    apply Prod.ext
    · rfl
    apply Subtype.ext
    change ‖z x‖ • (‖z x‖⁻¹ • z x)=z x
    rw [smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr (nz x)),one_smul]
  refine ⟨b.prodMk s,?_⟩
  exact same ▸ ⟨D.expand b s r pos⟩

/-- After uniform shrinking the chosen torus is freely homotopic in the
actual open knot complement to a map into the other boundary torus. -/
theorem peripheral_factor (inv : InteriorOpenness) :
    ∃ m : C(Torus,Torus), Nonempty (E.boundary.Homotopy (D.boundary.comp m)) := by
  obtain ⟨r,hr,h⟩:=small E D inv
  let f:=E.parametrized (.fst : C(Torus,Circle)) .snd (.const _ r) (fun _=>hr)
  obtain ⟨m,⟨H⟩⟩:=angular_factor D f h
  have through : f.Homotopy E.boundary := E.expand .fst .snd (.const _ r) (fun _=>hr)
  exact ⟨m,⟨through.symm.trans H⟩⟩

theorem homotopy_injective {A X : Type} [TopologicalSpace A] [TopologicalSpace X]
    {f g : C(A,X)} (H : f.Homotopy g) (p : A) (inj : Injective (onLoops f p)) :
    Injective (onLoops g p) := by
  let E := (asIso (FundamentalGroupoidFunctor.homotopicMapsNatIso H)).app (FundamentalGroupoid.mk p)
  let e : Loops X (f p) ≃* Loops X (g p) := E.conj.op
  have nt (z : Loops A p) : e (onLoops f p z) = onLoops g p z := by
    apply MulOpposite.unop_injective
    apply End.ext
    change E.inv ≫ (FundamentalGroupoid.map f).map (toPathClass z) ≫ E.hom = _
    rw [Iso.inv_comp_eq]
    exact (FundamentalGroupoidFunctor.homotopicMapsNatIso H).naturality (toPathClass z)
  intro x y h
  exact inj (e.injective ((nt x).trans (h.trans (nt y).symm)))

/-- One incompressible torus detects all solid-torus models of this knot. -/
theorem all_of_one (inv : InteriorOpenness) (h : Injective (onLoops E.boundary (1,1))) :
    IncompressiblePeriphery K := by
  intro d hd core t ht
  let D : Tube K:=⟨d,hd,core⟩
  have same : t=D.boundary := by
    apply ContinuousMap.ext
    intro w
    apply Subtype.ext
    exact (ht w.1 w.2).trans (D.boundary_apply w).symm
  rw [same]
  obtain ⟨m,⟨H⟩⟩:=peripheral_factor E D inv
  have comp:=homotopy_injective H (1,1) h
  have inj := torus_factor (1,1) (m (1,1)) (onLoops m _) (onLoops D.boundary _)
    (by intro a b hab; apply comp; simpa only [onLoops_comp,MonoidHom.comp_apply] using hab)
  let p := PathConnectedSpace.somePath (m (1,1)) ((1:Circle),(1:Circle))
  intro x y eqn
  apply (rebase p).injective
  apply inj
  rw [rebase_naturality,rebase_naturality,eqn]

end EmbeddedSurfaces.Geometry.Rim.OrientedCap.TorusLevels
#print axioms EmbeddedSurfaces.Geometry.Rim.OrientedCap.TorusLevels.peripheral_factor
#print axioms EmbeddedSurfaces.Geometry.Rim.OrientedCap.TorusLevels.all_of_one
#print axioms EmbeddedSurfaces.Geometry.Rim.OrientedCap.TorusLevels.angular_factor
#print axioms EmbeddedSurfaces.Geometry.Rim.OrientedCap.TorusLevels.homotopy_injective
