import IXSlitCharacters
import IXSlitRetraction
import IXSurfaceSlitCircle
import IXOrdinarySurface

/-! Slitting along two different proper spanning arcs yields the same genus.
Count characters of the common unslit surface, then extend the desired homeomorphism
on the sole boundary circle of the resulting compact surfaces. -/
noncomputable section
open Function Set Topology OAI.AlgebraicTopology.VanKampen
open scoped unitInterval
set_option backward.isDefEq.respectTransparency false
namespace EmbeddedSurfaces.Geometry.SurfaceSlit.Characters
open PhaseIX PhaseIX.Bordered
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [PathConnectedSpace X]
variable {P : Set X}
private abbrev C₂ := Multiplicative (ZMod 2)

private def count {J : Ribbon P} (E : P≃ₜBool×Circle)
    (distinct : (E (Relative.trace J false 0)).1 ≠ (E (Relative.trace J true 0)).1)
    {m : ℕ} (e : Loops (openPart J) (base J) ≃* FreeGroup (Fin m)) :
    (Loops X (base J).val →* C₂) ≃ ((Fin m → C₂) × C₂) :=
  (equivalence J E distinct C₂).trans ((e.monoidHomCongrLeftEquiv.trans FreeGroup.lift.symm).prodCongr (Equiv.refl _))

private theorem equal_rank {J K : Ribbon P} (E : P≃ₜBool×Circle)
    (dj : (E (Relative.trace J false 0)).1 ≠ (E (Relative.trace J true 0)).1)
    (dk : (E (Relative.trace K false 0)).1 ≠ (E (Relative.trace K true 0)).1)
    {m n : ℕ} (f : Loops (openPart J) (base J) ≃* FreeGroup (Fin m))
    (g : Loops (openPart K) (base K) ≃* FreeGroup (Fin n)) : m=n := by
  let b:=Rim.RoofStep.rebase (PathConnectedSpace.somePath (base K).val (base J).val)
  let e:= (count E dj f).symm.trans (b.monoidHomCongrLeftEquiv.trans (count E dk g))
  have v:=Fintype.card_congr e
  have two : Fintype.card C₂=2 := ZMod.card 2
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_fun,Fintype.card_fun,two,Fintype.card_fin,Fintype.card_fin] at v
  exact (Nat.pow_right_inj (by decide : 1 < (2:ℕ))).mp (Nat.eq_of_mul_eq_mul_right (by decide : 0<2) v)

private def single {Y : Type} [TopologicalSpace Y] {B : Set Y} (r : B ≃ₜ Circle) : Fin 1 × Circle ≃ₜ B :=
  (Homeomorph.uniqueProd (Fin 1) Circle).trans r.symm

private theorem all_boundary {Y : Type} [TopologicalSpace Y] {B : Set Y} (r : B ≃ₜ Circle) :
    range (circles (single r) 0) = B := by
  ext y; constructor
  · rintro ⟨z,rfl⟩; exact (r.symm z).property
  · intro hy; exact ⟨r ⟨y,hy⟩,congrArg Subtype.val (r.symm_apply_apply ⟨y,hy⟩)⟩

private theorem improve {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z] {B : Set Y} {D : Set Z}
    (ext : BoundaryTheorem) (ord : Ordinary D) (d : D ≃ₜ Circle) (h : Y≃ₜZ) (maps : h '' B=D)
    (f : B ≃ₜ D) : ∃ H : Y≃ₜZ, ∀ z : B,H z.val=(f z).val := by
  let b : B ≃ₜ D := h.subtype (fun x=>by rw [←maps]; exact (h.injective.mem_set_image).symm)
  let u:= d.symm.trans (b.symm.trans (f.trans d))
  obtain ⟨change,along,_⟩:=ext Z D ord 1 (single d) 0 u
  refine ⟨h.trans change,?_⟩
  intro z
  have mark:=along (d (b z))
  change change (d.symm (d (b z))).val=(d.symm (d (f (b.symm (d.symm (d (b z))))))).val at mark
  simp only [Homeomorph.symm_apply_apply] at mark
  change change (h z.val)=(f z).val
  exact mark

/-- A homeomorphism of the complete slit boundaries extends across the compact
cuts. This uses ordinary compact orientable surface classification and extension
of a single circle homeomorphism. Arc transitivity is a conclusion. -/
theorem match_cuts (classify : NormalForms) (extendBoundary : BoundaryTheorem) (J K : Ribbon P)
    (E : P≃ₜBool×Circle)
    (dj : (E (Relative.trace J false 0)).1 ≠ (E (Relative.trace J true 0)).1)
    (dk : (E (Relative.trace K false 0)).1 ≠ (E (Relative.trace K true 0)).1)
    (oj : Ordinary J.boundary) (ok : Ordinary K.boundary) (F : J.boundary≃ₜK.boundary) :
    ∃ H : J.cut≃ₜK.cut, ∀ z : J.boundary,H z.val=(F z).val := by
  obtain ⟨M,normal,ranks⟩:=classify
  obtain ⟨rJ⟩:=Connectivity.boundary_circle J E dj
  obtain ⟨rK⟩:=Connectivity.boundary_circle K E dk
  obtain ⟨m,j,hj⟩:=normal J.cut J.boundary oj 1 (by decide) (single rJ)
  obtain ⟨n,k,hk⟩:=normal K.cut K.boundary ok 1 (by decide) (single rK)
  let a:= (SlitRetraction.slit J).trans j.toHomotopyEquiv
  let b:= (SlitRetraction.slit K).trans k.toHomotopyEquiv
  obtain ⟨f⟩:=ranks 1 (by decide) m (a (base J))
  obtain ⟨g⟩:=ranks 1 (by decide) n (b (base K))
  have eqr:=equal_rank E dj dk ((RimIncidence.loopEquiv a (base J)).trans f) ((RimIncidence.loopEquiv b (base K)).trans g)
  have eqmn : m=n := by omega
  subst n
  let h:=j.trans k.symm
  have side: j '' J.boundary = k '' K.boundary := by
    rw [←all_boundary rJ,←all_boundary rK,hj 0,hk 0]
  apply improve extendBoundary ok rK h _ F
  change (fun x=>k.symm (j x)) '' J.boundary = K.boundary
  rw [← Set.image_image,side]
  ext z
  constructor
  · rintro ⟨_,⟨w,hw,rfl⟩,rfl⟩; simpa using hw
  · intro hz; exact ⟨k z,⟨z,hz,rfl⟩,k.symm_apply_apply z⟩

end EmbeddedSurfaces.Geometry.SurfaceSlit.Characters
#print axioms EmbeddedSurfaces.Geometry.SurfaceSlit.Characters.match_cuts
