import OrientedFamilyConclusion
import PhysicalLabelDifference
import OrderedChartReflection

/-! Transport of based push-offs, signed exterior group modules and pair
obstructions across an equivalence on the marked complement groups. -/
noncomputable section
open Set Function Topology OAI.AlgebraicTopology.VanKampen
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
namespace EmbeddedSurfaces.Geometry.Rim.History.AmbientTransfer
open RimIncidence PhysicalLaurent

variable {S : ClosedOriented 2} {X Z : ClosedOriented 4}
local notation "mer" => Boundary.meridian
variable (B : Embedded S X) (C : Embedded S Z) (p : S.carrier)

theorem normalized (e : Exterior B p ≃* Exterior C p)
    (marked : e (mer B.tube.boundary p)=mer C.tube.boundary p)
    (push : ∀ t,e (B.push p t)=C.push p t) (n : B.NormalizedAt p) : C.NormalizedAt p := by
  obtain ⟨v,hv,null⟩:=n
  refine ⟨e.symm.abelianizationCongr.trans v,?_,?_⟩
  · rw [←marked]
    change v (Group.Abelianization.of (e.symm (e _)))=_
    rw [e.symm_apply_apply]; exact hv
  · intro t
    rw [←push t]
    change e.abelianizationCongr (Group.Abelianization.of (B.push p t))=1
    rw [null,map_one]

def moduleEquiv (e : Exterior B p ≃* Exterior C p)
    (marked : e (mer B.tube.boundary p)=mer C.tube.boundary p)
    (n : B.NormalizedAt p) (n' : C.NormalizedAt p) :
    Alexander.Carrier (mark C p n') ≃ₗ[LaurentPolynomial ℤ] Alexander.Carrier (mark B p n) := by
  apply Alexander.equivOfCharacterIso _ _ e.symm
  apply DFunLike.congr_fun (PositiveAbelianization.unique_character (generated C p n')
    ((mark B p n).character.comp e.symm.toMonoidHom) ?_)
  change (mark B p n).character (e.symm (mer C.tube.boundary p))=_
  rw [←marked, e.symm_apply_apply]
  exact (mark B p n).positive

def RigidAt (A : Embedded S X) (q : S.carrier) : Prop :=
  ∀ (h : positive S) (δ : Arrow q (h.val q)) (Φ : Exterior A q ≃* Exterior A q),
    Φ (mer A.tube.boundary q)=mer A.tube.boundary q →
    (∀ t,Φ (A.push q t)=A.push q (Based.equivalence h.val δ t)) → h∈isotopicToOne (positive S)

theorem rigid (e : Exterior B p ≃* Exterior C p)
    (marked : e (mer B.tube.boundary p)=mer C.tube.boundary p)
    (push : ∀ t,e (B.push p t)=C.push p t) (h : RigidAt B p) : RigidAt C p := by
  intro a δ f fm fp
  apply h a δ (e.trans (f.trans e.symm))
  · apply e.injective; simpa only [MulEquiv.trans_apply, e.apply_symm_apply, marked] using fm
  · intro t
    apply e.injective
    simpa only [MulEquiv.trans_apply,e.apply_symm_apply,push] using fp t

def Separated {S' : ClosedOriented 2} {X' : ClosedOriented 4} (A : Embedded S X) (q : S.carrier)
    (D : Embedded S' X') (u : S'.carrier) : Prop :=
  ¬ ∃ f : Exterior A q ≃* Exterior D u,
     f (mer A.tube.boundary q)=mer D.tube.boundary u ∨ f (mer A.tube.boundary q)=(mer D.tube.boundary u)⁻¹

theorem inequivalent {B' : Embedded S X} {C' : Embedded S Z} {u : S.carrier}
    (e : Exterior B p ≃* Exterior C p) (e' : Exterior B' u ≃* Exterior C' u)
    (marked : e (mer B.tube.boundary p)=mer C.tube.boundary p)
    (marked' : e' (mer B'.tube.boundary u)=mer C'.tube.boundary u)
    (n : C.NormalizedAt p) (n' : C'.NormalizedAt u) (h : Separated B p B' u) :
    ¬TopologicallyEquivalent C.surfaceIn C'.surfaceIn := by
  rintro ⟨a,b,_,comm⟩
  obtain ⟨c,pos,_⟩:=n
  obtain ⟨d,pos',_⟩:=n'
  obtain ⟨v,sign⟩:=MeridianBoundary.between C.surfaceIn C'.surfaceIn C.tube C'.tube a.val b comm p u c d pos pos'
  let f:=Based.equivalence (complementHomeomorph a.val b comm) v
  apply h
  refine ⟨e.trans (f.trans e'.symm),?_⟩
  rcases sign with plus|minus
  · left
    apply e'.injective
    change e' (e'.symm (f (e _)))=e' _
    rw [e'.apply_symm_apply, marked, marked']; exact plus
  · right
    apply e'.injective
    change e' (e'.symm (f (e _)))=e' (_⁻¹)
    rw [e'.apply_symm_apply, map_inv, marked, marked']; exact minus

end EmbeddedSurfaces.Geometry.Rim.History.AmbientTransfer
#print axioms EmbeddedSurfaces.Geometry.Rim.History.AmbientTransfer.normalized
#print axioms EmbeddedSurfaces.Geometry.Rim.History.AmbientTransfer.moduleEquiv
#print axioms EmbeddedSurfaces.Geometry.Rim.History.AmbientTransfer.rigid
#print axioms EmbeddedSurfaces.Geometry.Rim.History.AmbientTransfer.inequivalent
