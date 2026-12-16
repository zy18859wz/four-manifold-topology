module

public import Brunnian.Geometry.SurgeryGroup

/-!
# Transporting a specified basing through a homotopy

A homotopy supplies a natural isomorphism of groupoid functors. We use
its component at the basepoint to move the whisker, so the induced group
homomorphism stays exactly the same.
-/

@[expose] public section
noncomputable section
namespace Brunnian
open CategoryTheory Function Set

variable {n m : ℕ} {X : Body n} {Y : Body m}
    {p : X.π →* Y.π} {f g : V → V}

theorem Realizes.transport {F G : FundamentalGroupoid X.pts ⥤ FundamentalGroupoid Y.pts}
    (h : Realizes X Y F p) (e : F ≅ G) : Realizes X Y G p := by
  obtain ⟨a,ha⟩ := h
  refine ⟨(e.app X.obj).symm ≪≫ a,fun x => ?_⟩
  rw [Iso.trans_conj,← ha]
  apply congrArg a.conj
  apply End.ext
  change e.hom.app X.obj ≫ G.map x.asHom ≫ e.inv.app X.obj = F.map x.asHom
  rw [← Category.assoc,← e.hom.naturality,Category.assoc]
  simp

theorem Induces.homotopic (h : Induces X Y f p)
    (hf : IsEmb f X.pts Y.pts) (hg : IsEmb g X.pts Y.pts)
    (e : hf.map.Homotopic hg.map) : Induces X Y g p := by
  obtain ⟨F,hF,r⟩ := h
  have eq : F = hf.map := ContinuousMap.ext fun x => Subtype.ext (hF x)
  subst F
  exact ⟨hg.map,fun _ => rfl,r.transport
    (asIso (FundamentalGroupoidFunctor.homotopicMapsNatIso e.some))⟩

theorem Induces.rebase_inverse {e : X.π ≃* Y.π}
    (h : Induces X Y f e.toMonoidHom)
    (hg : ContinuousOn g Y.pts) (mg : MapsTo g Y.pts X.pts)
    (hl : LeftInvOn g f X.pts) : Induces Y X g e.symm.toMonoidHom := by
  obtain ⟨q,hq⟩ := Induces.exists_of_continuous Y X hg mg
  obtain ⟨u,hu⟩ := (Induces.id X).conjugate ((hq.comp h).congr (g := _root_.id) (fun _ hx => hl hx))
  have eq : (MulAut.conj u⁻¹).toMonoidHom.comp q = e.symm.toMonoidHom := by
    apply MonoidHom.ext
    intro y
    obtain ⟨x,rfl⟩ := e.surjective y
    change u⁻¹ * q (e x) * (u⁻¹)⁻¹ = e.symm (e x)
    have hx : q (e x) = u * x * u⁻¹ := hu x
    rw [hx,e.symm_apply_apply]
    simp [mul_assoc]
  exact eq ▸ hq.conj u⁻¹

end Brunnian
