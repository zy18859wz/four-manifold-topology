module

public import Brunnian.Partner.Defs
public import Brunnian.Geometry.Surgery

/-!
# Cutting along an embedded boundary

The topological input is Seifert–van Kampen on a collared decomposition.
We use its universal property, with the maps induced by the indicated
inclusions. The isomorphism for the exterior is deduced here.
-/

@[expose] public section
noncomputable section
namespace Brunnian
open Function Set

section Groups
variable {D A B X : Type} [Group D] [Group A] [Group B] [Group X]

/-- The based group pushout of the two maps out of the separating hypersurface. -/
structure PiPushout (i : D →* A) (l : D →* B) (a : A →* X) (b : B →* X) : Prop where
  comm : ∀ z, a (i z) = b (l z)
  lift : ∀ {G : Type} [Group G] (f : A →* G) (g : B →* G), (∀ z, f (i z) = g (l z)) →
    ∃ t : X →* G, (∀ x, t (a x) = f x) ∧ (∀ x, t (b x) = g x)
  unique : ∀ {G : Type} [Group G] (f g : X →* G), (∀ x, f (a x) = g (a x)) →
    (∀ x, f (b x) = g (b x)) → f = g

theorem PiPushout.right_bijective {i : D →* A} {l : D →* B} {a : A →* X} {b : B →* X}
    (P : PiPushout i l a b) (hi : Bijective i) : Bijective b := by
  let e := MulEquiv.ofBijective i hi
  have he (d : D) : e.symm (i d) = d := e.symm_apply_apply d
  obtain ⟨r, hra, hrb⟩ := P.lift (l.comp e.symm.toMonoidHom) (MonoidHom.id B)
    (fun d => congrArg l (he d))
  have br : b.comp r = MonoidHom.id X := by
    apply P.unique
    · intro x
      obtain ⟨d,rfl⟩ := hi.2 x
      change b (r (a (i d))) = a (i d)
      rw [hra]
      change b (l (e.symm (i d))) = a (i d)
      rw [he, P.comm]
    · intro y
      exact congrArg b (hrb y)
  exact ⟨(show LeftInverse r b from hrb).injective,
    (show RightInverse r b from fun x => DFunLike.congr_fun br x).surjective⟩

end Groups

/-- Classical inputs for cutting a connected smooth manifold along the boundary
of a compact codimension-zero submanifold in its interior. Connectedness of
the cut-open outside uses the connectedness of the separating boundary.
The V–K clause allows basings of the two new maps to be chosen coherently. -/
structure ExcisionInputs : Prop where
  cut : ∀ {A X : Four} (a : Emb A X), A.Compact →
    MapsTo a.f A.pts (int4 X.pts) → IsConnected (bd4 A.pts) →
    ∃ B : Four, B.pts = X.pts \ a.f '' int4 A.pts ∧
      int4 B.pts ⊆ int4 X.pts \ a.f '' A.pts
  vanKampen : ∀ {A B X : Four} (a : Emb A X), A.Compact →
    MapsTo a.f A.pts (int4 X.pts) → B.pts = X.pts \ a.f '' int4 A.pts →
    ∀ {D : Body 3} (i : Emb D A), D.pts = bd4 A.pts → i.f = id →
    ∃ (l : Emb D B) (b : Emb B X), l.f = a.f ∧ b.f = id ∧ PiPushout i.π l.π a.π b.π

theorem Body.isConnected {n : ℕ} (X : Body n) : IsConnected X.pts :=
  isConnected_iff_connectedSpace.mpr inferInstance

/-- The inclusion of the outside induces an isomorphism. -/
theorem exterior_iso (P : ExcisionInputs) {A X : Four} (j : Emb A X)
    (hc : A.Compact) (hb : BoundaryIso A) (hi : MapsTo j.f A.pts (int4 X.pts)) :
    ∃ (D : Four) (i : Emb D X), D.pts = X.pts \ j.f '' int4 A.pts ∧
      i.f = id ∧ Bijective i.π ∧ int4 D.pts ⊆ int4 X.pts \ j.f '' A.pts := by
  obtain ⟨S, k, hS, _, hk, hkπ⟩ := hb
  obtain ⟨D, hD, hu⟩ := P.cut j hc hi (hS ▸ S.isConnected)
  obtain ⟨_, i, _, hf, hp⟩ := P.vanKampen j hc hi hD k hS hk
  exact ⟨D, i, hD, hf, hp.right_bijective hkπ, hu⟩

/-- The inclusion of a compact piece transports its boundary generator to a
specified element of the outside. This records the exact basing supplied by
van Kampen, before passing to conjugacy classes. -/
theorem exterior_generator (P : ExcisionInputs) {A B X : Four} {D : Body 3}
    (j : Emb A X) (hc : A.Compact) (hi : MapsTo j.f A.pts (int4 X.pts))
    (hB : B.pts = X.pts \ j.f '' int4 A.pts) (k : Emb D A)
    (hD : D.pts = bd4 A.pts) (hk : k.f = id) (hkπ : Bijective k.π) :
    ∃ (l : Emb D B) (i : Emb B X), l.f = j.f ∧ i.f = id ∧ Bijective i.π ∧
      ∀ z, j.π (k.π z) = i.π (l.π z) := by
  obtain ⟨l, i, hf, hg, hp⟩ := P.vanKampen j hc hi hB k hD hk
  exact ⟨l, i, hf, hg, hp.right_bijective hkπ, hp.comm⟩

end Brunnian
