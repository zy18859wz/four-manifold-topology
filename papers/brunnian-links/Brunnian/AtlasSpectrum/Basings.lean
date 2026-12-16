module

public import Brunnian.AtlasSpectrum.Surgery
public import Brunnian.Branched.Whiskers

/-!
# Basings and abelianizations

Different choices of path act by conjugation on the fundamental group.
The comparison on abelianizations is therefore independent of the path
and natural for every commuting square of continuous maps.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Classifying.Realization
open Set Function CategoryTheory

variable {n m : ℕ} {E F : Type} [TopologicalSpace E] [TopologicalSpace F]
    {A : Atlas n E} {B : Atlas m F} (P : Realization A) (Q : Realization B)
    {x y : E}

abbrev Basing (x : E) :=
  FundamentalGroupoid.mk (P.identify P.body.base) ≅ FundamentalGroupoid.mk x

def basing (x : E) : P.Basing x := by
  let _ := P.identify.pathConnectedSpace
  exact (Groupoid.isoEquivHom _ _).symm
    ⟦PathConnectedSpace.somePath (P.identify P.body.base) x⟧

theorem basedLoops_trans (a : P.Basing x)
    (c : FundamentalGroupoid.mk x ≅ FundamentalGroupoid.mk y) (g : P.body.π) :
    P.basedLoops (a ≪≫ c) g = c.conj (P.basedLoops a g) :=
  Iso.trans_conj a c _

theorem basedLoops_conj (a b : P.Basing x) (g : P.body.π) :
    IsConj (P.basedLoops a g) (P.basedLoops b g) := by
  let c := a.symm ≪≫ b
  let v : FundamentalGroup E x := End.of c.hom
  have eq : Branched.loopIso v = c := Iso.ext rfl
  apply isConj_iff.mpr
  refine ⟨v,?_⟩
  rw [← Branched.loop_conj,eq]
  change (a.symm ≪≫ b).conj (a.conj (Matched.via P.identify P.body.base g)) = _
  rw [Iso.trans_conj,Iso.symm_self_conj]
  rfl

theorem conjugate_of_eq {a b : P.Basing x} {g t : P.body.π}
    (he : P.basedLoops a g = P.basedLoops b t) : IsConj g t := by
  have h := P.basedLoops_conj b a t
  rw [← he] at h
  obtain ⟨v,hv⟩ := isConj_iff.mp h
  obtain ⟨u,rfl⟩ := (P.basedLoops a).surjective v
  exact isConj_iff.mpr ⟨u,(P.basedLoops a).injective
    (by rw [map_mul,map_mul,map_inv,hv])⟩

def abIso (x : E) : Group.Abelianization P.body.π ≃* Atlas.HOne E x :=
  (P.basedLoops (P.basing x)).abelianizationCongr

theorem abIso_of (a : P.Basing x) (g : P.body.π) :
    P.abIso x (Group.Abelianization.of g) = Group.Abelianization.of (P.basedLoops a g) := by
  obtain ⟨u,hu⟩ := isConj_iff.mp (P.basedLoops_conj (P.basing x) a g)
  rw [← hu,map_mul,map_mul,map_inv,mul_comm (Group.Abelianization.of u),mul_inv_cancel_right]
  rfl

theorem abIso_eq (a : P.Basing x) : P.abIso x = (P.basedLoops a).abelianizationCongr := by
  apply MulEquiv.ext
  intro v
  obtain ⟨g,rfl⟩ := Group.Abelianization.surjective_of _ v
  exact P.abIso_of a g

theorem abIso_square (f : C(E,F)) {u : V → V} {φ : P.body.π →* Q.body.π}
    (hi : Induces P.body Q.body u φ) (h : ∀ z, u (P.point z) = Q.point (f z))
    (x : E) (v : Group.Abelianization P.body.π) :
    Q.abIso (f x) (Group.Abelianization.map φ v) =
      Group.Abelianization.map (FundamentalGroup.map f x) (P.abIso x v) := by
  obtain ⟨g,rfl⟩ := Group.Abelianization.surjective_of _ v
  obtain ⟨b,hb⟩ := P.based_induced Q f hi h (P.basing x)
  rw [Group.Abelianization.map_of,Q.abIso_of b,P.abIso_of (P.basing x),
    Group.Abelianization.map_of,hb]

end Brunnian.Classifying.Realization
