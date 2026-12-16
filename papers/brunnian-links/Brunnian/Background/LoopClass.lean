module

public import Brunnian.Background.FreeLoops

/-!
# Comparing the fundamental group and free circles

Use the actual generator tour. A choice of basing transports its image to
the target basepoint. Every element has such a representative, and two
representatives of the same based element are freely homotopic.
-/

@[expose] public section
noncomputable section
namespace Brunnian.CircleMap
open Function Set CategoryTheory Bing

abbrev model := basedCircle standard_circle 0

theorem generator : ∃ e : Zed ≃* model.π, e zGen = element tour := circle_generator 0

variable {X : Four} {x : X.π} {f g : V → V}

def Based (X : Four) (f : V → V) (x : X.π) : Prop :=
  ∃ p : model.π →* X.π, Induces model X f p ∧ p (element tour) = x

theorem Based.homotopic (hf : Based X f x) (hg : Based X g x) :
    FreelyHomotopic (sphere 1) X.pts f g := by
  obtain ⟨p,⟨F,hF,a,ha⟩,ep⟩ := hf
  obtain ⟨q,⟨G,hG,b,hb⟩,eq⟩ := hg
  refine ⟨F,G,hF,hG,?_⟩
  have h := ofLoop_of_conj (tour.map F.continuous) (tour.map G.continuous) a b
    (((ha (element tour)).trans ep).trans ((hb (element tour)).trans eq).symm)
  rw [← ofLoop_tour (F : C(S,X.pts)),← ofLoop_tour (G : C(S,X.pts))]
  exact h

theorem transport_homotopy {n m : ℕ} {A : Body n} {B : Body m} {p : A.π →* B.π}
    {F G : C(A.pts,B.pts)} (r : Realizes A B (FundamentalGroupoid.map F) p)
    (h : F.Homotopic G) : Realizes A B (FundamentalGroupoid.map G) p :=
  r.transport (asIso (FundamentalGroupoidFunctor.homotopicMapsNatIso h.some))

theorem Based.transfer (hf : Based X f x) (h : FreelyHomotopic (sphere 1) X.pts f g) :
    Based X g x := by
  obtain ⟨p,⟨F,e,r⟩,ep⟩ := hf
  obtain ⟨f',G,ef,eg,h⟩ := h
  have eq : (F : C(S,X.pts)) = f' :=
    ContinuousMap.ext (fun u => Subtype.ext ((e u).trans (ef u).symm))
  have hh : F.Homotopic G := eq.symm ▸ h
  exact ⟨p,⟨G,eg,transport_homotopy r hh⟩,ep⟩

theorem Based.represents (hf : Based X f x) (he : IsEmb f (sphere 1) X.pts) :
    Represents X f x := by
  obtain ⟨e,eq⟩ := generator
  obtain ⟨p,hp,h⟩ := hf
  exact ⟨model,⟨f,p,he,hp⟩,e,rfl,rfl,(congrArg p eq).trans h⟩

theorem induce_tour {n : ℕ} {Y : Body n} {u : V → V}
    (F : C(model.pts,Y.pts)) (eF : ∀ z, (F z).val = u z.val) (p : Path Y.base Y.base)
    (h : ∀ t, F (tour t) = p t) :
    ∃ q : model.π →* Y.π, Induces model Y u q ∧ q (element tour) = element p := by
  have eq : F model.base = Y.base :=
    (congrArg F tour.source.symm).trans ((h 0).trans p.source)
  let e : (FundamentalGroupoid.map F).obj model.obj ≅ Y.obj :=
    eqToIso (congrArg FundamentalGroupoid.mk eq)
  let q : model.π →* Y.π :=
    e.conj.toMonoidHom.comp ((FundamentalGroupoid.map F).mapEnd model.obj)
  refine ⟨q,⟨F,eF,e,fun _ => rfl⟩,?_⟩
  have move {y z : Y.pts} (r : Path y y) (s : Path z z) (he : y = z)
      (ee : ∀ t, r t = s t) :
      (eqToIso (congrArg FundamentalGroupoid.mk he)).conj (element r) = element s := by
    subst z
    have ers : r = s := Path.ext (funext ee)
    subst s
    exact Iso.refl_conj _
  exact move (tour.map F.continuous) p eq h

theorem based_exists (X : Four) (x : X.π) : ∃ f, Based X f x := by
  classical
  obtain ⟨p,hp⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath x)
  let F := ofLoop p
  let f (v : V) := if hv : v ∈ sphere 1 then (F ⟨v,hv⟩).val else 0
  have eF (u : S) : (F u).val = f u.val := by simp only [f,dite_eq_left u.property]
  obtain ⟨q,hq,e⟩ := induce_tour (Y := X) F eF p (ofLoop_apply p)
  exact ⟨f,q,hq,e.trans (congrArg FundamentalGroup.fromPath hp)⟩

theorem Based.refl (h : Based X f x) : FreelyHomotopic (sphere 1) X.pts f f :=
  h.homotopic h

end Brunnian.CircleMap
