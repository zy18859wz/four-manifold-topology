module

public import Brunnian.Atlas.Embeddings
public import Brunnian.Partner.Basic
public import Brunnian.Partner.ProductSphere
public import Brunnian.Essential.Hall

/-!
# The three embedding conditions without an ambient Euclidean source

The manifold is now a topological space with an atlas. All groups in
the conditions below are actual fundamental groups of maps of spaces.
The boundary condition uses a smooth parametrization by the product
and the map of this product into the whole manifold. The point at
which a group is taken can be chosen independently in each condition.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Classifying
open Function Set

variable {E : Type} [TopologicalSpace E] (A : Atlas 4 E)

namespace Atlas

def StandardBoundary : Prop :=
  ∃ (D : Body 3) (f : C(D.pts,E)), D.pts = seam ∧
    (native D).Diffeomorphism A f univ A.boundary ∧
    ∀ x, Bijective (FundamentalGroup.map f x)

def EssentialEmbedding : Prop :=
  ∃ (m : ℕ) (J : Four) (f : C(E,J.pts)), IsJ m J ∧ A.Embedding (native J) f univ univ ∧
    ∀ x, ∃ g, FundamentalGroup.map f x g ≠ 1

def HandleEmbedding : Prop :=
  ∃ (H : Four) (f : C(E,H.pts)), H.pts = int4 handle ∧ A.Embedding (native H) f univ univ ∧
    ∀ x, Bijective (FundamentalGroup.map f x)

def StandardInterior : Prop :=
  ∃ (C : Four) (f : E → C.pts), C.pts = cylinder ∧
    A.Diffeomorphism (native C) f A.interior univ

def FaithfulEmbedding : Prop :=
  ∃ (m : ℕ) (J : Four) (f : C(E,J.pts)), IsJ m J ∧ A.Embedding (native J) f univ univ ∧
    ∀ x, Injective (FundamentalGroup.map f x)

end Atlas

namespace Realization

variable {A} (P : Realization A)

theorem boundary_iff : A.StandardBoundary ↔ BoundaryIso P.body := by
  constructor
  · rintro ⟨D,f,e,h,hf⟩
    let Q := native D
    have hd : IsDiff (Q.express P f) D.pts (bd4 P.body.pts) := by
      have k := (Q.diff_iff P (fun _ _ => Q.express_apply P f _)).mp h
      rw [Q.full,P.boundary] at k
      exact k
    let i := Emb.ofMap D P.body (Partner.emb_target hd.toIsEmb edge_subset)
    have bi : Bijective i.π :=
      (Q.match_loops P f i (Q.express_apply P f) D.base).properties.2.1.mp (hf _)
    obtain ⟨B,eb⟩ := Partner.model_image hd
    let j := Emb.incl B P.body (eb.le.trans edge_subset)
    have hd' : IsDiff i.f D.pts B.pts := by rw [eb]; exact hd
    let r := Emb.ofMap D B hd'.toIsEmb
    exact ⟨B,j,eb,by rw [← e]; exact Diffeomorphic.symm ⟨_,hd'⟩,rfl,
      Partner.iso_after j r (r.bijective hd') (Partner.same_iso i (j.comp r) (fun _ _ => rfl) bi)⟩
  · intro h
    have bd := h
    obtain ⟨B,i,eb,k,_,_⟩ := h
    obtain ⟨D,e⟩ := model_seam
    obtain ⟨r,hr⟩ : Diffeomorphic D.pts (bd4 P.body.pts) := by
      rw [e,← eb]
      exact k.symm
    let j := Emb.ofMap D P.body (Partner.emb_target hr.toIsEmb edge_subset)
    let Q := native D
    obtain ⟨f,_,eq,z⟩ := Q.recover P j
    refine ⟨D,f,e,(Q.diff_iff P (fun x _ => eq x)).mpr ?_,fun x => ?_⟩
    · rw [Q.full,P.boundary]
      exact hr
    · exact (z x).properties.2.1.mpr (Partner.iso_through_boundary bd j hr)

theorem essential_iff : A.EssentialEmbedding ↔ IntoJ P.body := by
  constructor
  · rintro ⟨m,J,f,hJ,hf,h⟩
    obtain ⟨i,_,hi⟩ := P.realize (native J) f hf
    exact ⟨m,J,hJ,i,(hi _).properties.2.2.mp (h (P.identify P.body.base))⟩
  · rintro ⟨m,J,hJ,i,hi⟩
    obtain ⟨f,hf,_,h⟩ := P.recover (native J) i
    exact ⟨m,J,f,hJ,hf,fun x => (h x).properties.2.2.mpr hi⟩

theorem handle_iff : A.HandleEmbedding ↔ IntoHandle P.body := by
  constructor
  · rintro ⟨H,f,e,hf,h⟩
    obtain ⟨i,_,hi⟩ := P.realize (native H) f hf
    exact ⟨H,i,by rw [e],(hi _).properties.2.1.mp (h (P.identify P.body.base))⟩
  · rintro ⟨H,i,⟨g,hg⟩,hi⟩
    obtain ⟨B,e⟩ := Partner.model_image hg
    have hd : IsDiff g H.pts B.pts := by rw [e]; exact hg
    let j := Emb.ofMap H B hd.toIsEmb
    obtain ⟨f,hf,_,h⟩ := P.recover (native B) (j.comp i)
    exact ⟨B,f,e,hf,fun x => (h x).properties.2.1.mpr ((j.bijective hd).comp hi)⟩

theorem standard_iff : A.StandardInterior ↔ Diffeomorphic (int4 P.body.pts) cylinder := by
  constructor
  · rintro ⟨C,f,e,h⟩
    have k := (P.compare (native C) _ _).mp ⟨f,h⟩
    rw [P.interior,(native C).full] at k
    rw [← e]
    exact k
  · intro h
    obtain ⟨C,e⟩ := cylinder_body
    obtain ⟨f,hf⟩ := (P.compare (native C) A.interior univ).mpr (by
      rw [P.interior,(native C).full]
      change Diffeomorphic _ C.pts
      rw [e]
      exact h)
    exact ⟨C,f,e,hf⟩

theorem faithful_iff : A.FaithfulEmbedding ↔ FitsJ P.body := by
  constructor
  · rintro ⟨m,J,f,hJ,hf,h⟩
    obtain ⟨i,_,hi⟩ := P.realize (native J) f hf
    exact ⟨m,J,hJ,i,(hi _).properties.1.mp (h (P.identify P.body.base))⟩
  · rintro ⟨m,J,hJ,i,hi⟩
    obtain ⟨f,hf,_,h⟩ := P.recover (native J) i
    exact ⟨m,J,f,hJ,hf,fun x => (h x).properties.1.mpr hi⟩

end Realization
end Brunnian.Classifying
