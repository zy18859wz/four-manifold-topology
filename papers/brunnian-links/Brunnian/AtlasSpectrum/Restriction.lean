module

public import Brunnian.AtlasSpectrum.Transfer
public import Brunnian.AtlasSpectrum.Orientation
public import Brunnian.Paper.Restriction

/-!
# Restriction in abelianized fundamental groups

The embedding hypothesis uses the actual fundamental group map at one
basepoint. Orientation, smoothness, and the two cyclic tests are all
stated directly in the original charts.
-/

@[expose] public section
noncomputable section
namespace Brunnian
open Set Function CategoryTheory Classifying

variable {E F : Type} [TopologicalSpace E] [TopologicalSpace F]
    {A : Atlas 4 E} {B : Atlas 4 F} {x y : E} {d : ℕ}

theorem Classifying.Atlas.realization [ConnectedSpace E] [T2Space E]
    [SecondCountableTopology E] (A : Atlas 4 E) (W : Whitney) :
    Nonempty (Realization A) := by
  let _ := A.path
  exact Realization.exists_of_whitney W le_rfl A

namespace Classifying.Realization

variable (P : Realization A) (Q : Realization B)

theorem abIso_change (c : FundamentalGroupoid.mk x ≅ FundamentalGroupoid.mk y)
    (v : HOne P.body) :
    c.conj.abelianizationCongr (P.abIso x v) = P.abIso y v := by
  obtain ⟨g,rfl⟩ := Group.Abelianization.surjective_of _ v
  rw [P.abIso_of (P.basing x),P.abIso_of (P.basing x ≪≫ c),P.basedLoops_trans]
  rfl

include P in
theorem detects_basing (W : Whitney) (c : FundamentalGroupoid.mk x ≅ FundamentalGroupoid.mk y)
    (v : Atlas.HOne E x) :
    A.Detects x v d ↔ A.Detects y (c.conj.abelianizationCongr v) d := by
  obtain ⟨w,rfl⟩ := (P.abIso x).surjective v
  rw [P.abIso_change,P.detects_iff W,P.detects_iff W]

include P Q in
theorem detects_restrict (p : Library.Restriction) (f : C(E,F)) (hf : A.Embedding B f univ univ)
    (h : Bijective (FundamentalGroup.map f x)) (ho : A.Orientable)
    (v : Atlas.HOne E x) :
    B.Detects (f x) (Group.Abelianization.map (FundamentalGroup.map f x) v) d →
      A.Detects x v d := by
  obtain ⟨i,hi,matchπ⟩ := P.realize Q f hf
  obtain ⟨w,rfl⟩ := (P.abIso x).surjective v
  rw [← P.abIso_square Q f i.induced hi,Q.detects_iff p.whitney,P.detects_iff p.whitney]
  exact p.pullback.detects i ((matchπ x).properties.2.1.mp h) (P.orientable_iff.mp ho)

include P Q in
theorem detects_invariant (W : Whitney) (f : C(E,F)) (hf : A.Diffeomorphism B f univ univ)
    (v : Atlas.HOne E x) :
    A.Detects x v d ↔ B.Detects (f x) (Group.Abelianization.map (FundamentalGroup.map f x) v) d := by
  obtain ⟨i,hi,_⟩ := P.realize Q f hf.toEmbedding
  have hd := (P.diff_iff Q (a := i.f) (fun x _ => hi x)).mp hf
  rw [P.full,Q.full] at hd
  obtain ⟨w,rfl⟩ := (P.abIso x).surjective v
  rw [← P.abIso_square Q f i.induced hi,Q.detects_iff W,P.detects_iff W]
  exact detects_diffeomorphism i hd w d

end Classifying.Realization

namespace Paper

variable [ConnectedSpace E] [T2Space E] [SecondCountableTopology E]
    [ConnectedSpace F] [T2Space F] [SecondCountableTopology F]

theorem lemma_4_3_atlas_abelianization (p : Library.Restriction)
    (f : C(E,F)) (hf : A.Embedding B f univ univ) (x : E)
    (h : Bijective (FundamentalGroup.map f x)) (ho : A.Orientable)
    (v : Atlas.HOne E x) (d : ℕ) :
    (signedClass (Group.Abelianization.map (FundamentalGroup.map f x) v),d) ∈
      B.cyclicSurgery (f x) → (signedClass v,d) ∈ A.cyclicSurgery x := by
  obtain ⟨P⟩ := A.realization p.whitney
  obtain ⟨Q⟩ := B.realization p.whitney
  rw [Atlas.mem_cyclicSurgery,Atlas.mem_cyclicSurgery]
  exact P.detects_restrict Q p f hf h ho v

theorem invariant_atlas_abelianization (W : Whitney)
    (f : C(E,F)) (hf : A.Diffeomorphism B f univ univ)
    (x : E) (v : Atlas.HOne E x) (d : ℕ) :
    (signedClass v,d) ∈ A.cyclicSurgery x ↔
    (signedClass (Group.Abelianization.map (FundamentalGroup.map f x) v),d) ∈
      B.cyclicSurgery (f x) := by
  obtain ⟨P⟩ := A.realization W
  obtain ⟨Q⟩ := B.realization W
  rw [Atlas.mem_cyclicSurgery,Atlas.mem_cyclicSurgery]
  exact P.detects_invariant Q W f hf v

end Paper
end Brunnian
