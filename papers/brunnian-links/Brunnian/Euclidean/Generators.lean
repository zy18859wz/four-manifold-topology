module

public import Brunnian.Appendix.LocalGenerator

/-!
# Transport of a full class of local generators

All whiskers are allowed. We compare the classes in both directions under
a homeomorphism of the ambient open sets and under a map on local models
inducing an isomorphism at a single basepoint.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Appendix.LocalGenerator
open Function CategoryTheory FundamentalGroupoid

variable {A B X Y : Type} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace X] [TopologicalSpace Y] {x : X} {μ : FundamentalGroup X x}

theorem paths [PathConnectedSpace A] (x y : A) : Nonempty (mk x ≅ mk y) :=
  ⟨(Groupoid.isoEquivHom _ _).symm ⟦PathConnectedSpace.somePath x y⟧⟩

theorem precomp_iff (f : C(B,X)) (j : C(A,B)) (b : A)
    (c : ∀ z, Nonempty (mk b ≅ mk z)) (d : ∀ z, Nonempty (mk (j b) ≅ mk z))
    (h : Bijective ((FundamentalGroupoid.map j).mapEnd (mk b))) :
    LocalGenerator (f.comp j) x μ ↔ LocalGenerator f x μ := by
  let q : FundamentalGroup A b ≃* FundamentalGroup B (j b) :=
    MulEquiv.ofBijective ((FundamentalGroupoid.map j).mapEnd (mk b)) h
  constructor
  · intro k
    have v := k.move b c
    rw [FundamentalGroupoid.map_comp] at v
    obtain ⟨e,a,p⟩ := v
    exact ⟨j b,e.trans q,a,p⟩
  · intro k
    obtain ⟨e,a,p⟩ := k.move (j b) d
    refine ⟨b,e.trans q.symm,?_⟩
    rw [FundamentalGroupoid.map_comp]
    refine ⟨a,?_⟩
    change a.conj ((FundamentalGroupoid.map f).mapEnd (mk (j b))
      (q (q.symm (e zGen)))) = μ
    rw [q.apply_symm_apply]
    exact p

theorem whisker_iff {y : X} (f : C(A,X)) (i : mk x ≅ mk y) :
    LocalGenerator f x μ ↔ LocalGenerator f y (i.conj μ) := by
  constructor
  · rintro ⟨b,e,a,p⟩
    exact ⟨b,e,a ≪≫ i,by rw [Iso.trans_conj,p]⟩
  · rintro ⟨b,e,a,p⟩
    exact ⟨b,e,a ≪≫ i.symm,by rw [Iso.trans_conj,p,Iso.symm_self_conj]⟩

theorem postcomp_iff (f : C(A,X)) (d : X ≃ₜ Y) :
    LocalGenerator f x μ ↔
      LocalGenerator ((⟨d,d.continuous⟩ : C(X,Y)).comp f) (d x) (induced d x μ) := by
  let F := FundamentalGroupoidFunctor.equivOfHomotopyEquiv d.toHomotopyEquiv
  let G := FundamentalGroupoid.map f
  constructor
  · rintro ⟨b,e,a,p⟩
    refine ⟨b,e,?_⟩
    rw [FundamentalGroupoid.map_comp]
    refine ⟨F.functor.mapIso a,?_⟩
    rw [← p]
    exact congrArg End.of (F.functor.map_conj a (G.mapEnd _ (e zGen))).symm
  · rintro ⟨b,e,h⟩
    rw [FundamentalGroupoid.map_comp] at h
    obtain ⟨a,p⟩ := h
    let u : G.obj (mk b) ≅ mk x := F.fullyFaithfulFunctor.preimageIso a
    have hu : F.functor.mapIso u = a := by
      apply Iso.ext
      exact F.fullyFaithfulFunctor.map_preimage _
    refine ⟨b,e,u,(induced d x).injective ?_⟩
    have v := congrArg End.of (F.functor.map_conj u (G.mapEnd _ (e zGen)))
    rw [hu] at v
    exact v.trans p

theorem homotopy_iff {f g : C(A,X)} (h : f.Homotopic g) :
    LocalGenerator f x μ ↔ LocalGenerator g x μ :=
  ⟨fun a => a.homotopic h, fun b => b.homotopic h.symm⟩

end Brunnian.Appendix.LocalGenerator
