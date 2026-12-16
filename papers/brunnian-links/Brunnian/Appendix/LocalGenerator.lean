module

public import Brunnian.Appendix.Meridians
public import Brunnian.Units.Meridian
public import Brunnian.Background.LoopClass

/-!
# Local generators and changes of basing

A local generator is the image of a generator of a cyclic fundamental
group, with arbitrary basepoint and comparison path. A map between
two such spaces with a right homotopy inverse transports generators.
This will apply to nested neighborhoods in topological charts of pairs.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Appendix
open Set Function CategoryTheory FundamentalGroupoid

variable {A B X : Type} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace X]
    {f g : C(A,X)} {x : X} {μ : FundamentalGroup X x}

def LocalGenerator (f : C(A,X)) (x : X) (μ : FundamentalGroup X x) : Prop :=
  ∃ (y : A) (e : Zed ≃* FundamentalGroup A y)
    (a : (FundamentalGroupoid.map f).obj (mk y) ≅ mk x),
    a.conj ((FundamentalGroupoid.map f).mapEnd (mk y) (e zGen)) = μ

theorem LocalGenerator.move (h : LocalGenerator f x μ) (y : A)
    (c : ∀ z, Nonempty (mk y ≅ mk z)) :
    ∃ (e : Zed ≃* FundamentalGroup A y)
      (a : (FundamentalGroupoid.map f).obj (mk y) ≅ mk x),
      a.conj ((FundamentalGroupoid.map f).mapEnd (mk y) (e zGen)) = μ := by
  obtain ⟨z,e,a,p⟩ := h
  obtain ⟨k⟩ := c z
  let F := FundamentalGroupoid.map f
  refine ⟨e.trans k.symm.conj,F.mapIso k ≪≫ a,?_⟩
  rw [Iso.trans_conj,MulEquiv.trans_apply,← p]
  apply congrArg a.conj
  have eq := F.map_conj k (k.symm.conj (e zGen))
  rw [Iso.self_symm_conj] at eq
  exact congrArg End.of eq.symm

theorem LocalGenerator.homotopic (h : LocalGenerator f x μ) (d : f.Homotopic g) :
    LocalGenerator g x μ := by
  obtain ⟨y,e,a,h⟩ := h
  let i : FundamentalGroupoid.map f ≅ FundamentalGroupoid.map g :=
    asIso (FundamentalGroupoidFunctor.homotopicMapsNatIso d.some)
  refine ⟨y,e,(i.app (mk y)).symm ≪≫ a,?_⟩
  rw [Iso.trans_conj,← h]
  apply congrArg a.conj
  apply End.ext
  change i.hom.app (mk y) ≫ (FundamentalGroupoid.map g).map (e zGen).asHom ≫
    i.inv.app (mk y) = (FundamentalGroupoid.map f).map (e zGen).asHom
  rw [← Category.assoc,← i.hom.naturality,Category.assoc]
  rw [Iso.hom_inv_id_app,Category.comp_id]

theorem onto_of_right_inverse {j : C(A,B)} {r : C(B,A)}
    (h : (j.comp r).Homotopic (ContinuousMap.id B)) (b : B) :
    Surjective ((FundamentalGroupoid.map j).mapEnd (mk (r b))) := by
  have e : FundamentalGroupoid.map (j.comp r) ≅ FundamentalGroupoid.map (ContinuousMap.id B) :=
    asIso (FundamentalGroupoidFunctor.homotopicMapsNatIso h.some)
  rw [FundamentalGroupoid.map_comp,FundamentalGroupoid.map_id] at e
  intro y
  let a := e.app (mk b)
  let v := a.conj y
  refine ⟨(FundamentalGroupoid.map r).mapEnd _ v,a.conj.injective ?_⟩
  change (e.app (mk b)).conj
    ((FundamentalGroupoid.map r ⋙ FundamentalGroupoid.map j).mapEnd _ v) = v
  apply End.ext
  change e.inv.app (mk b) ≫ (FundamentalGroupoid.map r ⋙ FundamentalGroupoid.map j).map v.asHom ≫
    e.hom.app (mk b) = v.asHom
  rw [e.hom.naturality (X := mk b) (Y := mk b) v.asHom,← Category.assoc,
    Iso.inv_hom_id_app,Category.id_comp]
  rfl

theorem LocalGenerator.along {k : C(B,X)} {j : C(A,B)} {r : C(B,A)}
    (h : LocalGenerator (k.comp j) x μ) (d : (j.comp r).Homotopic (ContinuousMap.id B))
    (b : B) (c : ∀ z, Nonempty (mk (r b) ≅ mk z))
    (u : Nonempty (Zed ≃* FundamentalGroup B (j (r b)))) : LocalGenerator k x μ := by
  have hd := h.move (r b) c
  rw [FundamentalGroupoid.map_comp] at hd
  obtain ⟨e,a,p⟩ := hd
  obtain ⟨v⟩ := u
  have s := onto_of_right_inverse d b
  have q : v.symm.toMonoidHom (v zGen) ≠ 1 := by
    change v.symm (v zGen) ≠ 1
    rw [v.symm_apply_apply]
    exact zGen_ne
  have i := cyclic_injective_of_character e s v.symm.toMonoidHom q
  let σ := MulEquiv.ofBijective ((FundamentalGroupoid.map j).mapEnd (mk (r b))) ⟨i,s⟩
  exact ⟨j (r b),e.trans σ,a,p⟩

end Brunnian.Appendix
