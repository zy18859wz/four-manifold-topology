module

public import Brunnian.Topological.Circle

/-!
# Realizing a prescribed group isomorphism

Use the ordinary classification of maps into a circle homotopy type.
All applications are to connected smooth manifolds. First realize both
directions as continuous maps, then prove that the composites are homotopic
to the identities. A separate instance of uniqueness gives the needed
boundary homotopy for a prescribed pointwise marking.
-/

@[expose] public section
noncomputable section
namespace Brunnian.KnotUnits
open Set Function ContinuousMap

/-- Hatcher, Algebraic Topology, Proposition 1B.9, specialized to compact
connected smooth manifolds with target of the homotopy type of the circle.
Realizes includes an explicit whisker at the target point. The uniqueness
conclusion discards basepoints. -/
structure CircleMaps : Prop where
  realize : ∀ {A B : Four}, A.Compact → B.Compact → CircleType B.pts →
    ∀ a : A.π →* B.π, ∃ F : C(A.pts,B.pts), Realizes A B (FundamentalGroupoid.map F) a
  unique : ∀ {n : ℕ} {A : Body n} {B : Four}, A.Compact → B.Compact → CircleType B.pts →
    ∀ {a : A.π →* B.π} {F G : C(A.pts,B.pts)},
    Realizes A B (FundamentalGroupoid.map F) a →
    Realizes A B (FundamentalGroupoid.map G) a → F.Homotopic G

/-- Homotopy extension for a collared boundary inclusion. We retain
the endpoint of the extended homotopy and its exact boundary values. -/
def BoundaryHEP : Prop :=
  ∀ {D : Body 3} {A B : Four} (i : Emb D A), D.pts = bd4 A.pts → i.f = id →
    A.Compact → ∀ (F : C(A.pts,B.pts)) (b : C(D.pts,B.pts)),
    (F.comp i.emb.map).Homotopic b →
    ∃ G : C(A.pts,B.pts), F.Homotopic G ∧ G.comp i.emb.map = b

namespace Circle

theorem identity_map (A : Four) :
    Realizes A A (FundamentalGroupoid.map (ContinuousMap.id A.pts)) (MonoidHom.id A.π) := by
  obtain ⟨F,hF,r⟩ := Induces.id A
  have e : F = ContinuousMap.id A.pts := ContinuousMap.ext fun x => Subtype.ext (hF x)
  exact e ▸ r

theorem embedded_map {a b : ℕ} {A : Body a} {B : Body b} (i : Emb A B) :
    Realizes A B (FundamentalGroupoid.map i.emb.map) i.π := by
  obtain ⟨F,hF,r⟩ := i.induced
  have e : F = i.emb.map := ContinuousMap.ext fun x => Subtype.ext (hF x)
  exact e ▸ r

theorem compose_map {a b c : ℕ} {A : Body a} {B : Body b} {C : Body c}
    {f : C(A.pts,B.pts)} {g : C(B.pts,C.pts)} {φ : A.π →* B.π} {ψ : B.π →* C.π}
    (hg : Realizes B C (FundamentalGroupoid.map g) ψ)
    (hf : Realizes A B (FundamentalGroupoid.map f) φ) :
    Realizes A C (FundamentalGroupoid.map (g.comp f)) (ψ.comp φ) := by
  rw [FundamentalGroupoid.map_comp]
  exact hg.comp hf

variable {A B : Four}

theorem realize_equivalence (c : CircleMaps) (ca : A.Compact) (cb : B.Compact)
    (ha : CircleType A.pts) (hb : CircleType B.pts) (a : A.π ≃* B.π) :
    ∃ E : A.pts ≃ₕ B.pts, Realizes A B (FundamentalGroupoid.map E.toFun) a.toMonoidHom := by
  obtain ⟨F,hF⟩ := c.realize ca cb hb a.toMonoidHom
  obtain ⟨G,hG⟩ := c.realize cb ca ha a.symm.toMonoidHom
  have gl := compose_map hG hF
  have gr := compose_map hF hG
  have l : a.symm.toMonoidHom.comp a.toMonoidHom = MonoidHom.id A.π :=
    MonoidHom.ext fun x => a.symm_apply_apply x
  have r : a.toMonoidHom.comp a.symm.toMonoidHom = MonoidHom.id B.π :=
    MonoidHom.ext fun y => a.apply_symm_apply y
  rw [l] at gl
  rw [r] at gr
  exact ⟨⟨F,G,c.unique ca ca ha gl (identity_map A),c.unique cb cb hb gr (identity_map B)⟩,hF⟩

/-- Both relevant π₁ maps of the separating boundary are tracked,
including the basings supplied by the two embeddings. -/
theorem match_boundary (c : CircleMaps) {D : Body 3} (cd : D.Compact)
    (ca : A.Compact) (cb : B.Compact) (ha : CircleType A.pts) (hb : CircleType B.pts)
    (i : Emb D A) (j : Emb D B) (bi : Bijective i.π) (bj : Bijective j.π) :
    ∃ E : A.pts ≃ₕ B.pts, (E.toFun.comp i.emb.map).Homotopic j.emb.map := by
  let a := (i.equiv bi).symm.trans (j.equiv bj)
  obtain ⟨E,hE⟩ := realize_equivalence c ca cb ha hb a
  have h := compose_map hE (embedded_map i)
  have e : a.toMonoidHom.comp i.π = j.π := by
    apply MonoidHom.ext
    intro x
    exact congrArg (j.equiv bj) ((i.equiv bi).symm_apply_apply x)
  rw [e] at h
  exact ⟨E,c.unique cd cb hb h (embedded_map j)⟩

theorem change_map {E : A.pts ≃ₕ B.pts} {F : C(A.pts,B.pts)} (h : E.toFun.Homotopic F) :
    ∃ E' : A.pts ≃ₕ B.pts, E'.toFun = F := by
  have hl := (Homotopic.comp (Homotopic.refl E.invFun) h.symm).trans E.left_inv
  have hr := (Homotopic.comp h.symm (Homotopic.refl E.invFun)).trans E.right_inv
  exact ⟨⟨F,E.invFun,hl,hr⟩,rfl⟩

theorem exact_boundary (c : CircleMaps) (p : BoundaryHEP) {D : Body 3} (cd : D.Compact)
    (ca : A.Compact) (cb : B.Compact) (ha : CircleType A.pts) (hb : CircleType B.pts)
    (i : Emb D A) (j : Emb D B) (bi : Bijective i.π) (bj : Bijective j.π)
    (hd : D.pts = bd4 A.pts) (hi : i.f = id) :
    ∃ E : A.pts ≃ₕ B.pts, ∀ x : A.pts, x.val ∈ bd4 A.pts → (E x).val = j.f x.val := by
  obtain ⟨E,he⟩ := match_boundary c cd ca cb ha hb i j bi bj
  obtain ⟨F,hf,b⟩ := p i hd hi ca E.toFun j.emb.map he
  obtain ⟨G,hg⟩ := change_map hf
  refine ⟨G,fun x hx => ?_⟩
  let y : D.pts := ⟨x.val,hd.ge hx⟩
  have hxy : i.emb.map y = x := Subtype.ext (congrFun hi x.val)
  have h := DFunLike.congr_fun b y
  change F (i.emb.map y) = j.emb.map y at h
  rw [hxy,← hg] at h
  exact congrArg Subtype.val h

end Circle
end Brunnian.KnotUnits
