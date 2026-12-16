module

public import Brunnian.Atlas.CoverClassify
public import Brunnian.Atlas.CoverLift
public import Brunnian.Atlas.Essential
public import Brunnian.Geometry.SphereTopology

/-!
# Hall lifting in the category of smooth atlases

An essential embedding with infinite cyclic source group into a manifold
with a finite free basis lifts to a finite cover in which the image of
the chosen generator belongs to a free basis. This argument uses no
realization of either atlas.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Classifying.Atlas
open Set Function FundamentalGroup

variable {n k m : ℕ} {G F : Type} [TopologicalSpace G] [TopologicalSpace F]
    [ConnectedSpace G] [ConnectedSpace F] {D : Atlas k G} {B : Atlas n F}

theorem StandardBoundary.cyclic {A : Atlas 4 G} (h : A.StandardBoundary) (z : G) :
    Nonempty (Zed ≃* FundamentalGroup G z) := by
  let _ := A.path
  obtain ⟨M,f,he,_,hf⟩ := h
  obtain ⟨u⟩ := seam_group SphereTopology.sphere_two M (by rw [he])
  let v := MulEquiv.ofBijective (map f M.base) (hf M.base)
  exact ⟨(u.trans v).trans (fundamentalGroupMulEquivOfPathConnected _ z)⟩

/-- An exact pointed lift with a prescribed primitive generator upstairs.
The original point and generator are fixed before choosing the cover. -/
theorem hall_lift (hall : HallCyclic) (f : C(G,F)) (hf : D.Embedding B f univ univ)
    (z : G) (ha : ∃ g, map f z g ≠ 1) (e : Zed ≃* FundamentalGroup G z)
    (basis : FreeGroup (Fin m) ≃* FundamentalGroup F (f z)) :
    ∃ (E : Type) (_ : TopologicalSpace E) (_ : PathConnectedSpace E)
      (A : Atlas n E) (p : A.Covering B) (l : C(G,E)) (he : p.f.comp l = f)
      (s : ℕ) (b : FreeGroup (Fin s) ≃* FundamentalGroup E (l z)) (i : Fin s),
      p.FinitelySheeted ∧ D.Embedding A l univ univ ∧
      (p.πAt (congrArg (fun g : C(G,F) => g z) he)).comp (map l z) = map f z ∧
      map l z (e zGen) = b (FreeGroup.of i) := by
  have hgen : map f z (e zGen) ≠ 1 := by
    obtain ⟨g,hg⟩ := ha
    obtain ⟨a,rfl⟩ := cyclic_generated e g
    exact fun h => hg (by rw [map_zpow,h,one_zpow])
  obtain ⟨H,hH,s,b,i,hi⟩ := hall basis (map f z (e zGen)) hgen
  obtain ⟨E,t,c,A,p,x,hx,hr,hd⟩ := B.classify_finite (f z) H hH
  have sub : (mapOfEq f (rfl : f z = f z)).range ≤ (p.πAt hx).range := by
    rw [Branched.map_of_rfl,hr]
    exact cyclic_range_le e _ _ (hi ▸ (b (FreeGroup.of i)).property)
  obtain ⟨l,hl,he,hb,hπ⟩ := p.embedding_lift f hf hx rfl sub
  subst x H
  rw [Branched.map_of_rfl,Branched.map_of_rfl] at hπ
  let r := MonoidHom.ofInjective (p.injectiveAt hx)
  refine ⟨E,t,c,A,p,l,he,s,b.trans r.symm,i,⟨_,hd⟩,hb,hπ,p.injectiveAt hx ?_⟩
  change ((p.πAt hx).comp (map l z)) (e zGen) = p.πAt hx (r.symm (b (FreeGroup.of i)))
  rw [hπ,← hi]
  exact (MonoidHom.apply_ofInjective_symm (p.injectiveAt hx) _).symm

end Brunnian.Classifying.Atlas
