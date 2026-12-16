module

public import Brunnian.Atlas.CoverBasic

/-!
# Pointed smooth lifts and uniqueness of connected covers

The subgroup criterion gives a lift through a chosen point. Both
the equation of maps and the equation on fundamental groups are
literal equalities. Equality of the marked subgroups characterizes
the unique pointed diffeomorphism between connected covers.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Classifying.Atlas
open Set Function FundamentalGroup

variable {n m k : ℕ} {E F G : Type}
    [TopologicalSpace E] [TopologicalSpace F] [TopologicalSpace G]
    {A : Atlas n E} {B : Atlas m F} {D : Atlas k G}
    {x : E} {y : F} {z : G}

/-- Naturality with all point equalities visible. -/
theorem map_of_lift {p : C(E,F)} {f : C(G,F)} {l : C(G,E)}
    (he : p.comp l = f) (hl : l z = x) (hx : p x = y) (hz : f z = y) :
    (mapOfEq p hx).comp (mapOfEq l hl) = mapOfEq f hz := by
  subst f x y
  rw [Branched.map_of_rfl,Branched.map_of_rfl,Branched.map_of_rfl]
  exact MonoidHom.ext (Matched.action_comp l p z)

theorem Diffeomorphism.bijective_loops {l : C(G,E)}
    (h : D.Diffeomorphism A l univ univ) (hl : l z = x) :
    Bijective (mapOfEq l hl) := by
  subst x
  rw [Branched.map_of_rfl]
  exact (Matched.via h.homeo z).bijective

namespace Covering
variable (p : A.Covering B) [ConnectedSpace G]

theorem unique {l u : C(G,E)} (he : p.f.comp l = p.f.comp u) (hu : l z = u z) :
    l = u :=
  DFunLike.coe_injective (p.cover.eq_of_comp_eq l.continuous u.continuous
    (congrArg DFunLike.coe he) z hu)

theorem smooth_lift (f : C(G,F)) (hf : D.Smooth B f univ)
    (hx : p.f x = y) (hz : f z = y)
    (hr : (mapOfEq f hz).range ≤ (p.πAt hx).range) :
    ∃ (l : C(G,E)) (hl : l z = x), p.f.comp l = f ∧ D.Smooth A l univ ∧
      (p.πAt hx).comp (mapOfEq l hl) = mapOfEq f hz := by
  let _ := D.path
  let _ := D.locally_path
  have sub : (map f z).range ≤ (p.πAt (hx.trans hz.symm)).range := by
    cases hz
    rw [Branched.map_of_rfl] at hr
    exact hr
  obtain ⟨l,hl,he⟩ := (p.cover.existsUnique_continuousMap_lifts_of_range_le
    (hx.trans hz.symm) sub).exists
  have he' : p.f.comp l = f := ContinuousMap.ext (congrFun he)
  exact ⟨l,hl,he',p.localDiff.smooth_lift l.continuous.continuousOn
    (hf.congr (fun w _ => congrFun he w)),map_of_lift he' hl hx hz⟩

theorem embedding_lift (f : C(G,F)) (hf : D.Embedding B f univ univ)
    (hx : p.f x = y) (hz : f z = y)
    (hr : (mapOfEq f hz).range ≤ (p.πAt hx).range) :
    ∃ (l : C(G,E)) (hl : l z = x), p.f.comp l = f ∧ D.Embedding A l univ univ ∧
      (p.πAt hx).comp (mapOfEq l hl) = mapOfEq f hz := by
  obtain ⟨l,hl,he,_,hπ⟩ := p.smooth_lift f hf.smooth hx hz hr
  exact ⟨l,hl,he,p.localDiff.embedding_lift l.continuous.continuousOn hf
    (fun w _ => congrArg (fun g : C(G,F) => g w) he),hπ⟩

/-- The lifting criterion in the category of smooth embeddings. -/
theorem embedding_lift_iff (f : C(G,F)) (hf : D.Embedding B f univ univ)
    (hx : p.f x = y) (hz : f z = y) :
    (mapOfEq f hz).range ≤ (p.πAt hx).range ↔
      ∃! l : C(G,E), l z = x ∧ p.f.comp l = f ∧ D.Embedding A l univ univ := by
  constructor
  · intro hr
    obtain ⟨l,hl,he,hb,_⟩ := p.embedding_lift f hf hx hz hr
    exact ⟨l,⟨hl,he,hb⟩,fun u hu =>
      p.unique (hu.2.1.trans he.symm) (hu.1.trans hl.symm)⟩
  · rintro ⟨l,⟨hl,he,_⟩,_⟩ _ ⟨g,rfl⟩
    exact ⟨_,DFunLike.congr_fun (map_of_lift he hl hx hz) g⟩

/-- Pointed classification requires no finiteness or normality. -/
theorem same_subgroup_iff [ConnectedSpace E] (q : D.Covering B)
    (hx : p.f x = y) (hz : q.f z = y) :
    (q.πAt hz).range = (p.πAt hx).range ↔
      ∃! l : C(G,E), l z = x ∧ p.f.comp l = q.f ∧ D.Diffeomorphism A l univ univ := by
  constructor
  · intro hr
    obtain ⟨l,hl,he,sl,_⟩ := p.smooth_lift q.f q.localDiff.smooth hx hz hr.le
    obtain ⟨u,hu,hf,su,_⟩ := q.smooth_lift p.f p.localDiff.smooth hz hx hr.ge
    have left : LeftInverse u l := by
      have eq : u.comp l = ContinuousMap.id G := by
        apply q.unique (z := z)
        · exact (congrArg (fun w : C(E,F) => w.comp l) hf).trans he
        · exact (congrArg u hl).trans hu
      exact fun w => congrArg (fun v : C(G,G) => v w) eq
    have right : RightInverse u l := by
      have eq : l.comp u = ContinuousMap.id E := by
        apply p.unique (z := x)
        · exact (congrArg (fun w : C(G,F) => w.comp u) he).trans hf
        · exact (congrArg l hu).trans hl
      exact fun w => congrArg (fun v : C(E,E) => v w) eq
    exact ⟨l,⟨hl,he,⟨⟨mapsTo_univ _ _,sl,u,fun w _ => left w,
      su.mono (subset_univ _)⟩,surjOn_univ.mpr right.surjective⟩⟩,
      fun v hv => p.unique (hv.2.1.trans he.symm) (hv.1.trans hl.symm)⟩
  · rintro ⟨l,⟨hl,he,hd⟩,_⟩
    have eq := map_of_lift he hl hx hz
    have ho := (hd.bijective_loops hl).2
    ext g
    constructor
    · rintro ⟨w,rfl⟩
      exact ⟨_,DFunLike.congr_fun eq w⟩
    · rintro ⟨w,rfl⟩
      obtain ⟨a,rfl⟩ := ho w
      exact ⟨a,(DFunLike.congr_fun eq a).symm⟩

end Covering
end Brunnian.Classifying.Atlas
