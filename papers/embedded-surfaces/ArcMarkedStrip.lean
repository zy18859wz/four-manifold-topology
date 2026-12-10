import ArcMarkedProperPath
import EmbeddedSurfaces.Topology.FourEdgeCircle

/-! Extend an outer embedded spanning arc across the two spare collar
strips. Height supplies injectivity even for angular paths of arbitrary winding. -/
noncomputable section
open Set Function Topology ContinuousMap OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen unitInterval
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 3000000
namespace EmbeddedSurfaces.Geometry.Rim.History.ArcMarked.Strip
open Labels RimIncidence
variable {S : ClosedOriented 2} (A : Site S) (conn : IsPathConnected (range (AnnularCut.core A.cylinder))ᶜ)
local notation "D" => A.cutoff.d+1
local notation "P" => A.nativeCover conn
variable {R : ℝ} (wide : A.cutoff.d+1<R) {θ φ : Circle}

private def ray (a b : ℝ) : Path a b where
  toFun t:=a+t.val*(b-a)
  continuous_toFun:=by fun_prop
  source':=by simp
  target':=by simp

private def leg {z : Circle} (q : Path 1 z) (a b : ℝ) : Path (A.cylinder (1,a)) (A.cylinder (z,b)) :=
  (q.prod (ray a b)).map A.cylinder.continuous

private theorem leg_inj {z : Circle} (q : Path 1 z) (a b : ℝ) (ne : a≠b) : Injective (leg A q a b) := by
  intro t s e
  have h:=congrArg Prod.snd (A.cylinder_open.injective e)
  change a+t.val*(b-a)=a+s.val*(b-a) at h
  exact Subtype.ext (mul_right_cancel₀ (sub_ne_zero.mpr ne.symm) (add_left_cancel h))

private theorem radial_plane :
    radial A conn=(.mk ((Path.refl (1:Circle)).prod (ray (-A.cutoff.d-1) (D))) : Arrow _ _).map A.cylinder := by
  let j:=(axis A)
  let l:=(Path.refl (1:Circle)).prod (ray (-A.cutoff.d-1) (D))
  have l₀ : ∀t,l.map A.cylinder.continuous t∈range j:=fun t=>⟨_,rfl⟩
  have h:=radial_return A conn (l.map A.cylinder.continuous).symm (fun t=>l₀ (unitInterval.symm t))
  change ((.mk l : Arrow _ _).map A.cylinder).symm=(radial A conn).symm at h
  exact (rev_rev (radial A conn)).symm.trans ((congrArg Path.Homotopic.Quotient.symm h.symm).trans (rev_rev _))

private def lifted (m : Path (A.cylinder (θ,-R)) (A.cylinder (φ,R))) (hm : ∀ t,m t∈range A.cylinder) :
    Path (θ,-R) (φ,R) :=
  let e:=A.cylinder_open.isEmbedding.toHomeomorph
  ((restrictPath m (range A.cylinder) hm).map e.symm.continuous).cast
    (e.eq_symm_apply.mpr (Subtype.ext rfl)) (e.eq_symm_apply.mpr (Subtype.ext rfl))

private theorem along (m : Path (A.cylinder (θ,-R)) (A.cylinder (φ,R))) (hm : ∀ t,m t∈range A.cylinder) :
    (lifted A m hm).map A.cylinder.continuous=m := by
  ext t
  exact congrArg Subtype.val (A.cylinder_open.isEmbedding.toHomeomorph.apply_symm_apply ⟨m t,hm t⟩)

private def angularPlus (k : Path 1 θ) (m : Path (A.cylinder (θ,-R)) (A.cylinder (φ,R))) (hm : ∀ t,m t∈range A.cylinder) :
    Path 1 φ:= k.trans ((lifted A m hm).map continuous_fst)

private theorem path_eq (k : Path 1 θ) (m : Path (A.cylinder (θ,-R)) (A.cylinder (φ,R))) (hm : ∀ t,m t∈range A.cylinder) :
    (.mk (leg A k (-A.cutoff.d-1) (-R)) : Arrow _ _).symm ▷ radial A conn ▷
      .mk (leg A (angularPlus A k m hm) (D) R)=.mk m := by
  let l:=k.prod (ray (-A.cutoff.d-1) (-R))
  let r:=(angularPlus A k m hm).prod (ray (D) R)
  let t:=(Path.refl (1:Circle)).prod (ray (-A.cutoff.d-1) (D))
  have h : (.mk l : Arrow _ _).symm ▷ .mk t ▷ .mk r=.mk (lifted A m hm) := by
    let s:=(.mk l : Arrow _ _).symm ▷ .mk t ▷ .mk r
    have eq₁ : Path.Homotopic.projLeft s=Path.Homotopic.projLeft (.mk (lifted A m hm) : Arrow _ _) := by
      change ((.mk l : Arrow _ _).symm ▷ .mk t ▷ .mk r).map ContinuousMap.fst=_
      rw [map_trans,map_trans,map_rev]
      change (.mk k : Arrow _ _).symm ▷ .refl _ ▷ (.mk k ▷ (.mk (lifted A m hm) : Arrow _ _).map ContinuousMap.fst)=_
      simp
      rfl
    have eq₂ : Path.Homotopic.projRight s=Path.Homotopic.projRight (.mk (lifted A m hm) : Arrow _ _) := Subsingleton.elim .. 
    exact (Path.Homotopic.prod_projLeft_projRight s).symm.trans
      ((congrArg₂ Path.Homotopic.prod eq₁ eq₂).trans (Path.Homotopic.prod_projLeft_projRight _))
  have e:=congrArg (fun q=>q.map A.cylinder) h
  rw [map_trans,map_trans,map_rev] at e
  rw [radial_plane]
  exact e.trans (congrArg Path.Homotopic.Quotient.mk (along A m hm))

private theorem third_meet {X : Type} [TopologicalSpace X] {a b c d : X}
    (l : Path a b) (m : Path b c) (n : Path c d)
    (lm : ∀ t u,l t≠n u) (mn : ∀ t u,m t=n u→t=1 ∧ u=0) :
    ∀ t u,(l.trans m) t=n u→t=1 ∧ u=0 := by
  intro t u h;rw [Path.trans_apply] at h
  split_ifs at h with hl
  · exact False.elim (lm _ _ h)
  · obtain ⟨t',v⟩:=mn _ _ h
    have e:=congrArg Subtype.val t';change 2*t.val-1=1 at e
    exact ⟨Subtype.ext (by change t.val=1;linarith),v⟩

include wide in
/-- In a fixed inner collar, take a larger level ±R. The supplied arc from
one outer bank to the other is embedded and avoids the open strip. The
return can be any path in the entire annulus, including angular winding.
The constructed spanning path in the compact cut is embedded, proper, and
has the exact free-loop class of the original crossing and return. -/
theorem extend (m a : Path (A.cylinder (θ,-R)) (A.cylinder (φ,R))) (hm : ∀t,m t∈range A.cylinder)
    (emb : Injective a) (out : ∀t, a t∉A.cylinder '' (univ ×ˢ Ioo (-R) R)) :
    ∃ s : Path (bank A false) (bank A true),IsEmbedding s ∧
      (∀ t : I,0<(t:ℝ)→(t:ℝ)<1→(s t).val∉AnnularCut.removed A.cylinder (D)) ∧
      freeClass (.mk (m.trans a.symm))=freeClass (toPathClass (circuit A conn (openSpan A conn s))) := by
  let k:=PathConnectedSpace.somePath (1:Circle) θ
  let j:=angularPlus A k m hm
  let l:=leg A k (-A.cutoff.d-1) (-R)
  let r:=leg A j (D) R
  have hD : 0<D:=by linarith [A.cutoff.hd]
  have neg (t:I) : (ray (-A.cutoff.d-1) (-R) t)≤ -A.cutoff.d-1 := by
    change -A.cutoff.d-1+t.val*(-R-(-A.cutoff.d-1))≤_
    nlinarith [mul_nonpos_of_nonneg_of_nonpos t.property.1 (show -R-(-A.cutoff.d-1)≤0 by linarith)]
  have pos (t:I) : D≤ray (D) R t := by
    change _≤A.cutoff.d+1+t.val*(R-(A.cutoff.d+1));nlinarith [mul_nonneg t.property.1 (sub_nonneg.mpr wide.le)]
  have boundL (t:I) (p : (t:ℝ)<1) : -R<ray (-A.cutoff.d-1) (-R) t := by
    change -R< -A.cutoff.d-1+t.val*(-R-(-A.cutoff.d-1))
    nlinarith [mul_pos (sub_pos.mpr p) (show 0<R-(A.cutoff.d+1) by linarith)]
  have boundR (t:I) (p : (t:ℝ)<1) : ray (D) R t<R := by
    change A.cutoff.d+1+t.val*(R-(A.cutoff.d+1))<R
    nlinarith [mul_pos (sub_pos.mpr p) (sub_pos.mpr wide)]
  have lr (t u : I) : l t≠r u := by
    intro e;have eqn:=congrArg Prod.snd (A.cylinder_open.injective e)
    change ray (-A.cutoff.d-1) (-R) t=ray (D) R u at eqn
    linarith [neg t,pos u]
  have la (t u : I) (e : l t=a u) : t=1 ∧ u=0 := by
    have ht : t=1 := by
      by_contra ne
      have small:=boundL t (lt_of_le_of_ne t.property.2 (fun h=>ne (Subtype.ext h)))
      exact out u ⟨(k t,ray (-A.cutoff.d-1) (-R) t),⟨mem_univ _,small,by linarith [neg t]⟩,e⟩
    subst t
    exact ⟨rfl,emb (e.symm.trans (l.target.trans a.source.symm))⟩
  have ra (t u : I) (e : r t=a u) : t=1 ∧ u=1 := by
    have ht : t=1 := by
      by_contra ne
      have small:=boundR t (lt_of_le_of_ne t.property.2 (fun h=>ne (Subtype.ext h)))
      exact out u ⟨(j t,ray (D) R t),⟨mem_univ _,by linarith [pos t],small⟩,e⟩
    subst t
    exact ⟨rfl,emb (e.symm.trans (r.target.trans a.target.symm))⟩
  have ar (t u : I) (e : a t=r.symm u) : t=1 ∧ u=0 := by
    obtain ⟨h,q⟩:=ra (unitInterval.symm u) t e.symm
    exact ⟨q,by simpa using congrArg unitInterval.symm h⟩
  let b:=(l.trans a).trans r.symm
  have injL:=leg_inj A k (-A.cutoff.d-1) (-R) (by linarith)
  have injR:=leg_inj A j (D) R wide.ne
  have inj : Injective b:=FourEdgeCircle.join (FourEdgeCircle.join injL emb la) (injR.comp unitInterval.symm_bijective.injective)
    (third_meet l a r.symm (fun t u=>lr t (unitInterval.symm u)) ar)
  have each (t:I) : b t∈range l ∪ range a ∪ range r := by
    have h : b t∈range b:=mem_range_self t
    rw [show range b=range (l.trans a) ∪ range r.symm from Path.trans_range ..,Path.trans_range] at h
    rcases h with h|⟨v,e⟩
    · exact Or.inl h
    · exact Or.inr ⟨unitInterval.symm v,e⟩
  have lands (t:I) : b t∈compactCut A := by
    rintro ⟨p,hp,h⟩
    rcases each t with (⟨v,e⟩|⟨v,e⟩)|⟨v,e⟩
    · have eqn:=congrArg Prod.snd (A.cylinder_open.injective (h.trans e.symm))
      change p.2=ray (-A.cutoff.d-1) (-R) v at eqn;linarith [hp.2.1,neg v]
    · exact out v ⟨p,⟨hp.1,by linarith [hp.2.1],by linarith [hp.2.2]⟩,h.trans e.symm⟩
    · have eqn:=congrArg Prod.snd (A.cylinder_open.injective (h.trans e.symm))
      change p.2=ray (D) R v at eqn;linarith [hp.2.2,pos v]
  let s : Path (bank A false) (bank A true):=restrictPath b (compactCut A) lands
  refine ⟨s,(s.continuous.isClosedEmbedding (fun _ _ h=>inj (congrArg Subtype.val h))).isEmbedding,?_,?_⟩
  · intro t lo hi
    rintro ⟨p,hp,h⟩
    change A.cylinder p=b t at h
    rcases each t with (⟨v,e⟩|⟨v,e⟩)|⟨v,e⟩
    · have eqn:=congrArg Prod.snd (A.cylinder_open.injective (h.trans e.symm))
      change p.2= -A.cutoff.d-1+v.val*(-R-(-A.cutoff.d-1)) at eqn
      have vz : v=0 := Subtype.ext (by change v.val=0;by_contra ne;have vp:=lt_of_le_of_ne v.property.1 (Ne.symm ne); nlinarith [hp.2.1,mul_pos vp (sub_pos.mpr wide)])
      subst v
      have t0:=inj (e.symm.trans (l.source.trans b.source.symm))
      exact lo.ne' (congrArg Subtype.val t0)
    · exact out v ⟨p,⟨hp.1,by linarith [hp.2.1],by linarith [hp.2.2]⟩,h.trans e.symm⟩
    · have eqn:=congrArg Prod.snd (A.cylinder_open.injective (h.trans e.symm))
      change p.2=A.cutoff.d+1+v.val*(R-(A.cutoff.d+1)) at eqn
      have vz : v=0 := Subtype.ext (by change v.val=0;by_contra ne;have vp:=lt_of_le_of_ne v.property.1 (Ne.symm ne);nlinarith [hp.2.2,mul_pos vp (sub_pos.mpr wide)])
      subst v
      have t1:=inj (e.symm.trans (r.source.trans b.target.symm))
      exact hi.ne (congrArg Subtype.val t1)
  · have path:=path_eq A conn k m hm
    have rebase:=freeClass_whisker (.mk l) (.mk (m.trans a.symm))
    rw [←rebase,Path.Homotopic.Quotient.mk_trans,←path]
    change _=freeClass (radial A conn ▷ (.mk b : Arrow _ _).symm)
    simp [b,rev_trans,Path.Homotopic.Quotient.trans_assoc,l,r,j]

end EmbeddedSurfaces.Geometry.Rim.History.ArcMarked.Strip
#print axioms EmbeddedSurfaces.Geometry.Rim.History.ArcMarked.Strip.extend
