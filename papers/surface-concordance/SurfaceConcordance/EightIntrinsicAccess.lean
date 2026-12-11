import SurfaceConcordance.MoveComponent

/-! Arbitrary access. The argument works even for any loop in the
tube with a nontrivial coset after access through the marked surface. -/
noncomputable section
namespace SurfaceConcordance.Band.Intrinsic
open Geometric Set Topology Manifold Filter
open scoped Manifold ContDiff Classical
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {S X W E : Type*} [TopologicalSpace S] [TopologicalSpace X]
  [TopologicalSpace W] [TopologicalSpace E] {f : C(S,X)} {x : W}

/-- Follow the initial base path, any path on the marked surface,
any loop in the given subset, and then the reverse access. -/
def Through (i : C(X,W)) (f : C(S,X)) (s : S) (a : Path x (i (f s)))
    (K : Set X) (t : FundamentalGroup W x) : Prop :=
  ∃ (z : S) (η : Path s z) (r : Path (i (f z)) (i (f z))),
    (∀ u,r u ∈ i '' K) ∧
    let k := a.trans (η.map (i.comp f).continuous)
    t = basedLoop (k.trans r) k

theorem Through.mono {i : C(X,W)} {s : S} {a : Path x (i (f s))}
    {t : FundamentalGroup W x} {K L : Set X} (h : Through i f s a K t) (sub : K ⊆ L) :
    Through i f s a L t := by
  obtain ⟨z,η,r,hr,eq⟩ := h
  exact ⟨z,η,r,fun u => image_mono sub (hr u),eq⟩

variable [ChartedSpace (Euc 2) S] [ChartedSpace (Euc 4) X]
    {P : Patch f} (i : C(X,W)) (hi : IsOpenEmbedding i)

include hi in
theorem loop_lift (sm : P.Smooth) (b : Chart) {w : W} (h : i (P.P b) = w)
    (r : Path w w) (hr : ∀ z,r z ∈ i '' range P.P) :
    ∃ l : C(I,Chart), l 0 = b ∧ (∀ z, i (P.P (l z)) = r z) ∧ (l 1 = b ∨ l 1 = deck b) := by
  let A := i.comp P.P
  have sub (z) : r z ∈ range A := by
    obtain ⟨_,⟨p,rfl⟩,e⟩ := hr z
    exact ⟨p,e⟩
  let R : C(I,↥(range A)) := ⟨fun z => ⟨r z,sub z⟩,r.continuous.subtype_mk sub⟩
  have init : R 0 = rangeFactorization A b := Subtype.ext (r.source.trans h.symm)
  have cv := P.chart_cover sm i hi
  let l := cv.liftPath R b init
  have pr (z) : i (P.P (l z)) = r z :=
    congrArg Subtype.val (congrFun (cv.liftPath_lifts R b init) z)
  exact ⟨l,cv.liftPath_zero R b init,pr,
    (P.fibers b (l 1)).mp (hi.injective (h.trans (r.target.symm.trans (pr 1).symm)))⟩

variable (p : C(E,W)) (hp : IsCoveringMap (p : E → W))
    (v : E) (s : S) (a : Path (p v) (i (f s)))
    (F : C(S,E)) (hf : (p : E → W) ∘ F = i.comp f)
    (start : F s = (preferredPoint p hp v (i.comp f) s a).val)
    [PathConnectedSpace E]

include hi start in
theorem access_label (sm : P.Smooth) (t : FundamentalGroup W (p v))
    (access : Through i f s a (range P.P) t) (non : t ∉ pointedSubgroup p v) :
    fiberPairLabel p v (P.tubeLift i p hp F hf (center half))
      (P.tubeLift i p hp F hf (center 0)) (P.close i p hp F hf) =
    label (pointedSubgroup p v) t := by
  obtain ⟨z,η,r,hr,rfl⟩ := access
  have zh : f z ∈ range P.P := by
    obtain ⟨y,hy,eq⟩ := hr 0
    exact (hi.injective (eq.trans r.source)) ▸ hy
  obtain ⟨y,rfl⟩ := P.clean z zh
  let b := Patch.base y
  have ez : i (P.P b) = i (f (P.j y)) := congrArg i (P.initial y).symm
  obtain ⟨l,l0,proj,final⟩ := loop_lift i hi sm b ez r hr
  let init := hp.liftPath a v a.source
  have pa : (p : E → W) ∘ init = a := hp.liftPath_lifts _ _ _
  have fst : init 0 = v := hp.liftPath_zero _ _ _
  have last : init 1 = F s := (hp.monodromy_eq_apply_one (γ:=a) (e:=⟨v,rfl⟩)
    (Γ:=init) pa fst).symm.trans start.symm
  let α : Path v (F s) := ⟨init,fst,last⟩
  let β := α.trans (η.map F.continuous)
  have pb : ∀ z, p (β z) = (a.trans (η.map (i.comp f).continuous)) z :=
    trans_proj p (k:=α) (l:=η.map F.continuous) (fun z => congrFun pa z)
      (fun z => congrFun hf (η z))
  let Q := P.tubeLift i p hp F hf
  let R : Path (F (P.j y)) (Q (l 1)) :=
    ⟨Q.comp l,(congrArg Q l0).trans (P.at_edge i p hp F hf y),rfl⟩
  have pr (z : I) : p (R z) = r z := (P.tube_proj i p hp F hf _).trans (proj z)
  have qeq : p (Q (l 1)) = p (F (P.j y)) := (pr 1).trans (r.target.trans (congrFun hf _).symm)
  have lab := project_label p qeq (β.trans R) β _ _ (trans_proj p pb pr) pb
  refine Eq.trans ?_ lab
  rcases final with h|h
  · exfalso
    apply non
    apply (label_identity_iff _ _).mp
    rw [← lab]
    exact (fiberPairLabel_identity_iff p v hp qeq).mpr
      ((congrArg Q h).trans (P.at_edge i p hp F hf y))
  let V : C(Chart,E) := ⟨Q ∘ deck,Q.continuous.comp (by unfold deck; fun_prop)⟩
  have ep (q) : p (V q) = p (Q q) :=
    (P.tube_proj i p hp F hf (deck q)).trans ((congrArg i
      ((P.fibers q _).mpr (.inr rfl)).symm).trans (P.tube_proj i p hp F hf q).symm)
  have same := fiberPairLabel_eq_of_joined p v V Q ep (PathConnectedSpace.joined b (center 0))
  have ea : V (center 0) = Q (center half) := congrArg Q (by simp [deck,center])
  have eb : V b = Q (l 1) := congrArg Q h.symm
  have ec : Q b = F (P.j y) := P.at_edge i p hp F hf y
  have transport {a b c d : E} (ex : a = c) (ey : b = d)
      (q : p a = p b) (k : p c = p d) : fiberPairLabel p v a b q = fiberPairLabel p v c d k := by
    subst c d
    rfl
  exact (transport ea.symm rfl _ _).trans (same.trans (transport eb ec _ _))

end SurfaceConcordance.Band.Intrinsic
