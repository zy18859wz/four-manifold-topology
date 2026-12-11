import SurfaceConcordance.Labels
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.LocallyConstant.Basic

/-! A path construction of Definition 2.1. The projection is a continuous map
of actual spaces. The pointed subgroup is the image of the induced homomorphism.
The first two identities do not require the particular projection to be a cover. -/

namespace SurfaceConcordance

open CategoryTheory

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

section Groupoids

variable {C D : Type*} [Groupoid C] [Groupoid D] (F : C ⥤ D) {v u w : C}

/-- The loop walks out on the first path and back on the second. Endomorphism
multiplication in Mathlib composes paths in the opposite order to concatenation. -/
def loopFromPaths (a : v ⟶ u) (b : v ⟶ w) (e : F.obj u = F.obj w) : End (F.obj v) :=
  .of (F.map a ≫ eqToHom e ≫ inv (F.map b))

theorem loopLabel_independent (a a' : v ⟶ u) (b b' : v ⟶ w) (e : F.obj u = F.obj w) :
    label (F.mapEnd v).range (loopFromPaths F a b e) =
    label (F.mapEnd v).range (loopFromPaths F a' b' e) := by
  let l : End v := .of (b ≫ inv b')
  let r : End v := .of (a' ≫ inv a)
  apply DoubleCoset.eq.mpr
  refine ⟨F.mapEnd v l, ⟨l, rfl⟩, F.mapEnd v r, ⟨r, rfl⟩, ?_⟩
  apply End.ext
  simp [l, r, loopFromPaths, Category.assoc]

theorem loopLabel_swap (a : v ⟶ u) (b : v ⟶ w) (e : F.obj u = F.obj w) :
    label (F.mapEnd v).range (loopFromPaths F b a e.symm) =
    reverseLabel _ (label (F.mapEnd v).range (loopFromPaths F a b e)) := by
  rw [reverseLabel_mk]
  congr 1
  apply End.ext
  change _ = Groupoid.inv _
  simp [loopFromPaths]


theorem loopFromPaths_extend {u' w' : C} (a : v ⟶ u) (b : v ⟶ w)
    (c : u ⟶ u') (d : w ⟶ w') (e : F.obj u = F.obj w) (e' : F.obj u' = F.obj w')
    (agree : F.map c ≫ eqToHom e' = eqToHom e ≫ F.map d) :
    loopFromPaths F (a ≫ c) (b ≫ d) e' = loopFromPaths F a b e := by
  apply End.ext
  simp only [loopFromPaths, Functor.map_comp, IsIso.inv_comp, Category.assoc]
  rw [reassoc_of% agree]
  simp

end Groupoids

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] [PathConnectedSpace E]
variable (p : C(E, X)) (v : E)

/-- Basepoint and cover are part of the data. For the H-cover use v = x̂₀ and
identify the range here with the subgroup specified by the basing of the embedding. -/
abbrev pointedSubgroup := (FundamentalGroup.map p v).range

def fiberPairLabel (u w : E) (e : p u = p w) : Label (pointedSubgroup p v) :=
  label _ (loopFromPaths (FundamentalGroupoid.map p)
    (FundamentalGroupoid.fromPath ⟦PathConnectedSpace.somePath v u⟧)
    (FundamentalGroupoid.fromPath ⟦PathConnectedSpace.somePath v w⟧)
    (congrArg FundamentalGroupoid.mk e))

theorem fiberPairLabel_eq_of_paths {u w : E} (e : p u = p w) (a : Path v u) (b : Path v w) :
    fiberPairLabel p v u w e = label (pointedSubgroup p v)
      (loopFromPaths (FundamentalGroupoid.map p)
        (FundamentalGroupoid.fromPath ⟦a⟧) (FundamentalGroupoid.fromPath ⟦b⟧)
        (congrArg FundamentalGroupoid.mk e)) :=
  loopLabel_independent (FundamentalGroupoid.map p) _ (FundamentalGroupoid.fromPath ⟦a⟧) _
    (FundamentalGroupoid.fromPath ⟦b⟧) (congrArg FundamentalGroupoid.mk e)

theorem fiberPairLabel_swap {u w : E} (e : p u = p w) :
    fiberPairLabel p v w u e.symm = reverseLabel _ (fiberPairLabel p v u w e) :=
  loopLabel_swap (FundamentalGroupoid.map p)
    (FundamentalGroupoid.fromPath ⟦PathConnectedSpace.somePath v u⟧)
    (FundamentalGroupoid.fromPath ⟦PathConnectedSpace.somePath v w⟧) (congrArg FundamentalGroupoid.mk e)

theorem fiberPairLabel_self (u : E) :
    fiberPairLabel p v u u rfl = label (pointedSubgroup p v) 1 := by
  unfold fiberPairLabel
  congr 1
  apply End.ext
  change _ ≫ 𝟙 _ ≫ inv _ = 𝟙 _
  simp

/-- Along a path of pairs with coincident projections, the label is unchanged. -/
theorem fiberPairLabel_eq_of_joined {T : Type*} [TopologicalSpace T] (f g : C(T, E))
    (e : ∀ t, p (f t) = p (g t)) {s t : T} (joined : Joined s t) :
    fiberPairLabel p v (f t) (g t) (e t) = fiberPairLabel p v (f s) (g s) (e s) := by
  obtain ⟨c⟩ := joined
  let F := FundamentalGroupoid.map p
  let L := FundamentalGroupoid.map f
  let R := FundamentalGroupoid.map g
  let k := FundamentalGroupoid.fromPath ⟦c⟧
  have eqMaps : p.comp f = p.comp g := ContinuousMap.ext e
  have eqFun : L ⋙ F = R ⋙ F :=
    (FundamentalGroupoid.map_comp p f).symm.trans ((congrArg FundamentalGroupoid.map eqMaps).trans
        (FundamentalGroupoid.map_comp p g))
  let a := FundamentalGroupoid.fromPath ⟦PathConnectedSpace.somePath v (f s)⟧
  let b := FundamentalGroupoid.fromPath ⟦PathConnectedSpace.somePath v (g s)⟧
  have commute : F.map (L.map k) ≫ eqToHom (congrArg FundamentalGroupoid.mk (e t)) =
      eqToHom (congrArg FundamentalGroupoid.mk (e s)) ≫ F.map (R.map k) := by
    simpa only [eqToHom_app, Functor.comp_map] using (eqToHom eqFun).naturality k
  exact (loopLabel_independent F _ (a ≫ L.map k) _ (b ≫ R.map k) _).trans
    (congrArg (label _) (loopFromPaths_extend F a b (L.map k) (R.map k) _ _ commute))

/-- On a locally path-connected parameter space the fiber-pair label is locally constant. -/
theorem fiberPairLabel_locallyConstant {T : Type*} [TopologicalSpace T] [LocallyPathConnectedSpace T]
    (f g : C(T, E)) (e : ∀ t, p (f t) = p (g t)) :
    IsLocallyConstant (fun t => fiberPairLabel p v (f t) (g t) (e t)) := by
  apply (IsLocallyConstant.iff_exists_open _).mpr
  intro s
  exact ⟨pathComponent s, IsOpen.pathComponent s, mem_pathComponent_self s,
    fun _ h => fiberPairLabel_eq_of_joined p v f g e h⟩

/-- The parameter space itself need not be locally path-connected. Use sheets
over a common path-connected neighbourhood in the base. -/
theorem fiberPairLabel_locallyConstant_of_localHomeomorph [LocallyPathConnectedSpace X]
    (hp : IsLocalHomeomorph (p : E → X)) {T : Type*} [TopologicalSpace T]
    (f g : C(T, E)) (e : ∀ t, p (f t) = p (g t)) :
    IsLocallyConstant (fun t => fiberPairLabel p v (f t) (g t) (e t)) := by
  apply (IsLocallyConstant.iff_exists_open _).mpr
  intro t
  obtain ⟨A, hA, pA⟩ := hp (f t)
  obtain ⟨B, hB, pB⟩ := hp (g t)
  let U := A.target ∩ B.target
  have hu : p (f t) ∈ U := ⟨by rw [show p (f t) = A (f t) from congrFun pA _]; exact A.map_source hA,
    by rw [e t, show p (g t) = B (g t) from congrFun pB _]; exact B.map_source hB⟩
  let V := pathComponentIn U (p (f t))
  have hV : IsOpen V := (A.open_target.inter B.open_target).pathComponentIn _
  have ht : p (f t) ∈ V := mem_pathComponentIn_self hu
  letI : PathConnectedSpace V := isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_pathComponentIn hu)
  have sub : V ⊆ U := pathComponentIn_subset
  let L : C(V,E) := ⟨fun x => A.symm x,
    continuousOn_iff_continuous_domRestrict.mp (A.continuousOn_symm.mono fun _ h => (sub h).1)⟩
  let R : C(V,E) := ⟨fun x => B.symm x,
    continuousOn_iff_continuous_domRestrict.mp (B.continuousOn_symm.mono fun _ h => (sub h).2)⟩
  have ep (x : V) : p (L x) = p (R x) :=
    (congrFun pA _).trans ((A.right_inv (sub x.prop).1).trans
      ((B.right_inv (sub x.prop).2).symm.trans (congrFun pB _).symm))
  let N := f ⁻¹' A.source ∩ g ⁻¹' B.source ∩ (p.comp f) ⁻¹' V
  have hn : IsOpen N := ((A.open_source.preimage f.continuous).inter
    (B.open_source.preimage g.continuous)).inter (hV.preimage (p.comp f).continuous)
  have tn : t ∈ N := ⟨⟨hA,hB⟩,ht⟩
  let proj (s : T) (hs : s ∈ N) : V := ⟨p (f s), hs.2⟩
  have projL (s : T) (hs : s ∈ N) : L (proj s hs) = f s := by
    change A.symm (p (f s)) = f s
    rw [congrFun pA _]; exact A.left_inv hs.1.1
  have projR (s : T) (hs : s ∈ N) : R (proj s hs) = g s := by
    change B.symm (p (f s)) = g s
    rw [e s, congrFun pB _]; exact B.left_inv hs.1.2
  refine ⟨N, hn, tn, fun s hs => ?_⟩
  have hst := fiberPairLabel_eq_of_joined p v L R ep
    (PathConnectedSpace.joined (proj t tn) (proj s hs))
  simpa only [projL, projR] using hst

/-- For a covering projection, the identity label detects equality in the fiber. -/
theorem fiberPairLabel_identity_iff (cov : IsCoveringMap (p : E → X)) {u w : E} (e : p u = p w) :
    fiberPairLabel p v u w e = label (pointedSubgroup p v) 1 ↔ u = w := by
  constructor
  · intro h
    let F := FundamentalGroupoid.map p
    let a := FundamentalGroupoid.fromPath ⟦PathConnectedSpace.somePath v u⟧
    let b := FundamentalGroupoid.fromPath ⟦PathConnectedSpace.somePath v w⟧
    have hm := (label_identity_iff (pointedSubgroup p v) _).mp h
    obtain ⟨l, hl⟩ := hm
    have hk : F.map l.asHom = F.map a ≫ eqToHom (congrArg FundamentalGroupoid.mk e) ≫
        inv (F.map b) := congrArg End.asHom hl
    let b' := l.asHom ≫ b
    have hd : F.map a = F.map b' ≫ eqToHom (congrArg FundamentalGroupoid.mk e.symm) := by
      rw [show F.map b' = F.map l.asHom ≫ F.map b from F.map_comp _ _, hk]
      simp
    have hd' : a.map p = (b'.map p).cast rfl e := by
      rw [← FundamentalGroupoid.conj_eqToHom]
      rw [eqToHom_refl, Category.id_comp]
      exact hd
    let U : (p : E → X) ⁻¹' {p w} := ⟨u, e⟩
    let W : (p : E → X) ⁻¹' {p w} := ⟨w, rfl⟩
    let V : (p : E → X) ⁻¹' {p v} := ⟨v, rfl⟩
    have hU : cov.monodromy (b'.map p) V = U :=
      cov.monodromy_eq_of_map_eq a hd'
    have hW : cov.monodromy (b'.map p) V = W := cov.monodromy_map b'
    exact congrArg Subtype.val (hU.symm.trans hW)
  · rintro rfl
    exact fiberPairLabel_self p v u

end

end SurfaceConcordance
