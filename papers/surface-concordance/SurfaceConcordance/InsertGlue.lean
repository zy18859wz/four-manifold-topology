import SurfaceConcordance.InsertInputs

/-! Actual maps and lifts for a pinch of the embedded cylinder. -/
noncomputable section
namespace SurfaceConcordance.Sphere
open Set Filter Topology Geometric SpatialCount
open scoped Manifold ContDiff Classical
variable {S X E : Type*} [TopologicalSpace S] [ChartedSpace (Euc 2) S]
    [TopologicalSpace X] [TopologicalSpace E]
    {T : Type} [TopologicalSpace T] [ChartedSpace (Euc 3) T]
    {c : Chart T} (P : Pinch S c) (f : C(S,X)) (b : C(T,X × I))
    (hb : b c.pole = (f P.x.1,P.x.2))

def cylinder (f : C(S,X)) : C(S × I,X × I) :=
  (f.comp ContinuousMap.fst).prodMk ContinuousMap.snd

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace Pinch

theorem middle (u : S × I) (hu : u ∈ closure P.j.source) : 0 < u.2 ∧ u.2 < 1 := by
  have h := (P.collapse u).mpr hu
  constructor
  · apply lt_of_le_of_ne (bot_le : (0:I) ≤ u.2)
    intro he
    have e : P.d u = (u.1,0) := by rw [show u = (u.1,0) from Prod.ext rfl he.symm]; exact P.bottom.self_of_nhds _
    exact P.ht.1.ne (congrArg Prod.snd (e.symm.trans h))
  · apply lt_of_le_of_ne (le_top : u.2 ≤ (1:I))
    intro he
    have e : P.d u = (u.1,1) := by rw [show u = (u.1,1) from Prod.ext rfl he]; exact P.top.self_of_nhds _
    exact P.ht.2.ne (congrArg Prod.snd (h.symm.trans e))

theorem away_zero (u : S × I) (eq : u.2 = 0) : u ∉ P.j.source :=
  fun h => (P.middle u (subset_closure h)).1.ne eq.symm

theorem away_one (u : S × I) (eq : u.2 = 1) : u ∉ P.j.source :=
  fun h => (P.middle u (subset_closure h)).2.ne eq

theorem from_source {Y : Type*} [TopologicalSpace Y] (a : C(S × I,Y)) (g : C(T,Y))
    (e : g c.pole = a P.x) {u : S × I} (hu : u ∈ P.j.source) :
    P.glue a g e u = g (P.j u) := by
  simp only [glue,ContinuousMap.coe_mk,if_pos hu,P.same u hu]

theorem from_outer {Y : Type*} [TopologicalSpace Y] (a : C(S × I,Y)) (g : C(T,Y))
    (e : g c.pole = a P.x) {u : S × I} (hu : u ∉ P.j.source) :
    P.glue a g e u = a (P.d u) := by
  simp only [glue,ContinuousMap.coe_mk,if_neg hu]

variable (int : ∀ z, 0 < (b z).2 ∧ (b z).2 < 1)

def inserted (int : ∀ z, 0 < (b z).2 ∧ (b z).2 < 1) : Track f f where
  map := P.glue (cylinder f) b hb
  bottom := by
    filter_upwards [P.bottom,gt_mem_nhds P.ht.1] with t ht le s
    have no : (s,t) ∉ P.j.source := by
      intro h
      exact le.ne (congrArg Prod.snd ((ht s).symm.trans ((P.collapse _).mpr (subset_closure h))))
    rw [P.from_outer _ _ _ no,ht]
    rfl
  top := by
    filter_upwards [P.top,lt_mem_nhds P.ht.2] with t ht le s
    have no : (s,t) ∉ P.j.source := by
      intro h
      exact le.ne (congrArg Prod.snd (((P.collapse _).mpr (subset_closure h)).symm.trans (ht s)))
    rw [P.from_outer _ _ _ no,ht]
    rfl
  interior := by
    intro s t lo hi
    by_cases h : (s,t) ∈ P.j.source
    · rw [P.from_source _ _ _ h]
      exact int _
    · rw [P.from_outer _ _ _ h]
      exact P.interior _ lo hi

variable (p : C(E,X)) (hp : IsCoveringMap (p : E → X))
    (F : C(S,E)) (hf : (p : E → X) ∘ F = f)
    (L : C(T,E)) (proj : ∀ z, p (L z) = (b z).1) (pole : L c.pole = F P.x.1)

include pole proj in
theorem lift_eq :
    (P.inserted f b hb int).liftFrom p hp F hf =
      P.glue (F.comp ContinuousMap.fst) L pole := by
  symm
  apply Track.liftFrom_unique
  · intro u
    change p _ = (P.glue (cylinder f) b hb u).1
    by_cases h : u ∈ P.j.source
    · rw [P.from_source _ _ _ h,P.from_source _ _ _ h,proj]
    · rw [P.from_outer _ _ _ h,P.from_outer _ _ _ h]
      exact congrFun hf _
  · intro s
    rw [P.from_outer _ _ _ (P.away_zero (s,0) rfl),P.bottom.self_of_nhds]
    rfl

include pole proj in
theorem terminal : (P.inserted f b hb int).terminalLift p hp F hf = F := by
  ext s
  change (P.inserted f b hb int).liftFrom p hp F hf (s,1) = F s
  rw [P.lift_eq f b hb int p hp F hf L proj pole,P.from_outer _ _ _ (P.away_one (s,1) rfl),
    P.top.self_of_nhds]
  rfl

theorem center (single : ∀ z, b z = (f P.x.1,P.x.2) → z = c.pole)
    (fi : Function.Injective f) (z : S × I)
    (he : (P.inserted f b hb int).map z = (f P.x.1,P.x.2)) :
    (P.glue (F.comp ContinuousMap.fst) L pole) z = F P.x.1 := by
  change P.glue (cylinder f) b hb z = _ at he
  by_cases h : z ∈ P.j.source
  · rw [P.from_source _ _ _ h] at he
    rw [P.from_source _ _ _ h,single _ he,pole]
  · rw [P.from_outer _ _ _ h] at he ⊢
    have d : P.d z = P.x := Prod.ext (fi (congrArg Prod.fst he)) (congrArg (fun z : X × I => z.2) he)
    rw [d]
    rfl

theorem fixed_core [T2Space S] [CompactSpace S] [CompactSpace (OrderedDouble b)]
    (single : ∀ z, b z = (f P.x.1,P.x.2) → z = c.pole) (bp : b c.pole = (f P.x.1,P.x.2)) :
    ∃ K : Set (S × I), IsClosed K ∧ K ⊆ P.j.source ∧
      ∀ z : OrderedDouble b, z.val.1 ∈ P.j.target ∧ P.j.symm z.val.1 ∈ _root_.interior K := by
  have src (z : OrderedDouble b) : z.val.1 ∈ P.j.target := by
    rw [P.target]
    exact fun h => z.property.1 (h.trans (single _ (z.property.2.symm.trans ((congrArg b h).trans bp))).symm)
  let r (z : OrderedDouble b) := P.j.symm z.val.1
  have cr : Continuous r := P.j.symm.continuousOn.comp_continuous
    (continuous_fst.comp continuous_subtype_val) src
  have sub : range r ⊆ P.j.source := by
    rintro _ ⟨z,rfl⟩
    exact P.j.map_target (src z)
  obtain ⟨V,op,subV,inV⟩ := (isCompact_range cr).exists_isOpen_closure_subset
    (P.j.open_source.mem_nhdsSet.mpr sub)
  exact ⟨closure V,isClosed_closure,inV,fun z => ⟨src z,
    interior_maximal subset_closure op (subV (mem_range_self z))⟩⟩

end Pinch
end SurfaceConcordance.Sphere
