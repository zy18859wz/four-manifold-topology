import SurfaceConcordance.MarkedExistence

/-! Covering and reparametrization steps of Lemma 2.14. The mod-two
intersection and surface isotopy steps are separate mathematical obligations. -/
noncomputable section
namespace SurfaceConcordance
open Set
variable {S X : Type*} [TopologicalSpace S] [TopologicalSpace X]
abbrev homeoMap (φ : S ≃ₜ S) : C(S,S) := ⟨φ,φ.continuous⟩
variable [PathConnectedSpace S] [LocallyPathConnectedSpace S] {f g : C(S,X)}
  {v : S} {x : X} {b : Path x (f v)} {C : SubgroupCover x (surfaceImage f v b)}
  (m : EndMark f g v b C) (φ : S ≃ₜ S) (A : Track f (g.comp (homeoMap φ)))

/-- Once mod-two intersection with the specified lifted dual is known,
the terminal lift is forced, even when the cover is not normal. -/
theorem EndMark.terminal_eq_of_intersection (gi : Function.Injective g)
    (D : Set X) (liftD : Set C.Total)
    (over : MapsTo C.projection liftD D) (oneSheet : InjOn C.projection liftD)
    (unique : (range g ∩ D).Subsingleton) (meets : ∃ s, m.terminal s ∈ liftD)
    (terminalMeets : ∃ s, A.terminalLift C.projection C.covering (C.preferred f v b)
       (C.preferred_spec f v b).2.1 s ∈ liftD) :
    A.terminalLift C.projection C.covering (C.preferred f v b) (C.preferred_spec f v b).2.1 =
      m.terminal.comp (homeoMap φ) := by
  let T := A.terminalLift C.projection C.covering (C.preferred f v b) (C.preferred_spec f v b).2.1
  have pT (s : S) : C.projection (T s) = g (φ s) := congrFun (A.terminalLift_projects ..) s
  have pm (s : S) : C.projection (m.terminal s) = g s := congrFun m.projects s
  obtain ⟨t,ht⟩ := terminalMeets
  obtain ⟨u,hu⟩ := meets
  have e : g (φ t) = g u := unique ⟨⟨φ t,rfl⟩,pT t ▸ over ht⟩ ⟨⟨u,rfl⟩,pm u ▸ over hu⟩
  have htu : φ t = u := gi e
  have htmem : m.terminal (φ t) ∈ liftD := htu.symm ▸ hu
  apply ContinuousMap.ext
  exact fun z => congrFun (C.covering.eq_of_comp_eq T.continuous
    (m.terminal.comp (homeoMap φ)).continuous (funext (fun s => (pT s).trans (pm _).symm))
    t (oneSheet ht htmem ((pT t).trans (pm _).symm))) z

theorem Concat.injective_concat {a c d : C(S,X)} (A : Track a c) (B : Track c d)
    (ci : Function.Injective c) (ai : Function.Injective A.map) (bi : Function.Injective B.map) :
    Function.Injective (concat A B).map := by
  classical
  intro s t eq
  by_contra ne
  let z : OrderedDouble (concat A B).map := ⟨(s,t),ne,eq⟩
  by_cases low : z ∈ range (pairLow A B)
  · obtain ⟨w,_⟩ := low
    exact w.property.1 (ai w.property.2)
  · obtain ⟨w,_⟩ := not_not.mp (mt (partition A B ci z).mpr low)
    exact w.property.1 (bi w.property.2)

/-- Append an actual embedded, level-preserving reparametrization of the top
surface. The appended cylinder and its lift are constructed here. -/
theorem EndMark.append_reparametrization (gi : Function.Injective g)
    (terminal : A.terminalLift C.projection C.covering (C.preferred f v b) (C.preferred_spec f v b).2.1 =
      m.terminal.comp (homeoMap φ))
    (J : (homeoMap φ).Homotopy (ContinuousMap.id S)) (ji : ∀ t, Function.Injective (fun z => J (t,z))) :
    ∃ B : Track (g.comp (homeoMap φ)) g, Function.Injective B.map ∧ m.IsMarked (Concat.concat A B) ∧
      (Function.Injective A.map → Function.Injective (Concat.concat A B).map) := by
  let G := m.terminal.comp (homeoMap φ)
  have hG : (C.projection : C.Total → X) ∘ G = g.comp (homeoMap φ) :=
    funext fun z => congrFun m.projects (φ z)
  let H : G.Homotopy m.terminal := {
    toFun := fun z => m.terminal (J z)
    continuous_toFun := m.terminal.continuous.comp J.continuous
    map_zero_left := fun z => congrArg m.terminal (J.apply_zero z)
    map_one_left := fun z => congrArg m.terminal (J.apply_one z) }
  let B := Track.ofLiftedHomotopy C.projection hG m.projects H
  have inj : Function.Injective B.map := by
    rintro ⟨s,t⟩ ⟨u,r⟩ e
    have tr : t = r := congrArg Prod.snd e
    subst r
    refine Prod.ext ?_ rfl
    apply ji (Track.collarTime t)
    apply gi
    exact (congrFun m.projects _).symm.trans ((congrArg Prod.fst e).trans (congrFun m.projects _))
  exact ⟨B,inj,(Track.terminalLift_concat C.projection C.covering (C.preferred_spec f v b).2.1 hG A B
    terminal).trans (Track.terminalLift_ofLiftedHomotopy C.projection C.covering hG m.projects H),
    fun ai => Concat.injective_concat A B (gi.comp φ.injective) ai inj⟩
end SurfaceConcordance
