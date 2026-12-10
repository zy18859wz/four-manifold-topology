import EndpointChartCover
import EmbeddedSurfaces.Geometry.RimHistoryHNN

/-! The germ of a physical surface and its positive old normal circles at
a point outside the closed surgery bands. -/
noncomputable section
open Set Function Topology Filter ContinuousMap OAI.AlgebraicTopology.VanKampen
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace EmbeddedSurfaces.Geometry.Rim.History.OutsideCharts
open NormalUpdate Cutoff VerticalMeridian RimIncidence
variable {S : ClosedOriented 2} {X : ClosedOriented 4} (B : Embedded S X) (A : Site S)
local notation "c" => B.block A
local notation "s" => A.cutoff
local notation "D" => B.tube
local notation "T" => A.framed
local notation "h" => B.aligned A

/-- The entire old complex fiber over the chosen point misses the support
of the modification. -/
theorem fiber_out {q : S.carrier} (out : q∉AnnularCut.removed A.cylinder (s).d) (z : ℂ) :
    (D).chart (q,z)∉(c).closedBlock (s).radius := by
  rintro ⟨⟨θ,t,w⟩,mem,hit⟩
  have small : ‖(t,w)‖≤(s).radius := by simpa only [Metric.mem_closedBall,dist_zero_right] using mem.2
  have bound : |t|≤(s).d := (le_max_left (‖t‖) ‖w‖).trans (small.trans (s).hr.le)
  change (D).chart (A.annulus.symm (θ,t),(s).d⁻¹ • w) = (D).chart (q,z) at hit
  have equal := ((D).chart.isOpenEmbedding (D).full).injective hit
  exact out ⟨(θ,t),⟨mem_univ _,abs_le.mp bound⟩,congrArg Prod.fst equal⟩

private theorem core_out {q : S.carrier} (out : q∉AnnularCut.removed A.cylinder (s).d) : q∉(c).core := by
  rintro ⟨a,ha,rfl⟩
  exact out ⟨a,⟨mem_univ _,abs_le.mp ((abs_le.mpr ha.2).trans ((s).large.trans (s).hr.le))⟩,rfl⟩

/-- The parametrization and the ambient image germ agree, separately, at
every common outside point of an arbitrary finite history. -/
theorem history_germ (q : S.carrier) (as : List (Site S))
    (out : ∀ a∈as,q∉AnnularCut.removed a.cylinder a.cutoff.d) :
    (B.perform as).map =ᶠ[𝓝 q] B.map ∧
    (fun x=>x∈range (B.perform as).map) =ᶠ[𝓝 (B.map q)] (fun x=>x∈range B.map) := by
  induction as generalizing B with
  | nil => exact ⟨.rfl,.rfl⟩
  | cons a as ih =>
    let block := B.block a
    have off := out a (List.mem_cons_self ..)
    have point : (B.next a).map q=B.map q := block.replace_off_core _ (core_out B a off)
    have nearby : (B.next a).map =ᶠ[𝓝 q] B.map := by
      filter_upwards [block.core_isCompact.isClosed.isOpen_compl.mem_nhds (core_out B a off)] with x hx
      exact block.replace_off_core _ hx
    have outX : B.map q∉block.closedBlock a.cutoff.radius := (B.tube.zero q) ▸ fiber_out B a off 0
    have ambient : (fun x=>x∈range (B.next a).map) =ᶠ[𝓝 (B.map q)] (fun x=>x∈range B.map) := by
      filter_upwards [(block.closedBlock_compact a.cutoff.radius).isClosed.isOpen_compl.mem_nhds outX] with x hx
      exact propext (block.ranges_agree_outside _ _ a.cutoff.large a.cutoff.bounded hx)
    obtain ⟨m,im⟩ := ih (B.next a) (fun j hj=>out j (List.mem_cons_of_mem _ hj))
    rw [point] at im
    exact ⟨m.trans nearby,im.trans ambient⟩

/-- Finite intersection gives a single pair of neighborhoods for all prefixes.
The same localized positive pair chart, including its literal ordered
normal turn, is usable in every one of these surfaces. -/
theorem prefix_charts (q : S.carrier) (as : List (Site S))
    (out : ∀ a∈as,q∉AnnularCut.removed a.cylinder a.cutoff.d) :
    ∃ U∈𝓝 q, ∃ V∈𝓝 (B.map q),
      ∀ (u : C(Fin 2 → ℝ,S.carrier)) (v : C(Fin 4 → ℝ,X.carrier)),
      range u ⊆ U → range v ⊆ V → PositiveChart S.orientation u → PositiveChart X.orientation v →
      (∀ a : Fin 2 → ℝ, v (Fin.append a (0 : Fin 2 → ℝ)) = B.map (u a)) →
      (∀ a b : Fin 2 → ℝ,v (Fin.append a b)∈range B.map ↔ b=0) →
      ∀ (m : C(unitInterval,OpenComplement B.map)),
      (∀ t,(m t).val = v (Fin.append (0 : Fin 2 → ℝ)
        ![Real.cos (2*Real.pi*(t:ℝ)),Real.sin (2*Real.pi*(t:ℝ))])) →
      ∀ i : Fin (as.length+1), ∃ M : C(unitInterval,OpenComplement (B.perform (as.take i.val)).map),
        (∀ t,(M t).val=(m t).val) ∧
        IsPositiveMeridian (B.perform (as.take i.val)).map S.orientation X.orientation M := by
  let stage (i : Fin (as.length+1)) := B.perform (as.take i.val)
  have germs (i : Fin (as.length+1)) := history_germ B q (as.take i.val)
    (fun a ha=>out a (List.mem_of_mem_take ha))
  let U := {p | ∀ i,(stage i).map p=B.map p}
  let V := {p | ∀ i,(p∈range (stage i).map)=(p∈range B.map)}
  refine ⟨U,Filter.eventually_all.mpr (fun i=>(germs i).1),V,
    Filter.eventually_all.mpr (fun i=>(germs i).2),?_⟩
  intro u v hu hv ou ov core_hit detect m turn i
  have values (t : unitInterval) : (m t).val∈V := hv ⟨_,(turn t).symm⟩
  have misses (t : unitInterval) : (m t).val∉range (stage i).map := by
    rw [(values t) i]; exact (m t).property
  let M : C(unitInterval,OpenComplement (stage i).map) :=
    ⟨fun t=>⟨(m t).val,misses t⟩,(continuous_subtype_val.comp m.continuous).subtype_mk misses⟩
  refine ⟨M,fun _=>rfl,u,v,ou,ov,fun a=>(core_hit a).trans ((hu ⟨a,rfl⟩) i).symm,?_,turn⟩
  intro a b
  rw [(hv ⟨Fin.append a b,rfl⟩) i]
  exact detect a b

private def slide {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z] {f : Y→Z}
    (K : ProductTube f) {x y : Y} (l : Path x y) :
    (K.boundary.comp (Boundary.fiber x)).Homotopy (K.boundary.comp (Boundary.fiber y)) where
  toFun p := K.boundary (l p.1,p.2)
  continuous_toFun := K.boundary.continuous.comp ((l.continuous.comp continuous_fst).prodMk continuous_snd)
  map_zero_left := fun z=>by simp [Boundary.fiber]
  map_one_left := fun z=>by simp [Boundary.fiber]

/-- Arbitrarily small positive circles in the old fiber at an off-band
point represent the actual successor tube's positive meridian. The free
homotopy takes place entirely in the new exterior. -/
theorem next_small_fiber {q : S.carrier} (out : q∉AnnularCut.removed A.cylinder (s).d)
    {ε : ℝ} (he : 0<ε) :
    ∃ r : ℝ,0<r ∧ r<ε ∧ ∃ M : C(Circle,OpenComplement (B.next A).map),
      (∀ z,(M z).val = (D).chart (q,r • (z:ℂ))) ∧
      M.Homotopic ((B.next A).tube.boundary.comp (Boundary.fiber q)) := by
  let l := local_germ c s D T h
  let E := productTube c s D T h
  let d := ProductTube.localRadius _ (germ c s D T) ((c).replace_injective _) (zero c s D T h) l
  have hd : 0<d := ProductTube.localRadius_pos .. 
  obtain ⟨a,b,ha,hb,hε,compress⟩ := compression hd he
  refine ⟨b,hb,hε,smallCircle E q a ha,?_,?_⟩
  · intro z
    change E.chart (q,a • (z:ℂ))=_
    change germ c s D T (q,OpenPartialHomeomorph.univBall (0:ℂ) d (a • (z:ℂ)))=_
    rw [compress]
    classical
    exact dite_eq_right out
  · let x := (c).annulus.symm (1,(s).d)
    let := ChartedSpace.locallyPathConnectedSpace (Euclid 2) S.carrier
    let : PathConnectedSpace S.carrier := PathConnectedSpace.of_locallyPathConnectedSpace
    let p := PathConnectedSpace.somePath q x
    let u : C(S.carrier,Circle) := .const _ 1
    have fixed : orientedFiber c s E :=
      (reframe_productTube_oriented c s D T h u).trans
        ⟨(E.reframe_fiber_homotopy u x (PathConnectedSpace.somePath _ _)).symm⟩
    exact (show (smallCircle E q a ha).Homotopic (E.boundary.comp (Boundary.fiber x)) from
        ⟨(tubeScale E q a ha).trans (slide E p)⟩).trans
      (fixed.symm.trans ((nextTube_oriented c s D T h).trans ⟨slide (B.next A).tube p.symm⟩))

end EmbeddedSurfaces.Geometry.Rim.History.OutsideCharts
#print axioms EmbeddedSurfaces.Geometry.Rim.History.OutsideCharts.history_germ
#print axioms EmbeddedSurfaces.Geometry.Rim.History.OutsideCharts.next_small_fiber

#print axioms EmbeddedSurfaces.Geometry.Rim.History.OutsideCharts.prefix_charts
#print axioms EmbeddedSurfaces.Geometry.Rim.History.OutsideCharts.fiber_out
