import SurfaceConcordance.EightQiaoLevel
import SurfaceConcordance.RelativeCollars

/-! Relative Whitney smoothing in the actual product circle atlas.
The frozen set contains an open neighbourhood of all four faces.
The open control set prevents an interior point from mapping to an end. -/
noncomputable section
namespace SurfaceConcordance.Qiao.Full
open Geometric Raised Filter Topology Manifold Set
open scoped Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1100000
variable {S X : Type*} [TopologicalSpace S] [TopologicalSpace X]
  [ChartedSpace (Euc 2) S] [ChartedSpace (Euc 4) X]
  [IsManifold (𝓡 2) ∞ S] [IsManifold (𝓡 4) ∞ X]
  [T2Space S] [T2Space X] [SecondCountableTopology S] [SecondCountableTopology X]
  [CompactSpace S] [CompactSpace X] [ConnectedSpace S] [ConnectedSpace X]
  {f g : C(S,X)} (F : Track (flat f) (flat g))

attribute [local instance] GraphBuild.Separation.angularAtlas GraphBuild.Separation.angularManifold

theorem smooth_of_immersion (imm : IsCircleImmersion F.map) :
    ContMDiff (cyl 2) raisedTrackModel ∞ F.map := by
  have sm := (lifted_immersion F imm).1
  have a := GraphBuild.Separation.angle_smooth.comp sm.fst.snd
  have eq : GraphBuild.angle ∘ (fun u => angle F u) =
      fun u => (F.map u).1.2 := funext (angle_lifts F)
  change ContMDiff (cyl 2) 𝓘(ℝ,ℝ) ∞
    (GraphBuild.angle ∘ (fun u => angle F u)) at a
  rw [eq] at a
  exact (sm.fst.fst.prodMk a).prodMk sm.snd

variable (T : I → Track (flat f) (flat g))

theorem smooth_zone (d : CollarData T)
    (sf : ContMDiff (𝓡 2) (𝓡 4) ∞ f) (sg : ContMDiff (𝓡 2) (𝓡 4) ∞ g)
    (i₀ : IsCircleImmersion (T 0).map) (i₁ : IsCircleImmersion (T 1).map) :
    ContMDiffOn ((𝓡∂ 1).prod (cyl 2)) raisedTrackModel ∞
      (fun z : Box S => (T z.1).map z.2) (zone d.R d.B) := by
  intro z hz
  apply ContMDiffAt.contMDiffWithinAt
  have ff : ContMDiff (𝓡 2) raisedModel ∞ (flat f) := sf.prodMk contMDiff_const
  have gg : ContMDiff (𝓡 2) raisedModel ∞ (flat g) := sg.prodMk contMDiff_const
  rcases hz with (hr|hr)|(ht|ht)
  · apply ((smooth_of_immersion _ i₀).comp contMDiff_snd).contMDiffAt.congr_of_eventuallyEq
    filter_upwards [(d.or₀.preimage continuous_fst).mem_nhds hr] with w hw using
      congrArg (fun A : Track (flat f) (flat g) => A.map w.2) (d.er₀ _ hw)
  · apply ((smooth_of_immersion _ i₁).comp contMDiff_snd).contMDiffAt.congr_of_eventuallyEq
    filter_upwards [(d.or₁.preimage continuous_fst).mem_nhds hr] with w hw using
      congrArg (fun A : Track (flat f) (flat g) => A.map w.2) (d.er₁ _ hw)
  · apply (((ff.comp contMDiff_fst).prodMk contMDiff_snd).comp contMDiff_snd).contMDiffAt.congr_of_eventuallyEq
    filter_upwards [(d.ot₀.preimage (continuous_snd.comp continuous_snd)).mem_nhds ht]
      with w hw using d.et₀ _ hw _ _
  · apply (((gg.comp contMDiff_fst).prodMk contMDiff_snd).comp contMDiff_snd).contMDiffAt.congr_of_eventuallyEq
    filter_upwards [(d.ot₁.preimage (continuous_snd.comp continuous_snd)).mem_nhds ht]
      with w hw using d.et₁ _ hw _ _

theorem smooth_collared (cont : Continuous (fun z : Box S => (T z.1).map z.2)) (d : CollarData T)
    (sf : ContMDiff (𝓡 2) (𝓡 4) ∞ f) (sg : ContMDiff (𝓡 2) (𝓡 4) ∞ g)
    (i₀ : IsCircleImmersion (T 0).map) (i₁ : IsCircleImmersion (T 1).map) :
    ∃ U : I → Track (flat f) (flat g), U 0 = T 0 ∧ U 1 = T 1 ∧
      ContMDiff ((𝓡∂ 1).prod (cyl 2)) raisedTrackModel ∞ (fun z : Box S => (U z.1).map z.2) ∧
      (∀ᶠ t in 𝓝 (0:I), ∀ r z, (U r).map (z,t) = (flat f z,t)) ∧
      (∀ᶠ t in 𝓝 (1:I), ∀ r z, (U r).map (z,t) = (flat g z,t)) := by
  let a : C(Box S,(X × Raised.Circle) × I) := ⟨_,cont⟩
  obtain ⟨R,oR,eR,sR⟩ := shrink (d.or₀.union d.or₁) (by
    rintro r (rfl|h); exact Or.inl d.mr₀; exact Or.inr (h ▸ d.mr₁))
  obtain ⟨B,oB,eB,sB⟩ := shrink (d.ot₀.union d.ot₁) (by
    rintro r (rfl|h); exact Or.inl d.mt₀; exact Or.inr (h ▸ d.mt₁))
  let V := zone (S:=S) R B
  let K := zone (S:=S) (closure R) (closure B)
  have opV : IsOpen V := zone_open oR oB
  have vk : V ⊆ K := zone_mono subset_closure subset_closure
  have kd : K ⊆ zone d.R d.B := zone_mono sR sB
  have iV := interior_maximal vk opV
  have iz (z : Box S) (hz : z ∉ V) : ((𝓡∂ 1).prod (cyl 2)).IsInteriorPoint z ∧
      raisedTrackModel.IsInteriorPoint (a z) := by
    have hr : z.1 ∉ ends := fun h => hz (Or.inl (eR h))
    have ht : z.2.2 ∉ ends := fun h => hz (Or.inr (eB h))
    have t := strict_of_not_end ht
    refine ⟨box_int hr ht,?_⟩
    change a z ∈ raisedTrackModel.interior _
    rw [ModelWithCorners.interior_prod]
    exact ⟨BoundarylessManifold.isInteriorPoint,
      Icc_isInteriorPoint_interior ((T z.1).interior z.2.1 z.2.2 t.1 t.2)⟩
  have ctrl (z : Box S) : (z,a z) ∈ safe V := by
    by_cases h : z ∈ V
    · exact Or.inl h
    · have t := strict_of_not_end (fun ht => h (Or.inr (eB ht)))
      exact Or.inr ((T z.1).interior z.2.1 z.2.2 t.1 t.2)
  obtain ⟨b,sb,eb,cb⟩ := External.relative_smoothing ((𝓡∂ 1).prod (cyl 2)) raisedTrackModel
    a K (zone d.R d.B) (safe V) (zone_closed isClosed_closure isClosed_closure)
    (zone_open (d.or₀.union d.or₁) (d.ot₀.union d.ot₁)) kd (smooth_zone T d sf sg i₀ i₁)
    (show IsOpen (safe (X:=X × Raised.Circle) V) from
      (opV.preimage continuous_fst).union (isOpen_Ioo.preimage (continuous_snd.comp continuous_snd))) ctrl (fun z n => iz z (fun h => n (iV h)))
  have bot : ∀ᶠ t in 𝓝 (0:I), ∀ r z, b (r,z,t) = (flat f z,t) := by
    filter_upwards [oB.mem_nhds (eB (Or.inl rfl)), d.ot₀.mem_nhds d.mt₀] with t ht hu r z
    exact (eb (vk (show (r,z,t) ∈ V from Or.inr ht))).trans (d.et₀ _ hu _ _)
  have top : ∀ᶠ t in 𝓝 (1:I), ∀ r z, b (r,z,t) = (flat g z,t) := by
    filter_upwards [oB.mem_nhds (eB (Or.inr rfl)), d.ot₁.mem_nhds d.mt₁] with t ht hu r z
    exact (eb (vk (show (r,z,t) ∈ V from Or.inr ht))).trans (d.et₁ _ hu _ _)
  let U (r : I) : Track (flat f) (flat g) :=
    { map := ⟨fun u => b (r,u),b.continuous.comp (continuous_const.prodMk continuous_id)⟩
      bottom := bot.mono fun _ e => e r
      top := top.mono fun _ e => e r
      interior := by
        intro z t lo hi
        by_cases h : (r,z,t) ∈ V
        · change 0 < (b (r,z,t)).2 ∧ (b (r,z,t)).2 < 1
          rw [eb (vk h)]
          exact (T r).interior _ _ lo hi
        · exact (cb (r,z,t)).resolve_left h }
  have same (r : I) (hr : r ∈ R) : U r = T r := by
    have eq : (U r).map = (T r).map := ContinuousMap.ext fun k =>
      eb (vk (show (r,k) ∈ V from Or.inl hr))
    cases h₁ : U r; cases h₂ : T r; rw [h₁,h₂] at eq; cases eq; rfl
  exact ⟨U,same 0 (eR (Or.inl rfl)),same 1 (eR (Or.inr rfl)),sb,bot,top⟩

end SurfaceConcordance.Qiao.Full
