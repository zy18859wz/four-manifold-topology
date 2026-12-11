import SurfaceConcordance.SevenSurfaces
import SurfaceConcordance.EightHeilStraighten

/-! Corrected dependency path for SevenSurfaces. See docs/HeilVIII.md. -/
noncomputable section
namespace SurfaceConcordance
open Set Topology Geometric GraphBuild GraphBuild.Separation Band Manifold
open GraphBuild.Cyclic
open scoped ContDiff Manifold
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] angularAtlas angularManifold

namespace GraphBuild.Cyclic
open CategoryTheory
theorem neat_surfaces_checked [ChartedSpace (Euc 3) N] [IsManifold (𝓡 3) ∞ N]
    [SecondCountableTopology N] (onN : OrientedAtlas 3 N) (g : ℕ) (hg : 0 < g) :
    ∃ S : Type, ∃ t : TopologicalSpace S, letI := t
      T2Space S ∧ CompactSpace S ∧ PathConnectedSpace S ∧ SecondCountableTopology S ∧
      ∃ chS : ChartedSpace (Euc 2) S, letI := chS
      IsManifold (𝓡 2) ∞ S ∧ Nonempty (OrientedAtlas 2 S) ∧
      (∀ z : S, HasSurfaceGenus z g) ∧
      ∃ f : C(S,N), IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ f ∧ IsPathConnected (range f)ᶜ ∧
        (∀ z, Function.Injective (FundamentalGroup.map f z)) ∧
        (∃ l : C(S,LiftN), IsClosedEmbedding l ∧ (∀ z, projection (l z) = f z) ∧
          projection ⁻¹' range f = range l ∪ range (invol.comp l) ∧
          Disjoint (range l) (range (invol.comp l))) ∧
        ∃ (s : S) (Z : Set N) (c : C(Cycle,S)) (b : ℕ → Cylinder → N)
          (t : ℕ → FundamentalGroup N (f s)) (χ : FundamentalGroup N (f s) →* DihedralGroup 0),
          IsClosed Z ∧ f s ∈ interior Z ∧ IsSmoothEmbedding 𝓘(ℝ,ℝ) (𝓡 2) ∞ c ∧
          Subgroup.normalizer (baseGroup f s : Set (FundamentalGroup N (f s))) = baseGroup f s ∧
          (∀ k : ℤ, (FundamentalGroup.map c 0 (FundamentalGroup.fromPath ⟦loopOnce⟧)) ^ k = 1 →
            k = 0) ∧
          (∀ n, Disjoint (b n '' strip) Z) ∧
          (∀ n, NeatBand (b n) (range f)) ∧
          (∀ n u, b n (u,1) = f (c u)) ∧
          (∀ n, b n '' strip ∩ range f = range (f.comp c)) ∧
          (∀ n, Separation.basedCore (b n) f s (t n)) ∧
          DetectsAt (f s) χ ∧ baseGroup f s ≤ χ.ker ∧
          (∀ n, χ (t n) = DihedralGroup.sr (n:=0) (-serial n : ℤ)) ∧
          (∀ n, t n ^ 2 ∈ baseGroup f s) ∧
          (∀ n, t n ∉ baseGroup f s) ∧
          Function.Injective (fun n => label (baseGroup f s) (t n)) := by
  obtain ⟨S,top,haus,comp,pc,ori,gen,f,ef,col,conn,inj,lift,c,a,A,ec,_,ha,
    ⟨D,ed,zeroD,start,_,meet⟩,off,ess,⟨s,Z,hz,base,res⟩,all,ker,_,_⟩ :=
      wide_reserved_surfaces g hg
  letI := top
  letI := haus
  letI := comp
  letI := pc
  haveI : SecondCountableTopology S := ori.1
  obtain ⟨j,ej,mid,over⟩ := rim_chart_of_block ef c D ed
    (fun u => (congrArg includeQ (zeroD _)).trans ((ha _).symm.trans (A.apply_one u))) meet
  obtain ⟨ch,sm,⟨os⟩,curve,reg⟩ := External.atlas_on_annulus ori j ej
  letI := ch
  letI := sm
  have curve' : IsSmoothEmbedding 𝓘(ℝ,ℝ) (𝓡 2) ∞ c := by
    rwa [show (fun u => j (u,zeroW)) = c from funext mid] at curve
  obtain ⟨h,H,_,emb⟩ := External.smooth_bicollar f ef col
  have sep := carry_nonsep h conn
  have sp := carry_split h H ef lift
  let η := PathConnectedSpace.somePath s (c 0)
  choose b eb old added rimEq cut using all
  have strip_eq (n) := strip_data _ (eb n) (rimEq n) (cut n)
  obtain ⟨outside,distinct⟩ := spatial_labels A η ker
  have dis (n : ℕ) : Disjoint (parametrization (b (serial n)) '' strip) Z := by
    apply res.mono_left
    rintro _ ⟨x,_,rfl⟩
    exact band_in_envelope (old (serial n)) (added _) (mem_range_self _)
  obtain ⟨pi,_,closed,base',_,ess',dis',_,_,_,_,core',_,_,sq',out',dist'⟩ :=
    move_data h f s Z c (fun n => parametrization (b (serial n)))
      (fun n => spatialCore A η (serial n)) (spatialDetector A η)
      inj hz base ec ess dis (fun n => (strip_eq _).1) (fun n => (strip_eq _).2.1)
      (fun n => (strip_eq _).2.2.1) (fun n => (strip_eq _).2.2.2)
      (fun n => actual_basedCore A η _ _ (old _) (fun z => (added _ z).trans (ha z).symm))
      (spatial_kernel A η ker) (fun n => spatial_reflection A η _)
      (fun n => spatial_square A η _) (fun n => outside _) (distinct.comp serial_inj)
  have norm := normal_at_surface_checked os onN emb sep hg (gen s) (pi s) _ (sq' 0) (out' 0)
  choose B neat away hit based rim using fun n : ℕ =>
    attached_neat h emb s _ c j reg D ed zeroD start meet over off (serial n) _
      (eb _) (old _) (added _) (rimEq _) (cut _) closed (dis' n) (core' n)
  refine ⟨S,top,haus,comp,pc,ori.1,ch,sm,⟨os⟩,gen,(homeoMap h).comp f,emb,sep,pi,sp,
    s,h '' Z,c,B,fun n => FundamentalGroup.map (homeoMap h) (f s) (spatialCore A η (serial n)),
    (spatialDetector A η).comp (move_back h (f s)),closed,base',curve',norm,ess',away,
    neat,rim,hit,based,(spatial_detects A η).move h H,
    fun x hx => spatial_kernel A η ker (move_back_sub h f s x hx),?_,sq',out',dist'⟩
  intro n
  exact (congrArg (spatialDetector A η) (move_back_map h (f s) (spatialCore A η (serial n)))).trans
    (spatial_reflection A η _)

end GraphBuild.Cyclic
end SurfaceConcordance
