import SurfaceConcordance.FamilyRegularization
import SurfaceConcordance.GeometricObstruction
import SurfaceConcordance.RelativeClass
import SurfaceConcordance.UniformCollars
noncomputable section
namespace SurfaceConcordance.Geometric
open Filter Set Topology
open scoped Manifold ContDiff
variable {S X E : Type*} [TopologicalSpace S] [TopologicalSpace X] [TopologicalSpace E]
    {f g : C(S,X)} [ChartedSpace (Euc 2) S] [ChartedSpace (Euc 4) X]
    [IsManifold (𝓡 2) ∞ S] [IsManifold (𝓡 4) ∞ X]
    [T2Space S] [T2Space X] [SecondCountableTopology S] [SecondCountableTopology X]

theorem generic_relEnds_family (A B : Track f g) (regA : Generic A) (regB : Generic B)
    (fi : Function.Injective f) (gi : Function.Injective g) (h : RelEnds A B) :
    ∃ T : I → Track f g, T 0 = A ∧ T 1 = B ∧ GenericFamily T := by
  obtain ⟨T,c,rfl,rfl⟩ := h
  obtain ⟨U,uc,u₀,u₁,r₀,r₁,t₀,t₁⟩ := Track.uniformize T c
  obtain ⟨R₀,a₀,o₀,m₀⟩ := mem_nhds_iff.mp r₀
  obtain ⟨R₁,a₁,o₁,m₁⟩ := mem_nhds_iff.mp r₁
  obtain ⟨B₀,b₀,p₀,l₀⟩ := mem_nhds_iff.mp t₀
  obtain ⟨B₁,b₁,p₁,l₁⟩ := mem_nhds_iff.mp t₁
  let d : CollarData U := ⟨R₀,R₁,B₀,B₁,o₀,o₁,p₀,p₁,m₀,m₁,l₀,l₁,
    fun _ hr => (a₀ hr).trans u₀.symm,fun _ hr => (a₁ hr).trans u₁.symm,
    fun _ ht => b₀ ht,fun _ ht => b₁ ht⟩
  have sf : ContMDiff (𝓡 2) (𝓡 4) ∞ f := by
    have eq : f = (fun z => ((T 0).map (z,0)).1) := funext fun z => (congrArg Prod.fst ((T 0).bottom.self_of_nhds z)).symm
    rw [eq]
    exact contMDiff_fst.comp (regA.1.comp (contMDiff_id.prodMk contMDiff_const))
  have sg : ContMDiff (𝓡 2) (𝓡 4) ∞ g := by
    have eq : g = (fun z => ((T 0).map (z,1)).1) := funext fun z => (congrArg Prod.fst ((T 0).top.self_of_nhds z)).symm
    rw [eq]
    exact contMDiff_fst.comp (regA.1.comp (contMDiff_id.prodMk contMDiff_const))
  obtain ⟨V,e₀,e₁,reg⟩ := regularize_collars U uc d fi gi sf sg (u₀ ▸ regA) (u₁ ▸ regB)
  exact ⟨V,e₀.trans u₀,e₁.trans u₁,reg⟩

variable [CompactSpace S]

/-- Lemma 2.5 with any common initial lift to the indicated pointed cover. -/
theorem qLift_relEnds [PathConnectedSpace E] (A B : Track f g) (p : C(E,X)) (v : E)
    (hp : IsCoveringMap (p : E → X)) (F : C(S,E)) (hf : (p : E → X) ∘ F = f)
    (fi : Function.Injective f) (gi : Function.Injective g)
    (regA : Generic A) (regB : Generic B) (h : RelEnds A B) :
    qLift A p v hp F hf fi gi regA = qLift B p v hp F hf fi gi regB := by
  obtain ⟨T,rfl,rfl,gen⟩ := generic_relEnds_family A B regA regB fi gi h
  exact qLift_family T gen p v hp F hf fi gi

/-- Lemma 2.5 in the manuscript's vector space for the actual image subgroup. -/
theorem q_relEnds [ConnectedSpace S] [ConnectedSpace X] (A B : Track f g)
    (v : S) {x : X} (accessPath : Path x (f v)) (fi : Function.Injective f) (gi : Function.Injective g)
    (regA : Generic A) (regB : Generic B) (h : RelEnds A B) :
    q A v accessPath fi gi regA = q B v accessPath fi gi regB := by
  let C := coverFor v accessPath
  letI := chart_locallyPathConnected (M:=S) (𝓡 2)
  letI := chart_pathConnected (M:=S) (𝓡 2)
  exact congrArg C.vectorEquiv (qLift_relEnds A B C.projection C.point C.covering
    (C.preferred f v accessPath) (C.preferred_spec f v accessPath).2.1 fi gi regA regB h)
end SurfaceConcordance.Geometric
