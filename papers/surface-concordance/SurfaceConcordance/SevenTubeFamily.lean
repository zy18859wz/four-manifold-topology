import SurfaceConcordance.SevenTubeMarked
import SurfaceConcordance.SevenTube
import SurfaceConcordance.SevenTubeSource
import SurfaceConcordance.SevenPatchReplace

/-! A single disk replacement for the entire family, with the same
parametrized patches and all ordered and unordered crossing counts. -/
noncomputable section
namespace SurfaceConcordance.Handle
open Set Topology Manifold Filter Geometric
open scoped Manifold ContDiff Classical
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Band Band.Family Exterior CircleCount GraphBuild.Stabilize
open scoped symmDiff
variable {S W : Type}
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S] [CompactSpace S]
  [PathConnectedSpace S] [LocallyPathConnectedSpace S]
  [ChartedSpace (Euc 2) S] [IsManifold (𝓡 2) ∞ S]
  [TopologicalSpace W] [T2Space W] [SecondCountableTopology W] [ConnectedSpace W]
  [ChartedSpace (Euc 4) W] [IsManifold (𝓡 4) ∞ W]

section
variable {F : C(S,W)} (B : ℕ+ → Patch F)
    (disj : Pairwise fun i j => Disjoint (range (B i).P) (range (B j).P))
    (sm : ∀ n,(B n).Smooth) (eF : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ F)

local notation "M" => (fun L => member B L disj sm eF)
local notation "A" => (fun L R => track B L R disj sm eF)

/-- Every assertion is an output for the actual parametrized maps. -/
def FamilyConclusion (f : C(S,W)) (d : C(Round,W)) (v s : S) (t : Round)
    (p : Path v s) (R : Set S) : Prop :=
  Framed d ∧ M ∅ = F ∧
  (∀ L,IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ (M L) ∧ M L s = d t ∧
    (range (M L) ∩ range d).Subsingleton ∧
    (∀ z : S × Round,M L z.1 = d z.2 →
      NormalSurjective ((𝓡 2).prod (𝓡 2)) (𝓡 4) ((M L) ∘ Prod.fst) (d ∘ Prod.snd) z) ∧
    Nonempty (Tube (M L)) ∧ ∀ (T : Tube (M L)) (x : Outside T.body),
      Function.Bijective (FundamentalGroup.map (Sum.inclusion (Outside T.body)) x)) ∧
  (∀ L K,Generic (A L K) ∧ (∀ z,((A L K).map z).2 = z.2) ∧
    (∀ u,IsImmersion (𝓡 2) (𝓡 4) ∞ (fun x => ((A L K).map (x,u)).1)) ∧
    (∀ x ∈ R,∀ u,(A L K).map (x,u) = (f x,u)) ∧
    (∀ r u,(A L K).map (p r,u) = (F (p r),u)) ∧
    Nonempty (↥(L ∆ K) ≃ ConnectedComponents (UnorderedDouble (A L K).map)) ∧
    (∀ k : ConnectedComponents (UnorderedDouble (A L K).map),
      Nonempty (componentSet k ≃ₜ UnitAddCircle) ∧ IsConnected (orderedOver k)) ∧
    totalCrossings (A L K) = ((L ∆ K).card : ℕ∞)) ∧
  ∃ b : ∀ L,M L v = f v,(∀ L,FundamentalGroup.mapOfEq (M L) (b L) = FundamentalGroup.map f v) ∧
    Nonempty (SubgroupCover (f v) (surfaceImage f v (Path.refl (f v)))) ∧
    ∀ C : SubgroupCover (f v) (surfaceImage f v (Path.refl (f v))),
      ∃ (e : ∀ L,surfaceImage f v (Path.refl (f v)) = surfaceImage (M L) v (based (b L)))
        (w : C.Total),C.projection w = d t ∧
          ∀ L,(remarked C (e L)).preferred (M L) v (based (b L)) s = w

theorem members_conclusion (f : C(S,W)) (d : C(Round,W)) (v s : S) (t : Round)
    (p : Path v s) (R Z : Set S) (hv : v ∈ R) (sub : R ⊆ Z) (path : ∀ r,p r ∈ Z)
    (fixedR : ∀ x ∈ R,F x = f x) (away : ∀ n,Disjoint Z (B n).active)
    (pi : ∀ e : F v = f v,FundamentalGroup.mapOfEq F e = FundamentalGroup.map f v)
    (hd : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ d) (frame : Framed d)
    (miss : ∀ n,Disjoint (range d) (range (B n).P))
    (meet : F s = d t) (uniq : (range F ∩ range d).Subsingleton)
    (reg : NormalSurjective ((𝓡 2).prod (𝓡 2)) (𝓡 4) (F ∘ Prod.fst) (d ∘ Prod.snd) (s,t)) :
    FamilyConclusion B disj sm eF f d v s t p R := by
  have zs : s ∈ Z := p.target ▸ path 1
  have at_s (L) : M L s = d t :=
    (congrArg Prod.fst (fixed B disj L L sm eF Z away zs 0)).trans meet
  have all (z : S × Round) (h : F z.1 = d z.2) :
      NormalSurjective ((𝓡 2).prod (𝓡 2)) (𝓡 4) (F ∘ Prod.fst) (d ∘ Prod.snd) z := by
    have eq : F z.1 = F s := uniq ⟨mem_range_self _,⟨_,h.symm⟩⟩ ⟨mem_range_self _,⟨_,meet.symm⟩⟩
    have ze : z = (s,t) := Prod.ext (eF.isEmbedding.injective eq)
      (hd.isEmbedding.injective (h.symm.trans (eq.trans meet)))
    exact ze.symm ▸ reg
  refine ⟨frame,member_empty B disj sm eF,?_,?_,?_⟩
  · intro L
    have e := member_embedding B disj L sm eF
    obtain ⟨single,dual⟩ := member_dual B disj sm eF d miss L uniq all
    exact ⟨e,at_s L,single,dual,exterior_inclusion _ e d hd s t (at_s L) single (dual _ (at_s L))⟩
  · intro L K
    refine ⟨generic B disj L K sm eF,fun z => rfl,regular B disj L K sm eF,?_,
      fun r u => fixed B disj L K sm eF Z away (path r) u,
      all_circles B disj L K sm eF,all_cross B disj L K sm eF,Family.count B disj L K sm eF⟩
    intro x hx u
    rw [fixed B disj L K sm eF Z away (sub hx) u,fixedR x hx]
  · have base := fixedR v hv
    choose b maps using based_members B disj sm eF v
      (fun n => Set.disjoint_left.mp (away n) (sub hv)) base (pi base)
    refine ⟨b,maps,chart_subgroupCover (𝓡 4) _ _,?_⟩
    intro C
    have path_eq (L : Index) (r : I) : M L (p r) = M ∅ (p r) :=
      (congrArg Prod.fst (fixed B disj L L sm eF Z away (path r) 0)).trans
        (congrArg Prod.fst (fixed B disj ∅ ∅ sm eF Z away (path r) 0)).symm
    obtain ⟨e,w,above,hit⟩ := same_lift M f v s b maps p path_eq C
    exact ⟨e,w,above.trans (at_s ∅),hit⟩

end
end SurfaceConcordance.Handle
