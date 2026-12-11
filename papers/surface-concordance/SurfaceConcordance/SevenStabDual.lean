import SurfaceConcordance.SevenStabLift

noncomputable section
namespace SurfaceConcordance.Handle
open Set Topology Manifold Filter Geometric
open Band Band.Family Exterior CircleCount GraphBuild.Stabilize
open scoped Manifold ContDiff Classical symmDiff
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {S X Y : Type}
    [TopologicalSpace S] [T2Space S] [SecondCountableTopology S] [CompactSpace S]
    [PathConnectedSpace S] [LocallyPathConnectedSpace S]
    [ChartedSpace (Euc 2) S] [IsManifold (𝓡 2) ∞ S]
    [TopologicalSpace X] [T2Space X] [SecondCountableTopology X] [ConnectedSpace X]
    [ChartedSpace (Euc 4) X] [IsManifold (𝓡 4) ∞ X]
    [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [ChartedSpace (Euc 4) Y] [IsManifold (𝓡 4) ∞ Y]

/-- The ambient change need only be a local diffeomorphism at the
intersection. Both differentials see the same linear isomorphism. -/
theorem dual_change {a b : S × Round → X} {z : S × Round} (j : X → Y)
    (loc : IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ j (a z))
    (eq : a z = b z) (ha : ContMDiff GraphBuild.Stabilize.pairModel (𝓡 4) ∞ a)
    (hb : ContMDiff GraphBuild.Stabilize.pairModel (𝓡 4) ∞ b)
    (reg : NormalSurjective GraphBuild.Stabilize.pairModel (𝓡 4) a b z) :
    NormalSurjective GraphBuild.Stabilize.pairModel (𝓡 4) (j ∘ a) (j ∘ b) z := by
  intro w
  obtain ⟨r,hr⟩ := (loc.mfderivToContinuousLinearEquiv (by simp)).surjective w
  change mfderiv (𝓡 4) (𝓡 4) j (a z) r = w at hr
  obtain ⟨v,hv⟩ := reg r
  have da := mfderiv_comp_apply z (loc.mdifferentiableAt (by simp))
    (ha.mdifferentiable (by simp) z) v
  have db := mfderiv_comp_apply_of_eq z (loc.mdifferentiableAt (by simp))
    (hb.mdifferentiable (by simp) z) eq.symm v
  have e : (show Euc 4 from mfderiv (𝓡 4) (𝓡 4) j (a z)
      (mfderiv GraphBuild.Stabilize.pairModel (𝓡 4) a z v -
        (show TangentSpace (𝓡 4) (a z) from mfderiv GraphBuild.Stabilize.pairModel (𝓡 4) b z v))) = w :=
    (congrArg (fun t : Euc 4 => (show Euc 4 from mfderiv (𝓡 4) (𝓡 4) j (a z) t)) hv).trans hr
  erw [map_sub,← da,← db] at e
  exact ⟨v,e⟩

variable {f F : C(S,X)} {d : C(Round,X)} {v s : S} {t : Round}
    {p : Path v s} {R : Set S}
    {B : ℕ+ → Patch F}
    {dis : Pairwise fun i k => Disjoint (range (B i).P) (range (B k).P)}
    {sm : ∀ n,(B n).Smooth} {eF : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ F}
    {u : C(S,Y)} {E : ℕ+ → Patch u}
    {dis' : Pairwise fun i k => Disjoint (range (E i).P) (range (E k).P)}
    {se : ∀ n,(E n).Smooth} {eu : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ u}

local notation "M" => (fun L => member B L dis sm eF)
local notation "N" => (fun L => member E L dis' se eu)
local notation "A" => (fun L K => track B L K dis sm eF)
local notation "T" => (fun L K => track E L K dis' se eu)

/-- One transported sphere for all members, with its distinguished
point fixed throughout all the actual transported tracks. -/
theorem protected_dual
    (all : FamilyConclusion B dis sm eF f d v s t p R)
    (hd : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ d)
    (j : X → Y) (U : Set X) (inj : InjOn j U)
    (loc : ∀ x ∈ U,IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ j x)
    (sub : range F ⊆ U) (inside : ∀ n,range (B n).P ⊆ U) (sd : range d ⊆ U)
    (mem : ∀ L x,N L x = j (M L x))
    (tr : ∀ L K z,(T L K).map z = Prod.map j id ((A L K).map z)) :
    let D := protectedMap j U loc d sd
    IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ D ∧
    (∀ L,N L s = D t ∧ (range (N L) ∩ range D).Subsingleton ∧
      ∀ z : S × Round, N L z.1 = D z.2 →
        NormalSurjective GraphBuild.Stabilize.pairModel (𝓡 4) ((N L) ∘ Prod.fst) (D ∘ Prod.snd) z) ∧
    ∀ L K r, ((T L K).map (s,r)).1 = D t := by
  let D := protectedMap j U loc d sd
  have room (L) (x) : M L x ∈ U := by
    by_cases h : ∃ i,x ∈ range (B i).j
    · obtain ⟨i,hi⟩ := h
      exact inside i ((draw_in B dis L L i x 0).mpr hi)
    · change draw B L L (x,0) ∈ U
      simpa only [draw,mix,dite_eq_right h] using sub (mem_range_self x)
  have meet (L) : M L s = d t := (all.2.2.1 L).2.1
  have initial : F s = d t := by simpa only [all.2.1] using meet ∅
  refine ⟨protected_embedding j U inj loc hd sd,?_,?_⟩
  · intro L
    obtain ⟨emb,_,uniq,reg,_⟩ := all.2.2.1 L
    have reflect (x y) (e : N L x = D y) : M L x = d y :=
      inj (room L x) (sd (mem_range_self y)) ((mem L x).symm.trans e)
    refine ⟨(mem L s).trans (congrArg j (meet L)),?_,?_⟩
    · rintro _ ⟨⟨x,rfl⟩,⟨y,hy⟩⟩ _ ⟨⟨x',rfl⟩,⟨y',hy'⟩⟩
      have eq : M L x = M L x' := uniq ⟨mem_range_self _,⟨y,(reflect x y hy.symm).symm⟩⟩
        ⟨mem_range_self _,⟨y',(reflect x' y' hy'.symm).symm⟩⟩
      exact (mem L x).trans ((congrArg j eq).trans (mem L x').symm)
    · intro z h
      have e := reflect _ _ h
      have eq : (N L : S → Y) = j ∘ M L := funext (mem L)
      rw [eq]
      exact dual_change (a:=M L ∘ Prod.fst) (b:=d ∘ Prod.snd) j (loc _ (room L z.1)) e
        (emb.contMDiff.comp contMDiff_fst) (hd.contMDiff.comp contMDiff_snd) (reg z e)
  · intro L K r
    have at_s : (A L K).map (s,r) = (F s,r) := by
      simpa only [p.target] using (all.2.2.2.1 L K).2.2.2.2.1 1 r
    rw [tr,at_s,initial]
    rfl

end SurfaceConcordance.Handle
