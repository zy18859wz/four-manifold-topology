import SurfaceConcordance.SevenTubeFamily

/-! Simultaneous stabilization, using one and the same tube for all indices.
The arc coordinates and spherical cap are retained in the conclusion. -/
noncomputable section
namespace SurfaceConcordance.Handle
open Set Topology Manifold Filter Geometric
open scoped Manifold ContDiff Classical
set_option maxHeartbeats 4000000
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


theorem stabilize_family
    (f : C(S,W)) (g d : C(Round,W))
    (hf : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ f)
    (hg : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ g)
    (hd : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ d) (frame : Framed d)
    (dis : Disjoint (range f) (range g))
    (q t : Round) (meet : g q = d t) (single : (range g ∩ range d).Subsingleton)
    (tr : NormalSurjective ((𝓡 2).prod (𝓡 2)) (𝓡 4) (g ∘ Prod.fst) (d ∘ Prod.snd) (q,t))
    (B : ℕ+ → Patch f)
    (disj : Pairwise fun i k => Disjoint (range (B i).P) (range (B k).P))
    (sm : ∀ n,(B n).Smooth) (v : S) (Z : Set S) (opZ : IsOpen Z) (hv : v ∈ Z)
    (away : ∀ n,Disjoint Z (range (B n).j))
    (miss : ∀ n,Disjoint (range d) (range (B n).P))
    (region : ∀ s ∈ Z,∃ U : Set W, IsOpen U ∧ IsPathConnected U ∧ f s ∈ U ∧ g (-q) ∈ U ∧
      Disjoint (U ∪ range f) (range d) ∧ ∀ n,Disjoint (U ∪ range g) (range (B n).P)) :
    ∃ (s : S) (p : Path v s) (O R : Set S)
      (F : C(S,W)) (eF : IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ F)
      (B' : ℕ+ → Patch F)
      (disj' : Pairwise fun i k => Disjoint (range (B' i).P) (range (B' k).P))
      (sm' : ∀ n,(B' n).Smooth),
      s ∈ O ∧ v ∈ R ∧ IsOpen O ∧ IsOpen R ∧ O ⊆ Z ∧ R ⊆ Z ∧ Disjoint O R ∧
      (∀ r,p r ∈ Z) ∧ (∀ x,x ∉ O → F x = f x) ∧
      (∀ x y : S,x ∉ O → y ∉ O → ∀ a : Path x y,∃ b : Path x y,
        a.Homotopic b ∧ ∀ u,F (b u) = f (b u)) ∧
      (∀ e : F v = f v,FundamentalGroup.mapOfEq F e = FundamentalGroup.map f v) ∧
      (∀ n,(B' n).j = (B n).j ∧ (B' n).P = (B n).P ∧ (B' n).active = (B n).active) ∧
      (∀ L x,F x = f x → member B' L disj' sm' eF x = member B L disj sm hf x) ∧
      (∀ L K z,F z.1 = f z.1 →
        (track B' L K disj' sm' eF).map z = (track B L K disj sm hf).map z) ∧
      (∀ L K z,F z.1 ≠ f z.1 →
        (track B' L K disj' sm' eF).map z = (F z.1,z.2) ∧
        (track B L K disj sm hf).map z = (f z.1,z.2)) ∧
      FamilyConclusion B' disj' sm' eF f d v s t p R ∧
      ∃ (U : Set W) (j : V → S),j 0 = s ∧ Function.Injective j ∧
        Patch.Etale (n:=2) j ∧ range j ⊆ O ∧ ∃ A : Strip f g U j (pole q),(F : S → W) = A.replace := by
  obtain ⟨s,p,O,R,_,sz,path,opo,opr,hs,hr,sub,sub',sep⟩ := choose_source v Z opZ hv
  obtain ⟨U,op,pc,start,finish,off,avoid⟩ := region s sz
  obtain ⟨F,eF,same,conf,paths,pi,hit,uniq,reg,_,j,center,inj,ej,small,A,formula⟩ :=
    replace_by_sphere f g d hf hg hd dis s q t meet single tr O opo hs U op pc start finish off
  obtain ⟨B',disj',sm',eqs,mem,trackeq,moved⟩ := replace_family B disj sm hf eF (U ∪ range g)
    (fun y hy => ⟨.inl (conf y hy).1,(conf y hy).2⟩) (fun n => (avoid n).symm)
  have safe : ∀ x ∈ R,x ∉ O := fun _ hx => Set.disjoint_right.mp sep hx
  refine ⟨s,p,O,R,F,eF,B',disj',sm',hs,hr,opo,opr,sub,sub',sep,path,same,paths,
    pi v (safe _ hr),eqs,mem,trackeq,moved,?_,U,j,center,inj,ej,small,A,formula⟩
  apply members_conclusion B' disj' sm' eF f d v s t p R Z hr sub' path
    (fun x hx => same x (safe _ hx)) _ (pi v (safe _ hr)) hd frame _ hit uniq reg
  · intro n
    rw [(eqs n).2.2]
    exact (away n).mono_right (image_subset_range _ _)
  · intro n
    rw [(eqs n).2.1]
    exact miss n

end SurfaceConcordance.Handle
