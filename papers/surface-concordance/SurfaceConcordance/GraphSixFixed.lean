import SurfaceConcordance.GraphSixLift

/-! Choose the same sheet on the common rim before quantifying over the
bands. The complete annular lift of each band meets just that boundary. -/
noncomputable section
namespace SurfaceConcordance.GraphBuild.Cyclic
open Topology Set
open Klein (Ann Mobius rim reflect)
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

theorem adjust_lift {S : Type} [TopologicalSpace S] [CompactSpace S]
    {f : C(S,N)} {c : C(Cycle,S)} {a : C(Ann,Q)}
    (fi : Function.Injective f) (l : C(S,LiftN)) (lp : ∀ z, projection (l z) = f z)
    (h : ∀ u, f (c u) = includeQ (a (1,u))) :
    ∃ j : C(S,LiftN), IsClosedEmbedding j ∧ (∀ z, projection (j z) = f z) ∧
      projection ⁻¹' range f = range j ∪ range (invol.comp j) ∧
      Disjoint (range j) (range (invol.comp j)) ∧
      ∀ u, j (c u) = sectionQ (a (1,u)) := by
  have hit : projection (l (c 0)) = projection (sectionQ (a (1,0))) := (lp _).trans (h _)
  obtain ⟨j,jp,k⟩ : ∃ j : C(S,LiftN), (∀ z, projection (j z) = f z) ∧
      j (c 0) = sectionQ (a (1,0)) := by
    rcases (fibers _ _).mp hit with e|e
    · exact ⟨l,lp,e.symm⟩
    · exact ⟨invol.comp l,lp,e.symm⟩
  have ji : Function.Injective j := fun x y e => fi
    ((jp x).symm.trans ((congrArg projection e).trans (jp y)))
  refine ⟨j,j.continuous.isClosedEmbedding ji,jp,?_,?_,?_⟩
  · ext z
    constructor
    · rintro ⟨x,e⟩
      rcases (fibers (j x) z).mp ((jp x).trans e) with eq|eq
      · exact .inl ⟨x,eq.symm⟩
      · exact .inr ⟨x,eq.symm⟩
    · rintro (⟨x,rfl⟩|⟨x,rfl⟩) <;> exact ⟨x,(jp x).symm⟩
  · rw [disjoint_left]
    rintro _ ⟨x,rfl⟩ ⟨y,e⟩
    have r : y = x := fi ((jp y).symm.trans ((congrArg projection e).trans (jp x)))
    subst y
    exact invol_free _ e
  · intro u
    apply congrFun (cover.eq_of_comp_eq (j.continuous.comp c.continuous)
      (sectionQ.continuous.comp (a.continuous.comp (continuous_const.prodMk continuous_id)))
      _ 0 k) u
    funext v
    exact (jp _).trans (h v)

/-- All covering and incidence quantifiers here precede the choice of any
finite move set. The embeddings and extensions are topological. -/
theorem fixed_cover_surfaces (g : ℕ) (hg : 0 < g) :
    ∃ S : Type, ∃ t : TopologicalSpace S, letI := t
      T2Space S ∧ CompactSpace S ∧ PathConnectedSpace S ∧ ClosedOriented 2 S ∧
      (∀ z : S, HasSurfaceGenus z g) ∧
      ∃ f : C(S,N), IsClosedEmbedding f ∧ HasBicollar f ∧ IsPathConnected (range f)ᶜ ∧
        (∀ z, Function.Injective (FundamentalGroup.map f z)) ∧
        ∃ (c : C(Cycle,S)) (a : C(Ann,Q)) (H : oldCircle.Homotopy (f.comp c)),
          IsClosedEmbedding c ∧ IsClosedEmbedding a ∧ (∀ z, H z = includeQ (a z)) ∧
          (∀ k : ℤ, (FundamentalGroup.map c 0 (FundamentalGroup.fromPath ⟦loopOnce⟧)) ^ k = 1 →
            k = 0) ∧
          (∃ (s : S) (Z : Set N), IsClosed Z ∧ f s ∈ interior Z ∧
            Disjoint (range includeV ∪ range (includeQ.comp a)) Z) ∧
          ∃ l : C(S,LiftN), IsClosedEmbedding l ∧ (∀ z, projection (l z) = f z) ∧
          projection ⁻¹' range f = range l ∪ range (invol.comp l) ∧
          Disjoint (range l) (range (invol.comp l)) ∧
          (∀ u, l (c u) = sectionQ (a (1,u))) ∧
          (∀ n : ℤ, ∃ b : C(Mobius,N), IsClosedEmbedding b ∧
            (∀ x, b (shrink x) = includedBand n x) ∧
            (∀ z, b (outer z) = includeQ (a z)) ∧
            (∀ u, b (rim u) = f (c u)) ∧ b ⁻¹' range f = range rim ∧
            ∃ j : C(Ann,LiftN), IsClosedEmbedding j ∧
              (∀ z, projection (j z) = b (reflect.q z)) ∧
              (∀ z, j (reflect.turn z) = invol (j z)) ∧
              projection ⁻¹' range b = range j ∧
              (∀ u, j (0,u) = l (c u)) ∧
              j ⁻¹' range l = ({0} : Set I) ×ˢ univ ∧
              (∀ u, j (Concat.mid,u) = annulusAbove n (Concat.mid,u))) ∧
          let K := surfaceImage f (c 0) (accessPath H)
          K ≤ detector.ker ∧
          (∀ n : ℤ, coreN n ^ 2 ∈ K ∧ reverseLabel K (label K (coreN n)) =
            label K (coreN n) ∧ label K (coreN n) ≠ label K 1) ∧
          Function.Injective (fun n : ℤ => label K (coreN n)) := by
  obtain ⟨S,top,haus,comp,pc,ori,gen,f,ef,col,conn,inj,⟨l,_,lp,_⟩,c,a,H,ec,ea,hH,ess,
    reserve,all,labels⟩ := reserved_surfaces g hg
  letI := top
  letI := comp
  have start (u) : a (0,u) = topAnn (Concat.mid,u) :=
    embed_Q.injective ((hH _).symm.trans (H.apply_zero u))
  have finish (u) : f (c u) = includeQ (a (1,u)) :=
    (H.apply_one u).symm.trans (hH _)
  obtain ⟨L,el,pr,split,disj,edge⟩ := adjust_lift (c:=c) (a:=a) ef.injective l lp finish
  refine ⟨S,top,haus,comp,pc,ori,gen,f,ef,col,conn,inj,c,a,H,ec,ea,hH,ess,reserve,L,el,pr,
    split,disj,edge,?_,labels⟩
  intro n
  obtain ⟨b,eb,old,added,bd,cut⟩ := all n
  obtain ⟨j,ej,over,turn,full,rimEq,centre⟩ := extended_annulus n start b eb old added
  have anchored (u : Cycle) : j (0,u) = L (c u) := (rimEq u).trans (edge u).symm
  exact ⟨b,eb,old,added,bd,cut,j,ej,over,turn,full,anchored,
    compatible_rim cut pr ef.injective over turn anchored,centre⟩

end SurfaceConcordance.GraphBuild.Cyclic
