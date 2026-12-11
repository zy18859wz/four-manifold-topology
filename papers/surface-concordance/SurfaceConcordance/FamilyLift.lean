import SurfaceConcordance.MarkedTracks

/-! Joint continuity for the uniquely specified lifts of a whole track family. -/
noncomputable section
namespace SurfaceConcordance.Track
variable {S X E : Type*} [TopologicalSpace S] [TopologicalSpace X] [TopologicalSpace E]
    {f g : C(S,X)} (p : C(E,X)) (hp : IsCoveringMap (p : E → X)) (F : C(S,E))
    (hf : (p : E → X) ∘ F = f) (T : I → Track f g)
    (cont : Continuous fun z : I × (S × I) => (T z.1).map z.2)

include cont in
/-- The lifts obtained independently on each track fit into one continuous
family. Initial values are forced by the single given lift F. -/
theorem continuous_family_lift : Continuous (fun z : I × (S × I) =>
    (T z.1).liftFrom p hp F hf z.2) := by
  let H : C(I × (I × S),X) := ⟨fun a => ((T a.2.1).map (a.2.2,a.1)).1,
    continuous_fst.comp (cont.comp ((continuous_fst.comp continuous_snd).prodMk
      ((continuous_snd.comp continuous_snd).prodMk continuous_fst)))⟩
  let F' : C(I × S,E) := F.comp .snd
  have h0 (u : I × S) : H (0,u) = p (F' u) :=
    (congrArg Prod.fst ((T u.1).bottom.self_of_nhds u.2)).trans (congrFun hf u.2).symm
  let D := hp.liftHomotopy H F' h0
  have hd (u : I) : (D.comp ⟨fun a : S × I => (a.2,u,a.1),
      continuous_snd.prodMk (continuous_const.prodMk continuous_fst)⟩) =
      (T u).liftFrom p hp F hf :=
    (T u).liftFrom_unique p hp F hf _ (fun a => congrFun (hp.liftHomotopy_lifts H F' h0) _)
      (fun z => hp.liftHomotopy_zero H F' h0 _)
  exact (D.continuous.comp ((continuous_snd.comp continuous_snd).prodMk
    (continuous_fst.prodMk (continuous_fst.comp continuous_snd)))).congr
      (fun z => DFunLike.congr_fun (hd z.1) z.2)

def familyLift : C(I × (S × I),E) :=
  ⟨_,continuous_family_lift p hp F hf T cont⟩

theorem familyLift_projects (z : I × (S × I)) :
    p (familyLift p hp F hf T cont z) = ((T z.1).map z.2).1 :=
  (T z.1).liftFrom_projects p hp F hf z.2
end SurfaceConcordance.Track
