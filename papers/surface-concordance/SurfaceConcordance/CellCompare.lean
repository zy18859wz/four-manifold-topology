import SurfaceConcordance.CellCollar

/-! Comparing the restricted and ambient labels. The comparison uses the
entire prescribed lifted whisker, which may leave the open set. -/
noncomputable section
namespace SurfaceConcordance.Interior
open Topology Set CategoryTheory Geometric Sphere SpatialCount CircleCount
open scoped Manifold ContDiff
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {W E S : Type*} [TopologicalSpace W] [TopologicalSpace E] [TopologicalSpace S]
  {U K : Set W} (D : Push U K) (p : C(E,W)) (hp : IsCoveringMap (p : E → W))
  (w : E) (u : pre U p) (ν : Path w u.val)

def change := groupChange (incl U) D.equivalence (proj U p u) (ν.map p.continuous)

theorem square (a : FundamentalGroup (pre U p) u) :
    change D p w u ν (FundamentalGroup.map (proj U p) u a) =
      FundamentalGroup.map p w (surfaceHom (incl (pre U p)) u ν a) := by
  obtain ⟨γ,eq⟩ := Path.Homotopic.Quotient.mk_surjective a.toPath
  have k : FundamentalGroup.fromPath ⟦γ⟧ = a := End.ext eq
  subst a
  let P := FundamentalGroupoid.map p
  let v := FundamentalGroupoid.fromPath ⟦ν⟧
  apply End.ext
  change P.map v ≫ P.map (FundamentalGroupoid.fromPath ⟦γ.map (incl (pre U p)).continuous⟧) ≫
    inv (P.map v) = P.map (v ≫ _ ≫ inv v)
  rw [Functor.map_comp,Functor.map_comp,Functor.map_inv]
  rfl

include hp in
theorem membership (g) : change D p w u ν g ∈ pointedSubgroup p w ↔
    g ∈ pointedSubgroup (proj U p) u := by
  constructor
  · rintro ⟨a,h⟩
    obtain ⟨k,rfl⟩ := (External.pi_one_equiv _ (D.lift p hp).equivalence u ν).2 a
    exact ⟨k,(change D p w u ν).injective ((square D p w u ν k).trans h)⟩
  · rintro ⟨k,rfl⟩
    exact ⟨_,(square D p w u ν k).symm⟩

variable [PathConnectedSpace E] [PathConnectedSpace (pre U p)]

theorem pair (a b : pre U p) (eq : proj U p a = proj U p b) :
    Relabel.labels (change D p w u ν) (membership D p hp w u ν)
      (fiberPairLabel (proj U p) u a b eq) =
      fiberPairLabel p w a.val b.val (congrArg Subtype.val eq) := by
  let α := PathConnectedSpace.somePath u a
  let β := PathConnectedSpace.somePath u b
  let j := incl (pre U p)
  rw [fiberPairLabel_eq_of_paths _ _ _ α β,
    fiberPairLabel_eq_of_paths _ _ _ (ν.trans (α.map j.continuous)) (ν.trans (β.map j.continuous))]
  change label (pointedSubgroup p w) (change D p w u ν (loopFromPaths (FundamentalGroupoid.map (proj U p))
    (FundamentalGroupoid.fromPath ⟦α⟧) (FundamentalGroupoid.fromPath ⟦β⟧) (congrArg FundamentalGroupoid.mk eq))) = _
  apply congrArg (label _)
  apply End.ext
  let Z := FundamentalGroupoid.map (incl U)
  let Q := FundamentalGroupoid.map (proj U p)
  let P := FundamentalGroupoid.map p
  let v := FundamentalGroupoid.fromPath ⟦ν⟧
  let A := FundamentalGroupoid.fromPath ⟦α⟧
  let B := FundamentalGroupoid.fromPath ⟦β⟧
  change P.map v ≫ Z.map (Q.map A ≫ eqToHom (congrArg FundamentalGroupoid.mk eq) ≫
    inv (Q.map B)) ≫ inv (P.map v) =
    P.map (v ≫ (FundamentalGroupoid.map j).map A) ≫
    eqToHom (congrArg FundamentalGroupoid.mk (congrArg Subtype.val eq)) ≫
    inv (P.map (v ≫ (FundamentalGroupoid.map j).map B))
  simp only [Functor.map_comp,Functor.map_inv,eqToHom_map,IsIso.inv_comp,Category.assoc]
  rfl

variable {f g : C(S,U)} (A : Track f g) (R : C(S,pre U p))
  (hr : (proj U p : pre U p → U) ∘ R = f) (F : C(S,E)) (hf : (p : E → W) ∘ F = (incl U).comp f)
  (same : ∀ s, (R s).val = F s)

def incidences : Inclusion A.map (A.intoAmbient (incl U)).map where
  pair := orderedIntoAmbient (incl U) Subtype.val_injective A
  embedding := (orderedIntoAmbient (incl U) Subtype.val_injective A).isEmbedding
  clopen := by rw [(orderedIntoAmbient (incl U) Subtype.val_injective A).surjective.range_eq]; exact isClopen_univ
  swap := fun _ => rfl

include same in
theorem lifted :
    (incl (pre U p)).comp (A.liftFrom (proj U p) (hp.restrictPreimage U) R hr) =
      (A.intoAmbient (incl U)).liftFrom p hp F hf := by
  apply Track.liftFrom_unique
  · exact fun z => congrArg Subtype.val (A.liftFrom_projects _ _ _ hr z)
  · exact fun s => (congrArg Subtype.val (A.liftFrom_start _ _ _ hr s)).trans (same s)

include same in
theorem returns {f : C(S,U)} (A : Track f f)
    (hr : (proj U p : pre U p → U) ∘ R = f) (hf : (p : E → W) ∘ F = (incl U).comp f) :
    A.terminalLift (proj U p) (hp.restrictPreimage U) R hr = R ↔
      (A.intoAmbient (incl U)).terminalLift p hp F hf = F := by
  have e (s : S) : (A.terminalLift (proj U p) (hp.restrictPreimage U) R hr s).val =
      (A.intoAmbient (incl U)).terminalLift p hp F hf s :=
    DFunLike.congr_fun (lifted p hp A R hr F hf same) (s,1)
  constructor
  · intro h; exact ContinuousMap.ext fun s => (e s).symm.trans
      ((congrArg Subtype.val (DFunLike.congr_fun h s)).trans (same s))
  · intro h; exact ContinuousMap.ext fun s => Subtype.ext
      ((e s).trans ((DFunLike.congr_fun h s).trans (same s).symm))

end SurfaceConcordance.Interior
