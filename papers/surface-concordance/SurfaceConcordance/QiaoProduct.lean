import SurfaceConcordance.QiaoTarget
import Mathlib.Topology.Homotopy.Product
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-! Product-cover comparison for the unsplit self-intersection sum.
No injectivity hypothesis on the surface group is used. -/
noncomputable section
namespace SurfaceConcordance.Qiao
open CategoryTheory Raised
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {S X E : Type*} [TopologicalSpace S] [TopologicalSpace X] [TopologicalSpace E]

def zeroReal (Y : Type*) [TopologicalSpace Y] : C(Y,Y × ℝ) :=
  ⟨fun y => (y,0),continuous_id.prodMk continuous_const⟩
def zeroCircle (Y : Type*) [TopologicalSpace Y] : C(Y,Y × Circle) :=
  ⟨fun y => (y,((0:ℝ) : Circle)),continuous_id.prodMk continuous_const⟩

theorem map_comp {Y : Type*} [TopologicalSpace Y] (f : C(S,X)) (g : C(X,Y)) (s : S)
    (a : FundamentalGroup S s) :
    FundamentalGroup.map (g.comp f) s a =
      FundamentalGroup.map g (f s) (FundamentalGroup.map f s a) := by
  apply End.ext
  exact Path.Homotopic.Quotient.map_comp

theorem zeroReal_surjective (v : E) :
    Function.Surjective (FundamentalGroup.map (zeroReal E) v) := by
  intro b
  let a := FundamentalGroup.map (ContinuousMap.fst : C(E × ℝ,E)) (v,0) b
  refine ⟨a,End.ext ?_⟩
  let u : Path.Homotopic.Quotient (v,(0:ℝ)) (v,0) := (FundamentalGroup.map (zeroReal E) v a).asHom
  let t : Path.Homotopic.Quotient (v,(0:ℝ)) (v,0) := b.asHom
  change u = t
  have l : Path.Homotopic.projLeft u = Path.Homotopic.projLeft t := by
    obtain ⟨γ,hγ⟩ := Path.Homotopic.Quotient.mk_surjective b.toPath
    have e : FundamentalGroup.fromPath ⟦γ⟧ = b := End.ext hγ
    subst b
    rfl
  have r : Path.Homotopic.projRight u = Path.Homotopic.projRight t := Subsingleton.elim _ _
  exact (Path.Homotopic.prod_projLeft_projRight u).symm.trans
    ((congrArg₂ Path.Homotopic.prod l r).trans (Path.Homotopic.prod_projLeft_projRight t))

theorem bottom_surjective (F : C(S,E)) (s : S) (onto : Function.Surjective (FundamentalGroup.map F s)) :
    Function.Surjective (FundamentalGroup.map ((zeroReal E).comp F) s) := by
  intro g
  obtain ⟨b,rfl⟩ := zeroReal_surjective (F s) g
  obtain ⟨a,rfl⟩ := onto b
  exact ⟨a,map_comp _ _ _ _⟩

variable (p : C(E,X)) (v : E)
abbrev ambientHom := FundamentalGroup.map (zeroCircle X) (p v)
abbrev ambientGroup := pointedSubgroup (productProjection p) (v,(0:ℝ))

theorem mapsSubgroup : ∀ a ∈ pointedSubgroup p v, ambientHom p v a ∈ ambientGroup p v := by
  rintro _ ⟨b,rfl⟩
  refine ⟨FundamentalGroup.map (zeroReal E) v b,?_⟩
  exact (map_comp (zeroReal E) (productProjection p) v b).symm.trans (map_comp p (zeroCircle X) v b)

def push := transfer _ _ (ambientHom p v) (mapsSubgroup p v)

variable [PathConnectedSpace E]

theorem label_zero (a b : E) (e : p a = p b) :
    onLabel _ _ (ambientHom p v) (mapsSubgroup p v) (fiberPairLabel p v a b e) =
      fiberPairLabel (productProjection p) (v,0) (a,0) (b,0) (Prod.ext e rfl) := by
  let α := PathConnectedSpace.somePath v a
  let β := PathConnectedSpace.somePath v b
  let α₀ : Path (v,(0:ℝ)) (a,0) := α.map (zeroReal E).continuous
  let β₀ : Path (v,(0:ℝ)) (b,0) := β.map (zeroReal E).continuous
  rw [fiberPairLabel_eq_of_paths p v e α β,
    fiberPairLabel_eq_of_paths (productProjection p) (v,0) _ α₀ β₀]
  apply congrArg (label _)
  apply End.ext
  let Z := FundamentalGroupoid.map (zeroCircle X)
  let P := FundamentalGroupoid.map p
  change Z.map (P.map (FundamentalGroupoid.fromPath ⟦α⟧) ≫
    eqToHom (congrArg FundamentalGroupoid.mk e) ≫ inv (P.map (FundamentalGroupoid.fromPath ⟦β⟧))) = _
  rw [Functor.map_comp,Functor.map_comp,Functor.map_inv,eqToHom_map]
  rfl

theorem label_same_height (a b : E) (e : p a = p b) (t : ℝ) :
    onLabel _ _ (ambientHom p v) (mapsSubgroup p v) (fiberPairLabel p v a b e) =
      fiberPairLabel (productProjection p) (v,0) (a,t) (b,t) (Prod.ext e rfl) := by
  rw [label_zero]
  let j (u : E) : C(ℝ,E × ℝ) := ⟨fun r => (u,r), continuous_const.prodMk continuous_id⟩
  exact (fiberPairLabel_eq_of_joined (productProjection p) (v,0) (j a) (j b)
    (fun _ => Prod.ext e rfl) (PathConnectedSpace.joined 0 t)).symm

end SurfaceConcordance.Qiao
