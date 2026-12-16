module

public import Brunnian.DiskProduct.Boundary
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Topology.Homotopy.Product
public import Mathlib.Algebra.Group.Subgroup.Ker

/-!
# First projection and its kernel

All basepoints and all projection maps are literal. A loop on a product
is determined up to based homotopy by its two projections.
-/

@[expose] public section
noncomputable section
namespace Brunnian.DiskProduct
open Function CategoryTheory FundamentalGroup

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

def cls {x : X} (p : Path x x) : FundamentalGroup X x :=
  fromPath (Path.Homotopic.Quotient.mk p)

theorem represent {x : X} (g : FundamentalGroup X x) : ∃ p : Path x x, cls p = g := by
  obtain ⟨p,h⟩ := Path.Homotopic.Quotient.mk_surjective g.toPath
  exact ⟨p,End.ext h⟩

theorem composite (g : C(Y,Z)) (f : C(X,Y)) {x : X} (u : FundamentalGroup X x) :
    map g (f x) (map f x u) = map (g.comp f) x u := by
  obtain ⟨p,rfl⟩ := represent u
  rfl

def fiber (x : X) : C(Y,X × Y) := ⟨fun y => (x,y), continuous_const.prodMk continuous_id⟩

def fix (y : Y) : C(X,X × Y) := ⟨fun x => (x,y),continuous_id.prodMk continuous_const⟩

theorem fiber_snd (x : X) {y : Y} (v : FundamentalGroup Y y) :
    map ContinuousMap.snd (x,y) (map (fiber x) y v) = v := by
  obtain ⟨p,rfl⟩ := represent v
  rfl

theorem fiber_fst (x : X) {y : Y} (v : FundamentalGroup Y y) :
    map ContinuousMap.fst (x,y) (map (fiber x) y v) = 1 := by
  obtain ⟨p,rfl⟩ := represent v
  rfl

theorem fiber_injective (x : X) (y : Y) : Injective (map (fiber x) y) :=
  (show LeftInverse (map ContinuousMap.snd (x,y)) (map (fiber x) y)
    from fiber_snd x).injective

theorem fixed_fst (y : Y) {x : X} (v : FundamentalGroup X x) :
    map ContinuousMap.fst (x,y) (map (fix y) x v) = v := by
  obtain ⟨p,rfl⟩ := represent v
  rfl

theorem product_ext {x : X} {y : Y} {p q : FundamentalGroup (X × Y) (x,y)}
    (hf : map ContinuousMap.fst (x,y) p = map ContinuousMap.fst (x,y) q)
    (hs : map ContinuousMap.snd (x,y) p = map ContinuousMap.snd (x,y) q) : p = q := by
  open Path.Homotopic in
    exact End.ext ((prod_projLeft_projRight p.toPath).symm.trans
      ((congrArg₂ Path.Homotopic.prod (congrArg toPath hf) (congrArg toPath hs)).trans
        (prod_projLeft_projRight q.toPath)))

theorem projection_kernel (x : X) (y : Y) :
    (map ContinuousMap.fst (x,y)).ker = (map (fiber x) y).range := by
  ext p
  constructor
  · intro h
    refine ⟨map ContinuousMap.snd (x,y) p,product_ext ?_ (fiber_snd _ _)⟩
    exact (fiber_fst _ _).trans (MonoidHom.mem_ker.mp h).symm
  · rintro ⟨q,rfl⟩
    exact MonoidHom.mem_ker.mpr (fiber_fst _ _)

theorem trivial_factor {Y : Type} [TopologicalSpace Y] [SimplyConnectedSpace Y] (y : Y)
    (g : FundamentalGroup Y y) : g = 1 :=
  End.ext (Subsingleton.elim g.toPath (Path.Homotopic.Quotient.refl y))

theorem projection_iso [SimplyConnectedSpace Y] (x : X) (y : Y) :
    Bijective (map ContinuousMap.fst (x,y)) := by
  refine ⟨fun p q h => product_ext h ?_,fun p => ⟨_,fixed_fst y p⟩⟩
  exact (trivial_factor _ _).trans (trivial_factor _ _).symm

theorem disk_contractible : ContractibleSpace Disk :=
  (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0,Metric.mem_closedBall_self zero_le_one⟩

end Brunnian.DiskProduct
