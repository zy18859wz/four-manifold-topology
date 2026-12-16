module

public import Brunnian.Bouquet.GraphCircle
public import Brunnian.Bouquet.GraphMove

/-!
# A graph of intervals is a wedge after moving the endpoints

Path choices in X suffice, with no local hypotheses on X. Both maps
restrict to the given copy of X. The target is the actual finite wedge,
with the continuous mapping universal property.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Bouquet
open Set Function unitInterval ContinuousMap

variable {ι X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    [Finite ι] [CompactSpace X]

theorem Graph.compact (G : Graph ι X Y) : CompactSpace Y := by
  have e : univ = range G.incl ∪ ⋃ i, range (G.arc i) := by
    ext y
    exact ⟨fun _ => (G.cover y).imp_right mem_iUnion.mpr,fun _ => mem_univ _⟩
  constructor
  rw [e]
  exact (isCompact_range G.incl.continuous).union
    (isCompact_iUnion fun i => isCompact_range (G.arc i).continuous)

variable [T2Space X]

namespace Wedge

theorem universal (x : X) (f : C(X,Z)) (g : ι → C(Circle,Z)) (e : ∀ i, g i 1 = f x) :
    ∃! h : C(Wedge x ι,Z), (∀ y, h (base x ι y) = f y) ∧
      ∀ i z, h (loop x i z) = g i z := by
  let p (i : ι) : Path (f x) (f x) :=
    ⟨(g i).comp turn,by simp [e],by simp [e]⟩
  obtain ⟨h,a,b⟩ := (graph x ι).extend f p
  have c (i) (z) : h (loop x i z) = g i z := by
    obtain ⟨t,rfl⟩ := turn_surj z
    exact b i t
  refine ⟨h,⟨a,c⟩,fun k r => ContinuousMap.ext fun y => ?_⟩
  rcases cover x y with ⟨z,rfl⟩|⟨i,z,rfl⟩
  · exact (r.1 z).trans (a z).symm
  · exact (r.2 i z).trans (c i z).symm

end Wedge

namespace Graph
variable [T2Space Y] (G : Graph ι X Y) (x : X)

theorem wedge_preserving (a : ∀ i, Path (G.src i) x) (b : ∀ i, Path (G.dst i) x) :
    ∃ e : Y ≃ₕ Wedge x ι, (∀ z, e (G.incl z) = Wedge.base x ι z) ∧
      ∀ z, e.invFun (Wedge.base x ι z) = G.incl z :=
  G.shift (Wedge.graph x ι) a b

theorem wedge (a : ∀ i, Path (G.src i) x) (b : ∀ i, Path (G.dst i) x) :
    Nonempty (Y ≃ₕ Wedge x ι) :=
  ⟨(G.wedge_preserving x a b).choose⟩

end Graph
end Brunnian.Bouquet
