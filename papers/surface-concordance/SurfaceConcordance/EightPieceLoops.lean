import SurfaceConcordance.BlockFold

/-! The two coordinate loops in the actual punctured torus can be sent
to any pair of loops in a based space. The folding used below is constant
on each narrow arc. -/
noncomputable section
namespace SurfaceConcordance.GraphBuild.Cut
open Topology Set
open Klein (V)
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace TileLoops
abbrev a := smallArc 0
abbrev b := smallArc 1

def outward : Path a b :=
  ⟨wide,(along_edge _ _ (.inl rfl)),(along_edge _ _ (.inr rfl))⟩

def inward : Path a b := ⟨smallArc,rfl,rfl⟩

def around : Path a a := outward.trans inward.symm

theorem compress {X : Type} [TopologicalSpace X] {x : X} (p : Path x x) :
    ∃ f : C(Cycle,X), (∀ u, f (smallArc u) = x) ∧
      ∀ t, f (around t) = (p.trans (Path.refl x)) t := by
  obtain ⟨f,l,r⟩ := paste_ranges wide smallArc
    (along_inj _ _ (by norm_num) (by norm_num) (by norm_num))
    (along_inj _ _ (by norm_num) (by norm_num) (by norm_num))
    (along_cover _ _ (by norm_num) (by norm_num)) p.toContinuousMap (.const _ x) (by
      intro u v e
      rcases along_meet _ _ (by norm_num) (by norm_num) e with ⟨rfl,_⟩|⟨rfl,_⟩
      · exact p.source
      · exact p.target)
  refine ⟨f,r,fun t => ?_⟩
  rw [around,Path.trans_apply,Path.trans_apply]
  split
  · exact l _
  · exact r _

theorem small_mem (t : I) : smallArc t ∈ innerArc := by
  rw [← small_range]
  exact mem_range_self _

def row : C(Cycle × I,Tile) :=
  ⟨fun p => ⟨(p.1,smallArc p.2),.inr ⟨trivial,small_mem _⟩⟩,
    (continuous_fst.prodMk (smallArc.continuous.comp continuous_snd)).subtype_mk _⟩
def col : C(Cycle × I,Tile) :=
  ⟨fun p => ⟨(smallArc p.2,p.1),.inl ⟨small_mem _,trivial⟩⟩,
    ((smallArc.continuous.comp continuous_snd).prodMk continuous_fst).subtype_mk _⟩

def origin : Tile := row (a,0)
def across : Path origin origin :=
  around.map (f:=fun x => row (x,0)) (row.continuous.comp (continuous_id.prodMk continuous_const))
def upward : Path origin origin :=
  around.map (f:=fun x => col (x,0)) (col.continuous.comp (continuous_id.prodMk continuous_const))

theorem axes {X : Type} [TopologicalSpace X] {x : X} (p q : Path x x) :
    ∃ (f : C(Tile,X)) (h : f origin = x),
      FundamentalGroup.mapOfEq f h (FundamentalGroup.fromPath ⟦across⟧) =
        FundamentalGroup.fromPath ⟦p⟧ ∧
      FundamentalGroup.mapOfEq f h (FundamentalGroup.fromPath ⟦upward⟧) =
        FundamentalGroup.fromPath ⟦q⟧ := by
  obtain ⟨g,gm,gl⟩ := compress p
  obtain ⟨k,km,kl⟩ := compress q
  have i : Function.Injective smallArc :=
    along_inj _ _ (by norm_num) (by norm_num) (by norm_num)
  have ir : Function.Injective row := by
    intro u v e
    have z : (u.1,smallArc u.2) = (v.1,smallArc v.2) := congrArg Subtype.val e
    exact Prod.ext (Prod.mk.inj z).1 (i (Prod.mk.inj z).2)
  have ic : Function.Injective col := by
    intro u v e
    have z : (smallArc u.2,u.1) = (smallArc v.2,v.1) := congrArg Subtype.val e
    exact Prod.ext (Prod.mk.inj z).2 (i (Prod.mk.inj z).1)
  have cover : ∀ t, t ∈ range row ∨ t ∈ range col := by
    rintro ⟨⟨u,v⟩,h⟩
    rcases h with hu|hv
    · obtain ⟨w,rfl⟩ := (show u ∈ range smallArc from small_range.symm ▸ hu.1)
      exact .inr ⟨(v,w),rfl⟩
    · obtain ⟨w,rfl⟩ := (show v ∈ range smallArc from small_range.symm ▸ hv.2)
      exact .inl ⟨(u,w),rfl⟩
  obtain ⟨f,l,r⟩ := paste_ranges row col ir ic cover (g.comp .fst) (k.comp .fst) (by
    intro u v e
    have z : (u.1,smallArc u.2) = (smallArc v.2,v.1) := congrArg Subtype.val e
    change g u.1 = k v.1
    rw [(Prod.mk.inj z).1,← (Prod.mk.inj z).2,gm,km])
  have h : f origin = x := (l (a,0)).trans (gm 0)
  have m (u : Path origin origin) (v : Path x x)
      (e : ∀ t, f (u t) = (v.trans (Path.refl x)) t) :
      FundamentalGroup.mapOfEq f h (FundamentalGroup.fromPath ⟦u⟧) =
        FundamentalGroup.fromPath ⟦v⟧ := by
    rw [FundamentalGroup.mapOfEq_apply]
    have eq : (u.map f.continuous).cast h.symm h.symm = v.trans (Path.refl x) := by
      ext t
      exact e t
    change FundamentalGroup.fromPath ⟦(u.map f.continuous).cast h.symm h.symm⟧ = _
    rw [eq]
    apply congrArg FundamentalGroup.fromPath
    exact Quotient.sound (Path.Homotopic.trans_refl v)
  exact ⟨f,h,m across p (fun t => (l (around t,0)).trans (gl t)),
    m upward q (fun t => (r (around t,0)).trans (kl t))⟩

end TileLoops
end SurfaceConcordance.GraphBuild.Cut
