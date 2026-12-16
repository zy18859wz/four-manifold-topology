module

public import Brunnian.Framing.Turn
public import Brunnian.Framing.Twist
public import Brunnian.DiskProduct.Projection

/-!
# The two peripheral factors

The vertical turn generates the normal factor. In dimension one
the longitude is the horizontal turn at normal coordinate one.
The commutation and generating statements hold at the level of
fundamental groups of actual products.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Framing
open Set Function FundamentalGroup Appendix
open DiskProduct (fiber fix product_ext fiber_fst fiber_snd fixed_fst represent trivial_factor)

attribute [local implicit_reducible] DiskProduct.fix DiskProduct.fiber

variable {X Y G : Type} [TopologicalSpace X] [TopologicalSpace Y] [Group G]

def normal (x : X) : FundamentalGroup (X × Circle) (x,1) :=
  FundamentalGroup.map (fiber x) 1 turning

theorem fixed_snd (y : Y) {x : X} (a : FundamentalGroup X x) :
    FundamentalGroup.map ContinuousMap.snd (x,y) (FundamentalGroup.map (fix y) x a) = 1 := by
  obtain ⟨p,rfl⟩ := represent a
  rfl

theorem commute {x : X} {y : Y} (a : FundamentalGroup X x) (b : FundamentalGroup Y y) :
    Commute (FundamentalGroup.map (fiber x) y b) (FundamentalGroup.map (fix y) x a) := by
  apply product_ext
  · rw [map_mul,map_mul,fiber_fst,one_mul,mul_one]
  · rw [map_mul,map_mul,fixed_snd,one_mul,mul_one]

theorem decompose {x : X} (p : FundamentalGroup (X × Circle) (x,1)) :
    ∃ (a : FundamentalGroup X x) (k : ℤ),
      p = (show FundamentalGroup (X × Circle) (x,1) from
        FundamentalGroup.map (fix (1 : Circle)) x a) * normal x ^ k := by
  obtain ⟨k,hk⟩ := turn_generates (FundamentalGroup.map ContinuousMap.snd (x,1) p)
  refine ⟨FundamentalGroup.map ContinuousMap.fst (x,1) p,k,product_ext ?_ ?_⟩
  · erw [normal,map_mul,fixed_fst,map_zpow,fiber_fst,one_zpow,mul_one]
  · erw [normal,map_mul,fixed_snd,map_zpow,fiber_snd,one_mul,hk]

theorem single_ext [SimplyConnectedSpace X] {x : X}
    {a b : FundamentalGroup (X × Circle) (x,1) →* G} (h : a (normal x) = b (normal x)) :
    a = b := by
  ext1 p
  obtain ⟨v,k,rfl⟩ := decompose p
  rw [trivial_factor _ v,map_one,one_mul,map_zpow,h,map_zpow]

def longitudeBase : FundamentalGroup (S 1) start := induced circleSphere 1 turning

def longitude : FundamentalGroup (S 1 × Circle) (start,1) :=
  FundamentalGroup.map (fix (1 : Circle)) start longitudeBase

theorem longitude_commute : Commute (normal start) longitude :=
  commute _ _

theorem longitude_generates (v : FundamentalGroup (S 1) start) :
    ∃ k : ℤ, longitudeBase ^ k = v := by
  obtain ⟨p,rfl⟩ := (induced circleSphere 1).surjective v
  obtain ⟨k,rfl⟩ := turn_generates p
  exact ⟨k,(map_zpow _ _ _).symm⟩

theorem torus_ext {a b : FundamentalGroup (S 1 × Circle) (start,1) →* G}
    (h : a (normal start) = b (normal start)) (l : a longitude = b longitude) : a = b := by
  ext1 p
  obtain ⟨v,k,rfl⟩ := decompose p
  obtain ⟨j,rfl⟩ := longitude_generates v
  rw [map_zpow]
  change a (longitude ^ j * normal start ^ k) = b (longitude ^ j * normal start ^ k)
  rw [map_mul,map_mul,map_zpow,map_zpow,map_zpow,map_zpow,l,h]

end Brunnian.Framing
