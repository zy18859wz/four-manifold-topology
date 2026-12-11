import SurfaceConcordance.BlockStrip

/-! The two compact subspaces and their exact intersection. -/
noncomputable section
namespace SurfaceConcordance.GraphBuild
open Geometric Topology Set
open Klein (Ann V joint torus)
open scoped Manifold ContDiff
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Cut
open Cyclic

def intoR : C(↥outside,↥restA) :=
  ⟨fun s => ⟨s.val,outside_rest s.property⟩,continuous_subtype_val.subtype_mk _⟩
def piece : C(↥outside × Cycle,N) :=
  fiber.comp ⟨fun z => (intoR z.1,z.2),
    (intoR.continuous.comp continuous_fst).prodMk continuous_snd⟩
theorem piece_closed : IsClosedEmbedding piece := by
  apply piece.continuous.isClosedEmbedding
  intro x y h
  have e := fiber_closed.injective h
  exact Prod.ext (Subtype.ext (congrArg (fun z : ↥restA × Cycle => z.1.val) e)) (congrArg (fun p : ↥restA × Cycle => p.2) e)
theorem piece_fold (x : ↥outside × Cycle) :
    ∃ t, fold (piece x) = attach.L (x.1.val,t) := fiber_fold (intoR x.1) x.2

def window : C(Ann × I,M) := attach.L.comp
  ⟨fun z => (big z.1,z.2),(big.continuous.comp continuous_fst).prodMk continuous_snd⟩
theorem window_inj : Function.Injective window :=
  fun _ _ e => Prod.ext (big_inj (congrArg Prod.fst (attach.inj_left e)))
    (congrArg (fun p : Q => p.2) (attach.inj_left e))

def wedge := range window ∪ range attach.R
def other := fold ⁻¹' wedge
theorem closed_wedge : IsClosed wedge :=
  (isCompact_range window.continuous).isClosed.union (isCompact_range attach.R.continuous).isClosed
theorem closed_other : IsClosed other := closed_wedge.preimage fold.continuous
instance : CompactSpace ↥wedge := isCompact_iff_compactSpace.mp closed_wedge.isCompact
instance : CompactSpace ↥other := isCompact_iff_compactSpace.mp closed_other.isCompact

theorem window_iff (s : Surface) (t : I) : attach.L (s,t) ∈ wedge ↔ s ∈ range big := by
  constructor
  · rintro (⟨⟨a,r⟩,e⟩|⟨v,e⟩)
    · exact ⟨a,congrArg Prod.fst (attach.inj_left e)⟩
    · obtain ⟨a,h,_⟩ := (attach.cross _ _).mp e.symm
      have k : annular a = s := congrArg Prod.fst h
      rw [← k]
      exact interior_subset (small_inside a)
  · rintro ⟨a,rfl⟩
    exact .inl ⟨(a,t),rfl⟩

theorem in_piece (a : ↥restA) (u : Cycle) :
    fiber (a,u) ∈ range piece ↔ a.val ∈ outside := by
  constructor
  · rintro ⟨x,e⟩
    have k : x.1.val = a.val :=
      congrArg (fun z : ↥restA × Cycle => z.1.val) (fiber_closed.injective e)
    exact k ▸ x.1.property
  · intro h
    exact ⟨(⟨a.val,h⟩,u),rfl⟩

theorem in_other (a : ↥restA) (u : Cycle) :
    fiber (a,u) ∈ other ↔ a.val ∈ range big := by
  obtain ⟨t,h⟩ := fiber_fold a u
  change fold (fiber (a,u)) ∈ wedge ↔ _
  rw [h]
  exact window_iff _ _

theorem whole : range piece ∪ other = univ := by
  apply eq_univ_of_forall
  intro x
  have hx : fold x ∈ range attach.L ∪ range attach.R := by rw [attach.exhaust]; trivial
  rcases hx with ⟨⟨s,t⟩,h⟩ | h
  · by_cases b : s ∈ range big
    · right
      change fold x ∈ wedge
      rw [← h]
      exact (window_iff s t).mpr b
    · have k : s ∈ outside := fun e => b (interior_subset e)
      obtain ⟨u,hu⟩ := fiber_full (intoR ⟨s,k⟩) x t h.symm
      exact .inl ⟨(⟨s,k⟩,u),hu⟩
  · exact .inr (.inr h)

def endpoint : Bool → I | false => 0 | true => 1
theorem endpoint_edge (i : Bool) (x : Cycle) : big (endpoint i,x) ∈ outside :=
  (big_outside _).mpr (by cases i; exact .inl rfl; exact .inr rfl)

def rimBase (i : Bool) : C(Cycle,↥outside) :=
  ⟨fun x => ⟨big (endpoint i,x),endpoint_edge i x⟩,
    (big.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
def cut (i : Bool) : C(Tor,N) :=
  piece.comp ⟨fun z => (rimBase i z.1,z.2),
    ((rimBase i).continuous.comp continuous_fst).prodMk continuous_snd⟩

theorem cut_unique {i j : Bool} {x y : Tor} (e : cut i x = cut j y) : i = j ∧ x = y := by
  have h := piece_closed.injective e
  have k : (endpoint i,x.1) = (endpoint j,y.1) :=
    big_inj (congrArg (fun z : ↥outside × Cycle => z.1.val) h)
  refine ⟨?_,Prod.ext (congrArg Prod.snd k) (congrArg (fun p : ↥outside × Cycle => p.2) h)⟩
  have l := congrArg Prod.fst k
  cases i <;> cases j <;> simp [endpoint] at l ⊢

theorem common : range piece ∩ other = ⋃ i, range (cut i) := by
  ext y
  constructor
  · rintro ⟨⟨⟨s,u⟩,rfl⟩,h⟩
    obtain ⟨⟨t,x⟩,e⟩ := (in_other (intoR s) u).mp h
    have k : big (t,x) ∈ outside := e.symm ▸ s.property
    have he : t = 0 ∨ t = 1 := (big_outside _).mp k
    rw [mem_iUnion]
    rcases he with rfl|rfl
    · exact ⟨false,(x,u),congrArg piece (Prod.ext (Subtype.ext e) rfl)⟩
    · exact ⟨true,(x,u),congrArg piece (Prod.ext (Subtype.ext e) rfl)⟩
  · rw [mem_iUnion]
    rintro ⟨i,⟨x,u⟩,rfl⟩
    exact ⟨⟨(rimBase i x,u),rfl⟩,(in_other (intoR (rimBase i x)) u).mpr
      ⟨(endpoint i,x),rfl⟩⟩

end Cut
end SurfaceConcordance.GraphBuild
