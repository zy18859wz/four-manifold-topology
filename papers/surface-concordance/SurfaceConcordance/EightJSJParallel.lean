import SurfaceConcordance.EightJSJSmooth

/-! The computed JSJ representatives are displaced from the annulus
rims. Two disjoint full product regions give simultaneous isotopies
to the rim tori without identifying these subspaces by definition. -/
noncomputable section
namespace SurfaceConcordance.GraphBuild.Cut
open Geometric Topology Set Cyclic
open Klein (Ann V joint torus)
open scoped Manifold ContDiff Classical
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def shift (i : Bool) (s : I) : I :=
  ⟨if i then 1-s.val/6 else s.val/6,by
    split <;> constructor <;> linarith [s.property.1,s.property.2]⟩

theorem shift_cont (i : Bool) : Continuous (shift i) := by
  cases i <;> unfold shift <;> apply Continuous.subtype_mk <;> simp <;> fun_prop

theorem shift_inj {i j : Bool} {s t : I} (e : shift i s = shift j t) : i = j ∧ s = t := by
  have h := congrArg Subtype.val e
  cases i <;> cases j <;> simp [shift] at h ⊢
  all_goals first | exact Subtype.ext (by linarith) |
    linarith [s.property.1,s.property.2,t.property.1,t.property.2]

theorem shift_zero (i : Bool) : shift i 0 = endpoint i := by
  cases i <;> apply Subtype.ext <;> norm_num [shift,endpoint]

theorem shift_one (i : Bool) : shift i 1 = adjust (endpoint i) := by
  cases i <;> apply Subtype.ext <;> norm_num [shift,adjust,endpoint]

theorem shift_mem (i : Bool) (s : I) (x : Cycle) : big (shift i s,x) ∈ restA := by
  obtain ⟨ch,_⟩ := surface_closed.2
  intro h
  rw [External.annulus_interior ⟨ch⟩ annular annular_closed.injective] at h
  obtain ⟨⟨r,y⟩,hr,e⟩ := h
  have eq : adjust r = shift i s := congrArg Prod.fst (big_inj ((adjust_eq r y).trans e))
  have v := congrArg Subtype.val eq
  apply hr
  change r = 0 ∨ r = 1
  cases i
  · left
    apply Subtype.ext
    norm_num [adjust,shift] at v
    change r.val = (0:ℝ)
    linarith [r.property.1,s.property.2]
  · right
    apply Subtype.ext
    norm_num [adjust,shift] at v
    change r.val = (1:ℝ)
    linarith [r.property.2,s.property.2]

def through (i : Bool) : C(Ann,↥restA) :=
  ⟨fun z => ⟨_,shift_mem i z.1 z.2⟩,
    (big.continuous.comp (((shift_cont i).comp continuous_fst).prodMk continuous_snd)).subtype_mk _⟩

def parallel (i : Bool) : C(I × Tor,N) :=
  fiber.comp ⟨fun z => (through i (z.1,z.2.1),z.2.2),
    ((through i).continuous.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
      (continuous_snd.comp continuous_snd)⟩

theorem parallel_unique {i j : Bool} {a b : I × Tor} (e : parallel i a = parallel j b) :
    i = j ∧ a = b := by
  have h : (through i (a.1,a.2.1),a.2.2) = (through j (b.1,b.2.1),b.2.2) :=
    fiber_closed.injective e
  have k : (shift i a.1,a.2.1) = (shift j b.1,b.2.1) :=
    big_inj (congrArg Subtype.val (Prod.mk.inj h).1)
  obtain ⟨ij,ab⟩ := shift_inj (Prod.mk.inj k).1
  exact ⟨ij,Prod.ext ab (Prod.ext (Prod.mk.inj k).2 (Prod.mk.inj h).2)⟩

theorem parallel_start (i : Bool) (z : Tor) : parallel i (0,z) = cut i z := by
  have e : through i (0,z.1) = intoR (rimBase i z.1) := by
    apply Subtype.ext
    change big (shift i 0,z.1) = big (endpoint i,z.1)
    rw [shift_zero]
  exact congrArg (fun a : ↥restA => fiber (a,z.2)) e

/-- Exactly the tori over the two original boundary curves of A,
expressed in terms of the fold to the first copy of the thickening. -/
def manuscriptTorus (i : Bool) : Set N :=
  {p | ∃ (x : Cycle) (t : I), fold p = attach.L (annular (endpoint i,x),t)}

theorem parallel_end (i : Bool) :
    range (fun z : Tor => parallel i (1,z)) = manuscriptTorus i := by
  have endval (x : Cycle) : restMap (through i (1,x)) = annular (endpoint i,x) := by
    change big (shift i 1,x) = _
    rw [shift_one,adjust_eq]
  ext p
  constructor
  · rintro ⟨⟨x,u⟩,rfl⟩
    obtain ⟨t,e⟩ := fiber_fold (through i (1,x)) u
    rw [endval] at e
    exact ⟨x,t,e⟩
  · rintro ⟨x,t,h⟩
    rw [← endval] at h
    obtain ⟨u,e⟩ := fiber_full _ p t h
    exact ⟨(x,u),e⟩

theorem parallel_tori :
    Pairwise (fun i j => Disjoint (range (parallel i)) (range (parallel j))) ∧
    ∀ i, IsClosedEmbedding (parallel i) ∧ (∀ z,parallel i (0,z) = cut i z) ∧
      range (fun z : Tor => parallel i (1,z)) = manuscriptTorus i := by
  refine ⟨?_,fun i => ⟨(parallel i).continuous.isClosedEmbedding
    (fun _ _ e => (parallel_unique e).2),parallel_start i,parallel_end i⟩⟩
  intro i j ne
  apply disjoint_left.mpr
  rintro _ ⟨x,rfl⟩ ⟨y,h⟩
  exact ne (parallel_unique h.symm).1

end SurfaceConcordance.GraphBuild.Cut
