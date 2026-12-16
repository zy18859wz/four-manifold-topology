module

public import Brunnian.Branched.Local
public import Mathlib.Topology.Subpath
import Mathlib.Analysis.Convex.Contractible

/-!
# Small open charts and homotopies of paths

The covering construction uses simply connected neighborhoods and
local path connectedness. Both follow from the given smooth charts
by intersecting their half-space models with Euclidean balls.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Classifying
open Set Function Filter Topology
open Path.Homotopic.Quotient

variable {X : Type} [TopologicalSpace X] {x y z : X} {U W : Set X}

/-- A simply connected open neighborhood at each point. -/
structure Neighborhoods (X : Type) [TopologicalSpace X] where
  patch : X → Set X
  center : ∀ x, x ∈ patch x
  isOpen : ∀ x, IsOpen (patch x)
  simple : ∀ x, IsSimplyConnected (patch x)

theorem neighborhoods {n : ℕ} (A : Body n) : Nonempty (Neighborhoods A.pts) := by
  have h (x : A.pts) : ∃ U : Set A.pts, x ∈ U ∧ IsOpen U ∧ IsSimplyConnected U := by
    obtain ⟨U,W,hU,hW,hx,f,hf⟩ := A.manifold.2.2 _ x.property
    have hm := hf.maps ⟨x.property,hx⟩
    obtain ⟨r,hr,hrW⟩ := Metric.isOpen_iff.mp hW _ hm.2
    let B := Metric.ball (f x.val) r
    have hxB : f x.val ∈ B := Metric.mem_ball_self hr
    obtain ⟨R,hR,he,hd⟩ := hf.pre_open (show IsOpen B from Metric.isOpen_ball)
    rw [inter_assoc,inter_assoc,inter_eq_right.mpr (show B ⊆ W from hrW)] at hd
    have hxR : x.val ∈ R := (he.ge ⟨⟨x.property,hx⟩,hxB⟩).2
    let := ((Branched.convex_half n).inter (convex_ball _ _)).contractibleSpace
      (show (half n ∩ B).Nonempty from ⟨_,hm.1,hxB⟩)
    let e := SmoothCoverOn.asSubtype (X := A.pts) (A := A.pts ∩ (U ∩ R)) (U := U ∩ R)
      inter_subset_left (fun _ hx => ⟨And.intro hx,And.right⟩)
    exact ⟨Subtype.val ⁻¹' (U ∩ R),⟨hx,hxR⟩,(hU.inter hR).preimage continuous_subtype_val,
      (e.symm.trans hd.homeo).toHomotopyEquiv.simplyConnectedSpace⟩
  choose s hs ho hc using h
  exact ⟨⟨s,hs,ho,hc⟩⟩

/-- A homotopy class admits a representative in the indicated set. -/
def Within (U : Set X) (γ : Path.Homotopic.Quotient x y) : Prop :=
  ∃ α : Path x y, (∀ t, α t ∈ U) ∧ mk α = γ

namespace Within
variable {γ δ : Path.Homotopic.Quotient x y}

theorem mono (h : Within U γ) (hs : U ⊆ W) : Within W γ := by
  obtain ⟨p,hp,rfl⟩ := h
  exact ⟨p,fun t => hs (hp t),rfl⟩

theorem refl (hx : x ∈ U) : Within U (.refl x) := ⟨.refl _,fun _ => hx,mk_refl _⟩

theorem symm (h : Within U γ) : Within U γ.symm := by
  obtain ⟨p,hp,rfl⟩ := h
  exact ⟨p.symm,fun _ => hp _,mk_symm _⟩

theorem trans {β : Path.Homotopic.Quotient y z} (h : Within U γ) (h' : Within U β) :
    Within U (γ.trans β) := by
  obtain ⟨p,hp,rfl⟩ := h
  obtain ⟨q,hq,rfl⟩ := h'
  have hr : range (p.trans q) ⊆ U := by
    rw [Path.trans_range]
    exact union_subset (range_subset_iff.mpr hp) (range_subset_iff.mpr hq)
  exact ⟨p.trans q,range_subset_iff.mp hr,mk_trans _ _⟩

theorem path_class_eq (h : Within U γ) (h' : Within U δ) (hs : IsSimplyConnected U) :
    γ = δ := by
  let := hs.simplyConnectedSpace
  obtain ⟨p,hp,rfl⟩ := h
  obtain ⟨q,hq,rfl⟩ := h'
  let a : U := ⟨x,p.source ▸ hp 0⟩
  let b : U := ⟨y,p.target ▸ hp 1⟩
  let P : Path a b := {
    toFun := fun t => ⟨p t,hp t⟩
    continuous_toFun := p.continuous.subtype_mk _
    source' := Subtype.ext p.source
    target' := Subtype.ext p.target }
  let Q : Path a b := {
    toFun := fun t => ⟨q t,hq t⟩
    continuous_toFun := q.continuous.subtype_mk _
    source' := Subtype.ext q.source
    target' := Subtype.ext q.target }
  exact Path.Homotopic.Quotient.eq.mpr ((SimplyConnectedSpace.paths_homotopic P Q).map
    ⟨Subtype.val,continuous_subtype_val⟩)

end Within

namespace Neighborhoods
variable (N : Neighborhoods X) [PathConnectedSpace X]

def radial (i t : X) : Path.Homotopic.Quotient i t := by
  classical
  exact if h : t ∈ N.patch i then
    .mk (((N.simple i).isPathConnected.joinedIn _ (N.center i) _ h).choose)
  else .mk (PathConnectedSpace.somePath i t)

theorem radial_within (i : X) {t : X} (h : t ∈ N.patch i) :
    Within (N.patch i) (N.radial i t) := by
  rw [radial,dite_eq_left h]
  exact ⟨_,((N.simple i).isPathConnected.joinedIn _ (N.center i) _ h).choose_spec,rfl⟩

@[simp] theorem radial_self (i : X) : N.radial i i = .refl i :=
  (N.radial_within i (N.center i)).path_class_eq (.refl (N.center i)) (N.simple i)

def across (i j t : X) : Path.Homotopic.Quotient i j :=
  (N.radial i t).trans (N.radial j t).symm

@[simp] theorem across_self (i t : X) : N.across i i t = .refl i :=
  trans_symm _

theorem across_comp (i j k t : X) : (N.across i j t).trans (N.across j k t) = N.across i k t := by
  simp only [across,trans_assoc]
  rw [← trans_assoc (N.radial j t).symm,symm_trans,refl_trans]

theorem across_constant [LocallyPathConnectedSpace X] {i j t : X}
    (ht : t ∈ N.patch i ∩ N.patch j) :
    ∀ᶠ s in 𝓝 t, N.across i j s = N.across i j t := by
  have h := ((N.isOpen i).inter (N.isOpen j)).mem_nhds ht
  obtain ⟨U,⟨hU,hc⟩,hs⟩ := (path_connected_basis t).mem_iff.mp h
  filter_upwards [hU] with s hUs
  obtain ⟨γ,hγ⟩ := hc.joinedIn _ (mem_of_mem_nhds hU) _ hUs
  have hw : Within U (.mk γ) := ⟨γ,hγ,rfl⟩
  have h₁ := ((N.radial_within i ht.1).trans (hw.mono (hs.trans inter_subset_left))).path_class_eq
    (N.radial_within i (hs hUs).1) (N.simple i)
  have h₂ := ((hw.mono (hs.trans inter_subset_right)).symm.trans
    (N.radial_within j ht.2).symm).path_class_eq
    (N.radial_within j (hs hUs).2).symm (N.simple j)
  rw [across,across,← h₁,← h₂,trans_assoc,← trans_assoc (.mk γ),trans_symm,refl_trans]

end Neighborhoods
end Brunnian.Classifying
