module

public import Brunnian.Bing.Joining

/-!
# Corner straightening in dimension three

The local rounding takes place *in* the three-manifold, away from any
closed set disjoint from the two attaching circles. Its input has no
topological type requirement on the union and its output is local
smoothness with the indicated boundary. We establish the topology
of the union separately before applying smoothing uniqueness.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Bing
open Set Function

/-- An ambient motion of the containing three-manifold rounds the
attaching corners, carrying the indicated boundary with it. -/
structure Rounded {N U : Region} (b c h : V → V)
    (H : Motion false N (N \ U)) : Prop where
  manifold : ManifoldDim 3 (H.last '' hull b c h)
  edge_eq : edge 3 (H.last '' hull b c h) = H.last '' boundary b c h

/-- Local straightening of the two reentrant corners where a smooth
product handle meets a codimension-zero piece along an end disk.
The support neighborhood can be prescribed in advance. -/
def Straightening : Prop :=
  ∀ {N : Region} {b c h : V → V}, Diffeomorphic (sphere 3) N → Attachment N b c h →
    ∀ {U : Region}, IsOpen U → corners h ⊆ U →
      ∃ H : Motion false N (N \ U), Rounded b c h H

/-- The dimension-three uniqueness of smoothing, for compact
three-manifolds with boundary homeomorphic to the standard ball. -/
def SmoothingThree : Prop :=
  ∀ {X : Region}, ManifoldDim 3 X → Homeomorphic (disk 3) X → Diffeomorphic (disk 3) X

variable {N U : Region} {b c h : V → V} {H : Motion false N (N \ U)}

theorem Rounded.ball (R : Rounded b c h H) (a : Attachment N b c h)
    (S : EndSchoenflies) (M : SmoothingThree) (face : edge 3 (disk 3) = sphere 2) :
    ∃ f, IsEmb f (disk 3) N ∧ f '' disk 3 = H.last '' hull b c h ∧
      f '' sphere 2 = H.last '' boundary b c h := by
  have top := H.top sdiff_subset
  obtain ⟨e⟩ := a.ball S
  have homeo := e.trans (top.restrict a.sub rfl).homeo
  obtain ⟨f,hf⟩ := M R.manifold ⟨homeo⟩
  refine ⟨f,hf.toIsEmb.restrict Subset.rfl (hf.maps.mono_right
    ((image_mono a.sub).trans top.maps.image_subset)),hf.image,?_⟩
  rw [← face,hf.image_edge,R.edge_eq]

theorem fixed_off (H : Motion false N (N \ U)) {x : V} (hx : x ∈ N) (hu : x ∉ U) :
    H.last x = x := congrArg Prod.snd (H.fixed 1 (right_mem_Icc.mpr zero_le_one) x ⟨hx,hu⟩)

theorem unchanged (H : Motion false N (N \ U)) {A : Region} (ha : A ⊆ N)
    {x : V} (hu : x ∉ U) : x ∈ H.last '' A ↔ x ∈ A := by
  constructor
  · rintro ⟨y,hy,rfl⟩
    have t := H.top sdiff_subset
    have e := t.inj (t.maps (ha hy)) (ha hy) (fixed_off H (t.maps (ha hy)) hu)
    rwa [e]
  · intro hx
    exact ⟨x,hx,fixed_off H (ha hx) hu⟩

theorem moved_subset (H : Motion false N (N \ U)) {A : Region} (ha : A ⊆ N) :
    H.last '' A ⊆ A ∪ U := by
  intro x hx
  by_cases h : x ∈ U
  · exact Or.inr h
  exact Or.inl ((unchanged H ha h).mp hx)

end Brunnian.Bing
