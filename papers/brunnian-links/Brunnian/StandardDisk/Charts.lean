module

public import Brunnian.StandardDisk.RoundingFacts
public import Brunnian.AtlasSpectrum.Transfer
public import Brunnian.Atlas.Transfer

/-!
# The ordinary smooth atlas of a Euclidean four-dimensional domain

Each domain uses its own subspace topology. Its chart sends a vector
to the same vector with zeros in the unused coordinates. In particular
the choice of hemisphere and of a capping plays no part in the atlas.
-/

@[expose] public section
noncomputable section
namespace Brunnian.StandardDisk
open Set Function Topology Classifying
open Appendix (E)
open StandardSphere (pad pad_embedding)

structure Regular (X : Set (E 4)) : Prop where
  connected : IsPathConnected X
  charts : SmoothBoundary X

variable {m : ℕ} {L : Link m} {X Y : Set (E 4)} {a : V → V} {M : Four}

theorem Link.Exterior.regular (h : L.Exterior X) : Regular X :=
  ⟨h.properties.2.1,h.properties.2.2.2⟩

def padded (X : Set (E 4)) : X ≃ₜ (pad 4 '' X : Set V) :=
  (pad_embedding (by decide : 4 ≤ 10)).homeomorphImage X

theorem padded_val (x : X) : (padded X x).val = pad 4 x.val := rfl

namespace Regular

theorem of_chart (ha : IsDiff a (pad 4 '' X) M.pts) : Regular X := by
  obtain ⟨_,hb,_⟩ := ha.inverse_exists
  exact ⟨isPathConnected_iff_pathConnectedSpace.mpr
    ((padded X).trans ha.homeo).symm.pathConnectedSpace,
    (smoothBoundary_iff X).mpr (hb.manifoldDim M.manifold)⟩

variable (h : Regular X)

def body : Four where
  pts := pad 4 '' X
  base := padded X ⟨_,h.connected.nonempty.choose_spec⟩
  pc := isPathConnected_iff_pathConnectedSpace.mp (h.connected.image (pad 4).continuous)
  manifold := (smoothBoundary_iff X).mp h.charts

def atlas : Atlas 4 X where
  model _ := h.body
  chart _ := (padded X).toOpenPartialHomeomorph
  center _ := trivial
  transition _ _ := ⟨id,.id _,fun _ _ => rfl⟩

def model (ha : IsDiff a (pad 4 '' X) M.pts) : Realization h.atlas where
  body := M
  identify := ((padded X).trans ha.homeo).symm
  compat := by
    intro i
    let e := (padded X).trans ha.homeo
    obtain ⟨b,hb,hl,_⟩ := ha.inverse_exists
    refine ⟨b,?_,?_⟩
    · change IsDiff b (Subtype.val '' (e.symm ⁻¹' univ))
        (Subtype.val '' (univ : Set h.body.pts))
      rw [preimage_univ,image_univ,image_univ,Subtype.range_val,Subtype.range_val]
      exact hb
    · intro x _
      change b x.val = pad 4 (e.symm x).val
      obtain ⟨y,rfl⟩ := e.surjective x
      rw [e.symm_apply_apply]
      exact hl (mem_image_of_mem _ y.property)

theorem model_point (ha : IsDiff a (pad 4 '' X) M.pts) (x : X) :
    (h.model ha).point x = a (pad 4 x.val) := rfl

def native : Realization h.atlas :=
  h.model (M := h.body) (IsDiff.id _)

theorem native_point (x : X) : h.native.point x = pad 4 x.val := rfl

theorem smooth_iff (k : Regular Y) (f : X → Y) :
    h.atlas.Smooth k.atlas f univ ↔ LocallySmooth (Subtype.val ∘ f) := by
  let g := extend Subtype.val (Subtype.val ∘ f) (fun _ => 0)
  have e (x : X) : g x.val = (f x).val := Subtype.val_injective.extend_apply _ _ _
  let h4 : 4 ≤ 10 := by decide
  have p := Represents.canonical h4 g X
  have eq (x : X) (_ : x ∈ (univ : Set X)) :
      (pad 4 ∘ g ∘ StandardSphere.trim h4) (h.native.point x) = k.native.point (f x) := by
    rw [native_point,native_point,p _ x.property,e]
  rw [h.native.smooth_iff k.native eq,h.native.full]
  exact (p.smooth_iff h4 h4).trans (local_iff e).symm

theorem smoothEquivalent_iff (k : Regular Y) : SmoothEquivalent X Y ↔
    ∃ e : X ≃ₜ Y, h.atlas.Smooth k.atlas e univ ∧ k.atlas.Smooth h.atlas e.symm univ := by
  unfold SmoothEquivalent
  refine exists_congr fun e => ?_
  rw [h.smooth_iff,k.smooth_iff]

open TopologicalSpace in
open scoped Manifold ContDiff in
theorem open_smooth_iff {A B : Opens (E 4)} (p : Regular (A : Set (E 4)))
    (q : Regular (B : Set (E 4))) (f : A → B) :
    p.atlas.Smooth q.atlas f univ ↔ ContMDiff (𝓡 4) (𝓡 4) ∞ f := by
  let h4 : 4 ≤ 10 := by decide
  let j := openModel h4 A
  let k := openModel h4 B
  let u := j.express k f
  have eq (x : A) (_ : x ∈ (univ : Set A)) : u (p.native.point x) = q.native.point (f x) :=
    j.express_apply k f x
  rw [p.native.smooth_iff q.native eq,p.native.full]
  exact (j.smooth_iff k (j.express_apply k f)).symm

end Regular
end Brunnian.StandardDisk
