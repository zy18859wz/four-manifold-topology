module

public import Brunnian.Finite.Base
public import Brunnian.Cyclic.Obstruction
public import Mathlib.Topology.Maps.Proper.Basic

/-!
# Elementary finite covering facts

Properness uses local trivializations and closedness of projection from a
product with compact fiber. The restricted cover of the interior uses
local smooth inverses and the intrinsic definition of the boundary.
-/

@[expose] public section
noncomputable section
namespace Brunnian
open Set Function

namespace Cover
variable {M N T U : Four} {d : ℕ}

theorem proper (p : Cover T M) (hp : p.FinitelySheeted) :
    IsProperMap (p.maps.restrict p.f T.pts M.pts) := by
  obtain ⟨_,hd⟩ := hp
  exact proper_finite_cover p.cover (fun y => by
    let := (hd y).1
    exact Finite.of_equiv (p.Fiber y) (SmoothCoverOn.toFiber p.maps y))

theorem compact (p : Cover T M) (hp : p.FinitelySheeted) (hc : M.Compact) :
    T.Compact := by
  let := isCompact_iff_compactSpace.mp hc
  have h := (p.proper hp).isCompact_preimage (isCompact_univ (X := M.pts))
  rw [preimage_univ] at h
  exact isCompact_iff_compactSpace.mpr (isCompact_univ_iff.mp h)

theorem finite_square (p : Cover U N) (hp : p.FinitelySheeted) (q : Cover T M)
    (a : Emb M N) (b : Emb T U) (e : EqOn (p.f ∘ b.f) (a.f ∘ q.f) T.pts) :
    q.FinitelySheeted := by
  obtain ⟨_,hd⟩ := hp
  let y := M.base
  let z : N.pts := ⟨a.f y,a.emb.maps y.property⟩
  let F : q.Fiber y → p.Fiber z := fun x =>
    ⟨⟨b.f x.val.val,b.emb.maps x.val.property⟩,
      (e x.val.property).trans (congrArg a.f x.property)⟩
  have hi : Injective F := fun x w he =>
    Subtype.ext (Subtype.ext (b.emb.inj x.val.property w.val.property
      (congrArg (fun t : p.Fiber z => t.val.val) he)))
  let := (hd z).1
  let := Finite.of_injective F hi
  obtain ⟨x,hx,he⟩ := q.onto y.property
  let : Nonempty (q.Fiber y) := ⟨⟨⟨x,hx⟩,he⟩⟩
  let h := SmoothCoverOn.of_one_fiber q.maps q.localDiff q.cover M.isConnected.isPreconnected
    (Nat.card_pos (α := q.Fiber y)) y.property rfl
  exact ⟨_,fun t => h.degree _ t.property⟩

theorem on_interior (p : Cover T M) (hp : p.Degree d)
    {I J : Four} (hi : I.pts = int4 T.pts) (hj : J.pts = int4 M.pts) :
    ∃ q : Cover I J, q.f = p.f ∧ q.Degree d := by
  apply SmoothCoverOn.pointed
  rw [hi,hj]
  exact (SmoothCoverOn.of_cover p hp).pullback inside_subset inside_subset
    (fun _ hx => p.localDiff.inside_iff hx)

theorem on_boundary (p : Cover T M) (hp : p.Degree d) :
    SmoothCoverOn d p.f (bd4 T.pts) (bd4 M.pts) := by
  apply (SmoothCoverOn.of_cover p hp).pullback sdiff_subset sdiff_subset
  intro x hx
  exact ⟨fun h => ⟨hx,(p.localDiff.inside_iff hx).not.mp h.2⟩,
    fun h => ⟨p.maps hx,(p.localDiff.inside_iff hx).not.mpr h.2⟩⟩

end Cover
end Brunnian
