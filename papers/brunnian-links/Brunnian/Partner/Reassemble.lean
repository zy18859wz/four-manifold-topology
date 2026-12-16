module

public import Brunnian.Partner.Collar
public import Brunnian.Partner.Tubes

/-!
# Recovering the pair diagram from the moved handle

First move the filling by an ambient diffeomorphism and compute the change of
marking. The inverse of the exterior map then places the shell and the
collar-compressed second summand in the original manifold.
-/

@[expose] public section
noncomputable section
namespace Brunnian

open Set Function

variable {X A T Y : Four} {a : Emb A X} {b s : Emb T Y} {μ r : V → V}

/-- Transport a gluing along an ambient diffeomorphism that identifies
the filled submanifolds as sets. The adjustment is an actual diffeomorphism
of the inserted manifold. No compatibility of tube coordinates is assumed. -/
theorem Replacement.move (p : Replacement a b μ r)
    (hs : MapsTo s.f T.pts (int4 Y.pts)) {g : V → V}
    (hg : IsDiff g Y.pts Y.pts) (he : g '' (b.f '' T.pts) = s.f '' T.pts) :
    ∃ μ', Replacement a s μ' (g ∘ r) := by
  have du : IsDiff (g ∘ b.f) T.pts (s.f '' T.pts) :=
    (hg.toIsEmb.comp b.emb).on_image Subset.rfl (by rw [image_comp]; exact he)
  obtain ⟨v, hv, _, hr⟩ := s.emb.onto_image.inverse_exists
  let q := v ∘ g ∘ b.f
  have hq : IsDiff q T.pts T.pts := hv.comp du
  have hs' : g '' (b.f '' int4 T.pts) = s.f '' int4 T.pts := by
    rw [← image_comp]
    exact (du.image_inside 4).trans (s.emb.onto_image.image_inside 4).symm
  refine ⟨q ∘ μ, (hq.on_edge 4).comp p.marking, hs, ?_, ?_, ?_⟩
  · exact (hg.sdiff ((image_mono inside_subset).trans b.emb.maps.image_subset) hs').comp p.outside
  · intro x hx
    rw [comp_apply, p.onSeam x hx]
    exact (hr (du.maps (edge_subset (p.marking.maps hx)))).symm
  · rw [image_comp, p.outer]
    exact hg.image_edge 4

namespace Partner

variable {ν : V → V}

/-- Data for the recovered diagram, allowing either order of the holes. -/
structure Pieces (a : Emb A X) (Y : Four) (l r μ ν : V → V) where
  leftMark : Marking A μ
  rightMark : Marking Y ν
  shell : V → V
  other : V → V
  shellEmb : IsEmb shell pairShell X.pts
  firstEmb : IsEmb a.f A.pts (int4 X.pts)
  secondEmb : IsEmb other Y.pts (int4 X.pts)
  outer : shell '' seam = bd4 X.pts
  disjoint : Disjoint (a.f '' A.pts) (other '' Y.pts)
  leftFree : Disjoint (shell '' pairShell) (a.f '' int4 A.pts)
  rightFree : Disjoint (shell '' pairShell) (other '' int4 Y.pts)
  leftSeam : ∀ x ∈ bd4 A.pts, a.f x = shell (l (μ x))
  rightSeam : ∀ x ∈ bd4 Y.pts, other x = shell (r (ν x))
  cover : shell '' pairShell ∪ a.f '' A.pts ∪ other '' Y.pts = X.pts

def Pieces.normal (d : Pieces a Y leftHole rightHole μ ν) : PairDiagram A Y μ ν X :=
  ⟨d.leftMark, d.rightMark, d.shell, a.f, d.other, d.shellEmb, d.firstEmb,
    d.secondEmb, d.outer, d.disjoint, d.leftFree, d.rightFree, d.leftSeam,
    d.rightSeam, d.cover⟩

def Pieces.reverse (d : Pieces a Y rightHole leftHole μ ν) : PairDiagram Y A ν μ X :=
  ⟨d.rightMark, d.leftMark, d.shell, d.other, a.f, d.shellEmb, d.secondEmb,
    d.firstEmb, d.outer, d.disjoint.symm, d.rightFree, d.leftFree, d.rightSeam,
    d.leftSeam, by rw [union_right_comm]; exact d.cover⟩

/-- A collar carrying the new handle supplies the partner in the other slot. -/
theorem recover_pair (std : HandleFacts) {l t : V → V} {R : Region}
    (ann : AnnulusFacts t l R) (eq : R = handle \ t '' int4 handle)
    (pair : pairShell = R \ l '' int4 handle)
    (model : T.pts = handle) (ha : MapsTo a.f A.pts (int4 X.pts))
    (D : ProductCollar Y t ν) (mark : Marking Y ν)
    (slot : s.f = D.shell ∘ l) (p : Replacement a s μ r) :
    Nonempty (Pieces a Y l t μ ν) := by
  have mkA : Marking A μ := by
    have hh := p.marking
    rw [model, std.boundary] at hh
    exact hh
  have split : D.shell '' pairShell ∪ D.core.f '' Y.pts = Y.pts \ s.f '' int4 T.pts := by
    rw [pair, slot, model]
    exact D.slot_split ann eq mark
  have disj : Disjoint (s.f '' T.pts) (D.core.f '' Y.pts) := by
    rw [slot, model]
    exact D.slot_disjoint ann eq mark
  have sh : MapsTo D.shell pairShell (Y.pts \ s.f '' int4 T.pts) :=
    mapsTo_iff_image_subset.mpr (subset_union_left.trans split.le)
  have co : MapsTo D.core.f Y.pts (Y.pts \ s.f '' int4 T.pts) :=
    mapsTo_iff_image_subset.mpr (subset_union_right.trans split.le)
  obtain ⟨g, hg, gl, gr⟩ := p.outside.inverse_exists
  have shellEmb : IsEmb (g ∘ D.shell) pairShell X.pts :=
    emb_target (hg.toIsEmb.comp (D.emb.restrict
      (by rw [pair, eq]; exact sdiff_subset) sh)) sdiff_subset
  have slotEmb : IsEmb (g ∘ D.core.f) Y.pts (int4 X.pts) := by
    apply (hg.toIsEmb.comp (D.core.emb.restrict Subset.rfl co)).restrict Subset.rfl
    intro y hy
    have hin := hg.maps (co hy)
    by_contra hn
    have h' := p.outer.le ⟨_, show g (D.core.f y) ∈ bd4 X.pts from ⟨hin.1, hn⟩, rfl⟩
    rw [gr (co hy)] at h'
    exact h'.2 (D.coreIn hy)
  refine ⟨⟨mkA, mark, g ∘ D.shell, g ∘ D.core.f, shellEmb,
    a.emb.restrict Subset.rfl ha, slotEmb, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [image_comp, D.outer, ← p.outer, image_image]
    exact (image_congr (show EqOn (g ∘ r) id (bd4 X.pts) from
      fun _ h => gl (outside_bd_subset a ha h))).trans (image_id _)
  · apply disjoint_left.mpr
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, he⟩
    have hx' : x ∈ bd4 A.pts :=
      ⟨hx, fun h => (hg.maps (co hy)).2 ⟨x, h, he.symm⟩⟩
    have hxy : D.core.f y = s.f (μ x) := by
      rw [← p.onSeam x hx', ← he]
      exact (gr (co hy)).symm
    exact disjoint_left.mp disj ⟨_, edge_subset (p.marking.maps hx'), hxy.symm⟩ ⟨y, hy, rfl⟩
  · apply disjoint_left.mpr
    rintro _ ⟨x, hx, rfl⟩ hy
    exact (hg.maps (sh hx)).2 hy
  · apply disjoint_left.mpr
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, he⟩
    have he' := hg.inj (co (inside_subset hy)) (sh hx) he
    rw [pair] at hx
    exact (D.exterior.le ⟨x, eq.le hx.1, rfl⟩).2 ⟨y, hy, he'⟩
  · intro x hx
    have e := p.onSeam x hx
    rw [slot] at e
    change a.f x = g ((D.shell ∘ l) (μ x))
    rw [← e]
    exact (gl (image_bd_subset a ⟨x, hx, rfl⟩)).symm
  · intro x hx
    exact congrArg g (D.joinEq x hx)
  · rw [union_right_comm, image_comp, image_comp, ← image_union, split, hg.image]
    ext x
    constructor
    · rintro (h | h)
      · exact h.1
      · exact a.emb.maps.image_subset h
    · intro hx
      by_cases hy : x ∈ a.f '' int4 A.pts
      · exact Or.inr (image_mono inside_subset hy)
      · exact Or.inl ⟨hx, hy⟩

end Partner
end Brunnian

