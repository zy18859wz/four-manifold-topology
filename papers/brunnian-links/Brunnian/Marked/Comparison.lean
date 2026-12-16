module

public import Brunnian.Marked.Diagram
public import Brunnian.Partner.Seam

/-!
# Comparing two marked gluings

We first match the images of the summands by prescribed diffeomorphisms
of the marked pieces. The remaining map on the shell is corrected in a
neighborhood of its inner boundary. The resulting diffeomorphism respects
all summand parametrizations and the outer boundary coordinates.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Marked

open Set Function Partner

variable {ι κ : Type} {A : ι → Entry} {B : κ → Entry}
    {u : ι → V → V} {v : κ → V → V} {X Y : Four} {h : V → V}

theorem on_shell (e : ι ≃ κ) (t : Tubes handle handle u)
    (d : IsDiff h handle handle) (hole : ∀ i, EqOn (h ∘ u i) (v (e i)) handle) :
    IsDiff h (shellSet u) (shellSet v) := by
  refine d.sdiff (iUnion_subset fun i =>
    (image_mono inside_subset).trans (t.maps i).image_subset) ?_
  rw [image_iUnion]
  refine Eq.trans (iUnion_congr (t := fun i => v (e i) '' int4 handle) ?_)
    (e.surjective.iUnion_comp (fun j => v j '' int4 handle))
  intro i
  rw [← image_comp]
  exact image_congr ((hole i).mono inside_subset)

namespace Diagram

variable (d : Diagram A u X) (t : Diagram B v Y) (e : ι ≃ κ)

theorem transport_shell (hd : IsDiff h (shellSet u) (shellSet v)) :
    ∃ q, IsDiff q (d.shell '' shellSet u) (t.shell '' shellSet v) ∧
      EqOn (q ∘ d.shell) (t.shell ∘ h) (shellSet u) := by
  obtain ⟨l,hl,ls,_⟩ := d.shellEmb.onto_image.inverse_exists
  exact ⟨_,t.shellEmb.onto_image.comp (hd.comp hl),fun _ hz =>
    congrArg (t.shell ∘ h) (ls hz)⟩

variable [Finite ι]

theorem transport_pieces {f : ι → V → V}
    (df : ∀ i, IsDiff (f i) (A i).piece.pts (B (e i)).piece.pts) :
    ∃ p, IsDiff p d.filled t.filled ∧
      ∀ i, EqOn (p ∘ d.put i) (t.put (e i) ∘ f i) (A i).piece.pts := by
  choose l hl lp _ using fun i => (d.putEmb i).onto_image.inverse_exists
  have pc : Pieces (fun i => t.put (e i) '' (B (e i)).piece.pts) :=
    ⟨fun i => t.pieces.compact (e i),fun _ _ a => t.disjoint (e.injective.ne a)⟩
  obtain ⟨p,hp,g⟩ := d.pieces.glue pc (fun i => (t.putEmb (e i)).onto_image.comp
    ((df i).comp (hl i)))
  have te : (⋃ i, t.put (e i) '' (B (e i)).piece.pts) = t.filled :=
    e.surjective.iUnion_comp (fun j => t.put j '' (B j).piece.pts)
  rw [te] at hp
  exact ⟨p,hp,fun i _ hz => (g i (mem_image_of_mem _ hz)).trans
    (congrArg (t.put (e i) ∘ f i) (lp i hz))⟩

theorem compatible {f : ι → V → V} {p q : V → V}
    (df : ∀ i, IsDiff (f i) (A i).piece.pts (B (e i)).piece.pts)
    (mark : ∀ i, EqOn ((B (e i)).mark ∘ f i) (A i).mark (bd4 (A i).piece.pts))
    (hole : ∀ i, EqOn (h ∘ u i) (v (e i)) handle)
    (fill : ∀ i, EqOn (p ∘ d.put i) (t.put (e i) ∘ f i) (A i).piece.pts)
    (shell : EqOn (q ∘ d.shell) (t.shell ∘ h) (shellSet u)) :
    EqOn p q (bd4 d.filled) := by
  rw [d.faces]
  intro y hy
  obtain ⟨i,z,hz,rfl⟩ := mem_iUnion.mp hy
  have mz := (A i).marking.maps hz
  have b := (df i).on_edge 4 |>.maps hz
  calc
    p (d.put i z) = t.put (e i) (f i z) := fill i hz.1
    _ = t.shell (v (e i) ((B (e i)).mark (f i z))) := t.join (e i) (f i z) b
    _ = t.shell (v (e i) ((A i).mark z)) := congrArg (t.shell ∘ v (e i)) (mark i hz)
    _ = t.shell (h (u i ((A i).mark z))) := congrArg t.shell
      (hole i (standard_shapes.handleFace.ge mz).1).symm
    _ = q (d.shell (u i ((A i).mark z))) :=
      (shell (inner_in d.holes i (mem_image_of_mem _ mz))).symm
    _ = q (d.put i z) := congrArg q (d.join i z hz).symm

/-- A comparison keeping both the outer boundary and every specified
map of marked summands. No fundamental group hypothesis is needed. -/
theorem compare (b : SupportedBoundaryGerm) {f : ι → V → V}
    (df : ∀ i, IsDiff (f i) (A i).piece.pts (B (e i)).piece.pts)
    (mark : ∀ i, EqOn ((B (e i)).mark ∘ f i) (A i).mark (bd4 (A i).piece.pts))
    (hd : IsDiff h handle handle) (fixed : EqOn h id seam)
    (hole : ∀ i, EqOn (h ∘ u i) (v (e i)) handle) :
    ∃ r, IsDiff r X.pts Y.pts ∧ EqOn (r ∘ d.shell) t.shell seam ∧
      ∀ i, EqOn (r ∘ d.put i) (t.put (e i) ∘ f i) (A i).piece.pts := by
  let _ : Finite κ := Finite.of_equiv ι e
  obtain ⟨p,hp,fill⟩ := d.transport_pieces t e df
  obtain ⟨q,hq,shell⟩ := d.transport_shell t (on_shell e d.holes hd hole)
  have eq := d.compatible t e df mark hole fill shell
  have cx := Branched.closed_face X.manifold d.compact
  have ac : Disjoint d.filled (bd4 X.pts) := disjoint_left.mpr
    fun _ a k => k.2 (d.inside a)
  obtain ⟨r,hr,rp,rq,im⟩ := Decomposition.attach b d.split t.split cx ac (empty_subset _)
    hp.toIsEmb (g := q) (by rw [sdiff_empty]; exact hq.toIsEmb) (hp.image_edge 4) eq
  rw [sdiff_empty] at hr rq im
  refine ⟨r,⟨hr,?_⟩,?_,fun i z hz => (rp (d.put_in i hz)).trans (fill i hz)⟩
  · rw [hq.image] at im
    have ri : r '' d.filled = t.filled := (image_congr rp).trans hp.image
    change Y.pts ⊆ r '' X.pts
    rw [← d.split.cover,← t.split.cover,image_union,ri,im]
  · intro x hx
    have ho := d.boundary.maps hx
    exact (rq ⟨ho,ho.1⟩).trans ((shell (outer_in d.holes hx)).trans
      (congrArg t.shell (fixed hx)))

end Diagram
end Brunnian.Marked
