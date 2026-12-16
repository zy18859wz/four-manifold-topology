module

public import Brunnian.DiskProduct.Charts
public import Brunnian.DiskProduct.Pieces

/-!
# Enclosing compact subsets of the complement

In the product charts, project a compact subset to the first complex
coordinate. If the subset misses the doubled disks, each center is
outside both closed projected sets. We can shrink all normal radii
simultaneously so that the subset lies in the compact exterior.
-/

@[expose] public section
noncomputable section
namespace Brunnian.DiskProduct
open Set Function Relative Topology Filter

def projected (f : V → V) (K : Region) : Set ℂ :=
  (fun p : block => fst p.val) '' ((fun p : block => f (Fibers.round p.val)) ⁻¹' K)

theorem fst_cont : Continuous fst := by
  have e : fst = fun p : V => (p 0 : ℂ) + (p 1 : ℂ) * Complex.I :=
    funext fun p => (Complex.re_add_im (fst p)).symm
  rw [e]
  fun_prop

theorem closed_projection {K W : Region} {f : V → V}
    (h : IsDiff f (disk 4) W) (k : IsCompact K) : IsClosed (projected f K) := by
  let _ := isCompact_iff_compactSpace.mp compact_block
  have c : Continuous (fun p : block => f (Fibers.round p.val)) :=
    (h.top.comp Fibers.top).continuous.domRestrict
  exact ((k.isClosed.preimage c).isCompact.image
    (fst_cont.comp continuous_subtype_val)).isClosed

namespace Holes
variable {ι : Type} (H : Holes ι) (d : DoubleChart)

theorem shrink [Finite ι] {A : Set ℂ} (a : IsClosed A) (n : ∀ i, H.q i ∉ A) :
    ∃ G : Holes ι, G.q = H.q ∧
      ∀ i, Disjoint (Metric.closedBall (G.q i) (G.r i)) A := by
  choose ε hε b using fun i => Metric.isOpen_iff.mp a.isOpen_compl (H.q i) (n i)
  have u : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ i, s < ε i := eventually_all.mpr fun i =>
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (hε i))
  obtain ⟨e,hp,he⟩ := ((show ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s from self_mem_nhdsWithin).and u).exists
  have l (i) : ‖H.q i‖ < 1 := by linarith [H.small i,H.pos i]
  obtain ⟨G,s,g,_,hs,r⟩ := Holes.choose H.centers l hp
  refine ⟨G,g,fun i => disjoint_left.mpr fun x hx h => b i ?_ h⟩
  rw [g,r,Metric.mem_closedBall] at hx
  exact Metric.mem_ball.mpr (hx.trans_lt (hs.trans (he i)))

def outside : Region := sphere 4 \ ⋃ i, d.capWith H.Δ H.Δ i

theorem compact_sub : H.whole d ⊆ H.outside d := by
  rintro p ⟨a,b⟩
  refine ⟨a,fun h => b ?_⟩
  obtain ⟨i,m⟩ := mem_iUnion.mp h
  rw [← H.doubled_core d i] at m
  refine mem_iUnion.mpr ⟨i,?_⟩
  rw [← H.doubled_int]
  exact image_mono (KnotUnits.Round.belt_inside (edge_cap sphere4_interior)) m

theorem enclose [Finite ι] {K : Region} (k : IsCompact K) (s : K ⊆ H.outside d) :
    ∃ G : Holes ι, G.Δ = H.Δ ∧ K ⊆ G.whole d := by
  let A := projected d.north K ∪ projected d.south K
  have a : IsClosed A :=
    (closed_projection d.northDiff k).union (closed_projection d.southDiff k)
  have n (i) : H.q i ∉ A := by
    rintro (⟨p,hp,e⟩|⟨p,hp,e⟩)
    · exact (s hp).2 (mem_iUnion.mpr ⟨i,Or.inl
        ⟨_,⟨_,⟨p.property,congrArg coord e⟩,rfl⟩,rfl⟩⟩)
    · exact (s hp).2 (mem_iUnion.mpr ⟨i,Or.inr
        ⟨_,⟨_,⟨p.property,congrArg coord e⟩,rfl⟩,rfl⟩⟩)
  obtain ⟨G,e,v⟩ := H.shrink a n
  refine ⟨G,funext (fun i => by rw [Δ,Δ,e]),fun x hx => ⟨(s hx).1,fun h => ?_⟩⟩
  obtain ⟨i,⟨p,hp,rfl⟩|⟨p,hp,rfl⟩⟩ := mem_iUnion.mp h
  · exact disjoint_left.mp (v i) (G.radius i hp.1)
      (Or.inl ⟨⟨_,(G.affine_maps i hp.1).1⟩,hx,rfl⟩)
  · exact disjoint_left.mp (v i) (G.radius i hp.1)
      (Or.inr ⟨⟨_,(G.affine_maps i hp.1).1⟩,hx,rfl⟩)

end Holes
end Brunnian.DiskProduct
