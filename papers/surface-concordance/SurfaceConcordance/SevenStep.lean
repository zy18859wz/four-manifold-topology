import SurfaceConcordance.SevenStart
noncomputable section
namespace SurfaceConcordance.Sum.Glue.Six
open Geometric Set Topology SmoothInterior Manifold GraphBuild.Stabilize
open scoped Manifold ContDiff Classical
set_option maxHeartbeats 2300000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X Y W : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace W]
    [ChartedSpace (Euc 4) X] [ChartedSpace (Euc 4) W] [ChartedSpace (Euc 4) Y]
    {K : Set Y} {L : Set X} {i : Y → X}
variable [CompactSpace Y] [T2Space Y]
    {ι : Type*} [Finite ι] {S : ι → Type*} [∀ r,TopologicalSpace (S r)]
    [∀ r,ChartedSpace (Euc 2) (S r)] [∀ r,IsManifold (𝓡 2) ∞ (S r)]
    [∀ r,T2Space (S r)] [∀ r,SecondCountableTopology (S r)] [∀ r,CompactSpace (S r)]
variable {V : Type} [TopologicalSpace V] [ChartedSpace (Euc 4) V]
    [IsManifold (𝓡 4) ∞ W] [T2Space W] [SecondCountableTopology W] [ConnectedSpace W]
    {D : Disks 4 Unit W} {j : X → W}

theorem Retained.step (prev : Retained K i L j) (comp : IsCompact L) (ne : L.Nonempty)
    (sub : i '' K ⊆ L) (o : InteriorOrientation (𝓡 4) W)
    (s : ∀ i,C(S i,space (𝓡 4) W)) (es : ∀ i,InteriorEmbedding (𝓡 4) (s i))
    (b : C(Disk,space (𝓡 4) W)) (pos : PositiveInterior (𝓡 4) o b)
    (ds : Disjoint (range b) (⋃ i,range (s i)))
    (disk : ∀ x,D.e () x = (b x).val)
    (Q : Leaf) (G : Step V D Q.ball Q.seam) (q : W → V)
    (agrees : ∀ x : D.remains, q x.val = G.base x)
    (smooth : ∀ x ∉ range (D.e ()), IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ q x) :
    ∃ m : Diffeomorph (𝓡 4) (𝓡 4) W W ∞, Retained K i L (q ∘ m ∘ j) ∧
      ∀ r y,m (s r y).val = (s r y).val := by
  obtain ⟨inj,loc,k,R,A,F,⟨E⟩,keep,z,off,out⟩ := prev
  let R' : Fin (k+1) → Leaf := Fin.cons Q R
  let B := fun r => (R' r).ball
  let ψ := fun r => (R' r).seam
  let F' : Old W A (P:=fun n => (R' n).M) B ψ := F
  have cl : IsClosed (j '' L) := (comp.image_of_continuousOn
    (fun x hx => (loc x hx).contMDiffAt.continuousAt.continuousWithinAt)).isClosed
  let U := F'.core \ j '' L
  have op : IsOpen U := F'.core_open.sdiff cl
  have center : F.base z ∈ U := ⟨(F'.in_core z).mpr off,out⟩
  have free : (U \ {F.base z}).Nonempty := by
    by_contra h
    have eq : U = {F.base z} :=
      Subset.antisymm (fun x hx => by_contra fun bad => h ⟨x,hx,bad⟩) (singleton_subset_iff.mpr center)
    have all : U = univ := IsClopen.eq_univ ⟨eq.symm ▸ isClosed_singleton,op⟩ ⟨_,center⟩
    obtain ⟨x,hx⟩ := ne
    exact (show j x ∈ U from all.symm ▸ mem_univ _).2 (mem_image_of_mem j hx)
  obtain ⟨x,hx⟩ := free
  obtain ⟨C,m,al,ext,small,fix⟩ := align_inside (𝓡 4) o s es b pos ds
    (P:=fun n => (R' n).M) (B:=B) (φ:=ψ) F' E (U \ {F.base z})
    (op.sdiff isClosed_singleton) (fun _ h => h.1.1)
    ⟨⟨x,BoundarylessManifold.isInteriorPoint⟩,hx⟩ disk
  have clear (u) (hu : u ∈ insert (F.base z) (j '' L)) : m u ∉ range (D.e ()) := by
    rintro ⟨x,eq⟩
    have same : F.base (C.asOld x) = u := m.injective ((al x).trans eq)
    rcases hu with h|h
    · exact (small x).2 (same.trans h)
    · exact (small x).1.2 (same.symm ▸ h)
  have qi (u) (hu : u ∈ insert (F.base z) (j '' L)) (v) (hv : v ∈ insert (F.base z) (j '' L))
      (eq : q (m u) = q (m v)) : u = v := by
    let a : D.remains := ⟨_,outside_remains D (clear u hu)⟩
    let c : D.remains := ⟨_,outside_remains D (clear v hv)⟩
    exact m.injective (congrArg Subtype.val (G.left.injective
      ((agrees a).symm.trans (eq.trans (agrees c)))))
  have img (x) (hx : x ∈ L) : j x ∈ insert (F.base z) (j '' L) := .inr (mem_image_of_mem j hx)
  have ret (u : A.remains) (hu : F.base u ∈ insert (F.base z) (j '' L)) :
      ∃ h : u.val ∈ C.more.remains, (al.join G).base ⟨u.val,h⟩ = q (m (F.base u)) := by
    have h := (al.base_iff u).mp (outside_remains D (clear _ hu))
    exact ⟨h,(agrees (al.toBase ⟨u.val,h⟩)).symm⟩
  refine ⟨m,⟨?_,?_,k+1,R',C.more,al.join G,ext,?_,?_⟩,fix⟩
  · exact fun u hu v hv e => inj hu hv (qi _ (img u hu) _ (img v hv) e)
  · exact fun u hu => ((loc u hu).comp (K:=𝓡 4) (P:=W) (m.isLocalDiffeomorph _)).comp
      (K:=𝓡 4) (P:=V) (smooth _ (clear _ (img u hu)))
  · intro y hy
    obtain ⟨h,eq⟩ := keep y hy
    obtain ⟨a,e⟩ := ret ⟨y,h⟩ (eq.symm ▸ img _ (sub (mem_image_of_mem i hy)))
    exact ⟨a,e.trans (congrArg (q ∘ m) eq)⟩
  · obtain ⟨a,e⟩ := ret z (.inl rfl)
    refine ⟨⟨z.val,a⟩,?_,?_⟩
    · intro n
      cases n using Fin.cases with
      | zero =>
        intro t eq
        exact (small t).2 (congrArg F.base (show C.asOld t = z from Subtype.ext eq))
      | succ r => exact off r
    · rintro ⟨x,hx,eq⟩
      exact out ⟨x,hx,qi _ (img x hx) _ (.inl rfl) (eq.trans e)⟩

end SurfaceConcordance.Sum.Glue.Six
