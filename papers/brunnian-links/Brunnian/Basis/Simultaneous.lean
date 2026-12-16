module

public import Brunnian.Background.Disks
public import Brunnian.Basis.Position

/-!
# A simultaneous product position for the surviving tubes in Lemma 2.2(ii)

Each entry of the output is a punctured product with a smooth embedding into
one ambient manifold. The closed images are disjoint. The full tube charts
agree up to core-preserving solid coordinate changes. The only external
hypothesis in this conversion is the existing parametrized disk theorem.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Basis.SummandCharts
open Set Function Brunnian.Basis

/-- An embedded copy of a punctured product, with its puncture disjoint
from the entire distinguished product tube. Embedding is required by
`Displays` relative to the specified ambient subset. -/
structure ProductChart where
  P : ProductModel
  ball : V → V
  f : V → V
  cut : IsEmb ball (disk 4) (int4 product13)
  away : Disjoint (ball '' disk 4) (P.t '' handle)

namespace ProductChart

variable (C : ProductChart) {A B : Region} {u v h : V → V}

def piece : Region := product13 \ C.ball '' int4 (disk 4)

def region : Region := C.f '' C.piece

/-- The actual solid chart is tracked up to a self-diffeomorphism of
the handle preserving the zero-section. -/
structure Displays (A : Region) (u : V → V) : Prop where
  emb : IsEmb C.f C.piece A
  chart : ∃ d : Reframe, EqOn (C.f ∘ C.P.t) (u ∘ d.r) handle

theorem contains : MapsTo C.P.t handle C.piece :=
  avoids (into_region C.P.emb) C.away

variable {C}

theorem Displays.solid (d : C.Displays A u) :
    C.f '' (C.P.t '' handle) = u '' handle := by
  obtain ⟨r, e⟩ := d.chart
  rw [← image_comp, image_congr e, image_comp, r.solid.image]

theorem Displays.core (d : C.Displays A u) :
    C.f '' (C.P.t '' sphere 1) = u '' sphere 1 := by
  obtain ⟨r, e⟩ := d.chart
  rw [← image_comp, image_congr (e.mono core_subset), image_comp, r.core.image]

theorem Displays.whole_tube (d : C.Displays A u) : u '' handle ⊆ C.region := by
  rw [← d.solid]
  exact image_mono C.contains.image_subset

def post (C : ProductChart) (h : V → V) : ProductChart :=
  { C with f := h ∘ C.f }

theorem post_region (C : ProductChart) (h : V → V) :
    (C.post h).region = h '' C.region := image_comp h C.f C.piece

theorem Displays.post (d : C.Displays A u) (b : IsEmb h A B)
    (eq : EqOn (h ∘ u) v handle) : (C.post h).Displays B v := by
  obtain ⟨r, e⟩ := d.chart
  refine ⟨b.comp d.emb, r, fun x hx => ?_⟩
  exact (congrArg h (e hx)).trans (eq (r.solid.maps hx))

theorem Displays.sub (d : C.Displays A u) : C.region ⊆ A := d.emb.maps.image_subset

theorem Displays.shrink (d : C.Displays A u) (h : C.region ⊆ B) : C.Displays B u :=
  ⟨d.emb.restrict Subset.rfl (image_subset_iff.mp h), d.chart⟩

theorem Displays.compact (d : C.Displays A u) : IsCompact C.region := by
  have hc : IsCompact product13 := C.P.pts ▸ C.P.closed.1
  have hm : ManifoldDim 4 product13 := C.P.pts ▸ C.P.P.manifold
  obtain ⟨W, o, e⟩ := (into_region C.cut).open_inside hm
  apply IsCompact.image_of_continuousOn _ d.emb.smooth.continuousOn
  unfold piece
  rw [e]
  rw [show product13 \ (product13 ∩ W) = product13 ∩ Wᶜ by ext; simp]
  exact hc.inter_right o.isClosed_compl

theorem Displays.boundary (d : C.Displays A u) : (bd4 C.region).Nonempty := by
  have hm : ManifoldDim 4 product13 := C.P.pts ▸ C.P.P.manifold
  have c := standard_shapes.diskCpt.image_of_continuousOn C.cut.smooth.continuousOn
  have m := C.cut.onto_image.manifoldDim standard_shapes.diskMan
  have b := Partner.complement_edge hm m c.isClosed C.cut.maps.image_subset
  obtain ⟨S, e, _⟩ := sphere_body (n := 3) (by decide) (by decide)
  have h : S.base.val ∈ bd4 (disk 4) := by rw [standard_shapes.diskFace, ← e]; exact S.base.property
  have j : C.ball S.base ∈ bd4 C.piece := by
    unfold piece bd4
    rw [C.cut.onto_image.image_inside, b, ← C.cut.onto_image.image_edge]
    exact Or.inr ⟨_, h, rfl⟩
  refine ⟨C.f (C.ball S.base), ?_⟩
  unfold region bd4
  rw [← d.emb.onto_image.image_edge]
  exact ⟨_, j, rfl⟩

end ProductChart

variable {ι : Type} {A B : Region} {u v : ι → V → V} {h : V → V}

/-- All the product summands, displayed concurrently. -/
structure Simultaneous (A : Region) (u : ι → V → V) where
  chart : ι → ProductChart
  displays : ∀ i, (chart i).Displays A (u i)
  disjoint : Pairwise (fun i j => Disjoint (chart i).region (chart j).region)

namespace Simultaneous

variable (L : Simultaneous A u)

theorem pieces : Pieces (fun i => (L.chart i).region) :=
  ⟨fun i => (L.displays i).compact, L.disjoint⟩

def post (b : IsEmb h A B) (e : ∀ i, EqOn (h ∘ u i) (v i) handle) :
    Simultaneous B v where
  chart i := (L.chart i).post h
  displays i := (L.displays i).post b (e i)
  disjoint := by
    intro i j ne
    rw [ProductChart.post_region, ProductChart.post_region]
    refine disjoint_left.mpr ?_
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, ey⟩
    have e' := b.inj ((L.displays j).sub hy) ((L.displays i).sub hx) ey
    exact disjoint_left.mp (L.disjoint ne) hx (e' ▸ hy)

def shrink (w : ∀ i, (L.chart i).region ⊆ B) : Simultaneous B u :=
  ⟨L.chart, fun i => (L.displays i).shrink (w i), L.disjoint⟩

variable {X : Four}

theorem room [Finite ι] (D : Simultaneous X.pts u) (hX : X.Closed) :
    ((⋃ i, (D.chart i).region)ᶜ ∩ X.pts).Nonempty := by
  by_contra h
  have eq : (⋃ i, (D.chart i).region) = X.pts :=
    Subset.antisymm (iUnion_subset fun i => (D.displays i).sub)
      (fun x hx => by_contra fun hn => h ⟨x, hn, hx⟩)
  obtain ⟨i, _⟩ := mem_iUnion.mp (eq.ge X.base.property)
  obtain ⟨x, hx⟩ := (D.displays i).boundary
  have k : x ∈ bd4 (⋃ i, (D.chart i).region) := by
    rw [D.pieces.boundary]
    exact mem_iUnion.mpr ⟨i, hx⟩
  rw [eq, show bd4 X.pts = ∅ from hX.2] at k
  exact k

/-- All the closed product tubes can be held pointwise fixed while a
ball is moved into a free chart of the simultaneous decomposition. -/
private theorem hide_ball [Finite ι] (L : Simultaneous X.pts u) (hX : X.Closed)
    (t : Tubes handle X.pts u) (D : Disks.Parametrized) {a : V → V}
    (ha : IsEmb a (disk 4) (int4 X.pts)) (away : ∀ j, Disjoint (a '' disk 4) (u j '' handle)) :
    ∃ h, IsDiff h X.pts X.pts ∧ (∀ j, EqOn h id (u j '' handle)) ∧
      h '' (a '' disk 4) ⊆ (⋃ i, (L.chart i).region)ᶜ := by
  let U := (⋃ i, u i '' handle)ᶜ
  have ho : IsOpen U := (t.pieces standard_shapes.handleCpt).total.isClosed.isOpen_compl
  have hc : IsConnected (int4 X.pts ∩ U) := by
    obtain ⟨m, e, _⟩ := t.exterior X.manifold standard_shapes.handleMan standard_shapes.handleCpt
    have c := t.connected_exterior X.manifold X.isConnected standard_shapes.handleMan
      standard_shapes.handleCpt (by rw [standard_shapes.handleFace]; exact connected_seam)
    change IsConnected (int4 X.pts \ ⋃ i, u i '' handle)
    rw [← e]
    exact m.connected_inside c
  let W := (⋃ i, (L.chart i).region)ᶜ
  have wo : IsOpen W := L.pieces.total.isClosed.isOpen_compl
  obtain ⟨b, hb⟩ := small_ball (X := X.pts) wo (by rw [int4, Body.int_eq_of_closed hX]; exact L.room hX)
  have h₁ : IsEmb a (disk 4) (int4 X.pts ∩ U) := by
    refine ha.restrict Subset.rfl (fun x hx => ⟨ha.maps hx, ?_⟩)
    intro h
    obtain ⟨j, hj⟩ := mem_iUnion.mp h
    exact disjoint_left.mp (away j) ⟨x, hx, rfl⟩ hj
  have h₂ : IsEmb b (disk 4) (int4 X.pts ∩ U) := by
    refine hb.restrict Subset.rfl (fun x hx =>
      ⟨(Body.int_eq_of_closed hX).ge (hb.maps hx).2, ?_⟩)
    intro h
    obtain ⟨j, hj⟩ := mem_iUnion.mp h
    exact (hb.maps hx).1 (mem_iUnion.mpr ⟨j, (L.displays j).whole_tube hj⟩)
  obtain ⟨C, _, sub, H, e⟩ := D (X := X) (k := 4) (by decide) (by decide) le_rfl ho hc
    (Disks.system_one h₁) (Disks.system_one h₂)
  refine ⟨_, H.diff sdiff_subset, fun j => H.last_fixed.mono ?_, ?_⟩
  · intro y hy
    exact ⟨(t.maps j).image_subset hy,
      fun h => (sub h).2 (mem_iUnion.mpr ⟨j, hy⟩)⟩
  · rw [← image_comp]
    rcases e () with k | ⟨_, _, k⟩
    · rw [image_congr k]
      exact hb.maps.image_subset.trans inter_subset_left
    · rw [image_congr k, image_comp]
      have hm : MapsTo NormalChart.mirror (disk 4) (disk 4) := by
        intro x hx
        refine ⟨fun i hi => ?_, ?_⟩
        · simp [NormalChart.mirror, show i ≠ 0 by omega, hx.1 i hi]
        · simpa [NormalChart.mirror, KnotUnits.Stereo.sq4] using hx.2
      exact (image_mono hm.image_subset).trans (hb.maps.image_subset.trans inter_subset_left)

/-- Transport the summands by the inverse motion. The new summands miss
the whole specified ball, including its boundary, and the tube data are
unchanged. -/
theorem avoid [Finite ι] (L : Simultaneous X.pts u) (hX : X.Closed)
    (t : Tubes handle X.pts u) (D : Disks.Parametrized) {a : V → V}
    (ha : IsEmb a (disk 4) (int4 X.pts)) (away : ∀ j, Disjoint (a '' disk 4) (u j '' handle)) :
    Nonempty (Simultaneous (X.pts \ a '' disk 4) u) := by
  obtain ⟨h, hd, fix, sub⟩ := L.hide_ball hX t D ha away
  obtain ⟨g, gd, l, r⟩ := hd.inverse_exists
  have eq (j) : EqOn (g ∘ u j) (u j) handle := by
    intro x hx
    have k : h (u j x) = u j x := fix j ⟨_, hx, rfl⟩
    exact (congrArg g k.symm).trans (l (t.maps j hx))
  let M := L.post gd.toIsEmb eq
  refine ⟨M.shrink (fun i => ?_)⟩
  intro x hx
  refine ⟨(M.displays i).sub hx, fun a₀ => ?_⟩
  change x ∈ ((L.chart i).post g).region at hx
  rw [ProductChart.post_region] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  exact sub ⟨_, a₀, r ((L.displays i).sub hy)⟩ (mem_iUnion.mpr ⟨i, hy⟩)

/-- Add one product chart whose closed region misses every previously
displayed chart. -/
private theorem insert {i : ι} {C : ProductChart} (c : C.Displays A (u i))
    (M : Simultaneous A (fun j : {j // j ≠ i} => u j.val))
    (off : ∀ j, Disjoint C.region (M.chart j).region) : Nonempty (Simultaneous A u) := by
  classical
  let f (j : ι) := if e : j = i then C else M.chart ⟨j, e⟩
  have a : f i = C := by simp [f]
  have b (j : ι) (h : j ≠ i) : f j = M.chart ⟨j, h⟩ := by simp [f, h]
  refine ⟨⟨f, ?_, ?_⟩⟩
  · intro j
    by_cases h : j = i
    · rw [h, a]
      exact c
    · rw [b j h]
      exact M.displays ⟨j, h⟩
  · intro j k ne
    by_cases hj : j = i
    · subst j
      rw [a, b k ne.symm]
      exact off _
    by_cases hk : k = i
    · subst k
      rw [b j hj, a]
      exact (off _).symm
    rw [b j hj, b k hk]
    exact M.disjoint (fun e => ne (congrArg Subtype.val e))

end Simultaneous

/-- Carry each product region through a connected sum on the right, while
avoiding the entire left punctured summand, even on the common sphere. -/
private theorem Simultaneous.through_right [Finite ι] {X : Four}
    (L : Simultaneous X.pts u) (hX : X.Closed) (t : Tubes handle X.pts u)
    (D : Disks.Parametrized) (q : SumDiagram A X.pts B)
    (off : ∀ j, Disjoint (q.rightBall '' disk 4) (u j '' handle))
    (e : ∀ j, EqOn (q.right ∘ u j) (v j) handle) :
    ∃ M : Simultaneous B v, ∀ i,
      Disjoint (q.left '' (A \ q.leftBall '' int4 (disk 4))) (M.chart i).region := by
  obtain ⟨R⟩ := L.avoid hX t D q.second off
  have sub : X.pts \ q.rightBall '' disk 4 ⊆ X.pts \ q.rightBall '' int4 (disk 4) :=
    sdiff_subset_sdiff_right (image_mono inside_subset)
  let b := q.inr.restrict sub (q.inr.maps.mono_left sub)
  refine ⟨R.post b e, fun i => ?_⟩
  change Disjoint _ ((R.chart i).post q.right).region
  rw [ProductChart.post_region]
  refine disjoint_left.mpr ?_
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, he⟩
  have m := (R.displays i).sub hy
  obtain ⟨z, hz, _, k⟩ := (q.overlap x hx y (sub m)).mp he.symm
  exact m.2 ⟨z, sphere_disk 3 hz, k⟩

/-- Flatten a recursive product position into one family of disjoint
closed punctured product regions in the same ambient manifold. -/
theorem product_position_simultaneous [Finite ι] {N X : Four} {s : ℕ}
    (D : Disks.Parametrized) (z : ProductPosition N s X u) :
    Nonempty (Simultaneous X.pts u) := by
  induction s generalizing ι X with
  | zero =>
    have : IsEmpty ι := z.1
    exact ⟨⟨fun i => isEmptyElim i, fun i => isEmptyElim i, fun i => isEmptyElim i⟩⟩
  | succ s ih =>
    obtain ⟨i, T, rest⟩ := z
    obtain ⟨L⟩ := ih rest
    let C : ProductChart := ⟨T.S.P, T.S.D.leftBall, T.S.D.left, T.S.D.first, T.S.leftOff⟩
    have c : C.Displays X.pts (u i) := ⟨T.S.D.inl, T.d, T.left⟩
    obtain ⟨M, clear⟩ := L.through_right (v := fun j => u j.val)
      T.S.closed T.S.W.tubes D T.S.D T.S.rightOff T.right
    exact Simultaneous.insert c M clear

/-- Re-express the same sum with the summands reversed. -/
private def reverse_sum {Z : Region} (q : SumDiagram A B Z) : SumDiagram B A Z where
  leftBall := q.rightBall
  rightBall := q.leftBall
  left := q.right
  right := q.left
  first := q.second
  second := q.first
  inl := q.inr
  inr := q.inl
  cover := (union_comm _ _).trans q.cover
  overlap := by
    intro y hy x hx
    rw [eq_comm, q.overlap x hx y hy]
    exact exists_congr (fun _ => and_congr_right (fun _ => and_comm))

/-- Simultaneous version directly compatible with Lemma 2.2(ii). Here
`v` may be the actual family left by surgery. Every displayed summand
also misses the separate punctured base manifold N, including the seam. -/
theorem attached_product_position [Finite ι] {S X N Y : Four} {s : ℕ}
    (D : Disks.Parametrized) (hX : X.Closed) (t : Tubes handle X.pts u)
    (z : ProductPosition S s X u) (q : SumDiagram X.pts N.pts Y.pts)
    (off : ∀ j, Disjoint (q.leftBall '' disk 4) (u j '' handle))
    (e : ∀ j, EqOn (q.left ∘ u j) (v j) handle) :
    ∃ L : Simultaneous Y.pts v, ∀ i,
      Disjoint (q.right '' (N.pts \ q.rightBall '' int4 (disk 4))) (L.chart i).region := by
  obtain ⟨L⟩ := product_position_simultaneous D z
  exact L.through_right hX t D (reverse_sum q) off e

/-- The circle obtained by keeping the second product coordinate fixed. -/
def productCircle (y : V) : Region :=
  {x ∈ product13 | ∀ j : Fin 10, 2 ≤ j.val → x j = y j}

/-- The product circles for all survivors, in one collection of disjoint
punctured product summands. In addition to the displayed circle equality,
`Displays` retains the whole tube up to a core-preserving reparametrization. -/
theorem attached_product_circles [Finite ι] {S X N Y : Four} {s : ℕ}
    (D : Disks.Parametrized) (hX : X.Closed) (t : Tubes handle X.pts u)
    (z : ProductPosition S s X u) (q : SumDiagram X.pts N.pts Y.pts)
    (off : ∀ j, Disjoint (q.leftBall '' disk 4) (u j '' handle))
    (e : ∀ j, EqOn (q.left ∘ u j) (v j) handle) :
    ∃ C : ι → ProductChart,
      Pairwise (fun i j => Disjoint (C i).region (C j).region) ∧
      ∀ i, (C i).Displays Y.pts (v i) ∧
        Disjoint (q.right '' (N.pts \ q.rightBall '' int4 (disk 4))) (C i).region ∧
        ∃ y ∈ product13, productCircle y ⊆ (C i).piece ∧
          (C i).f '' productCircle y = v i '' sphere 1 := by
  obtain ⟨L, h⟩ := attached_product_position D hX t z q off e
  refine ⟨L.chart, L.disjoint, fun i => ⟨L.displays i, h i, ?_⟩⟩
  obtain ⟨y, hy, eq⟩ := (L.chart i).P.core
  refine ⟨y, hy, ?_⟩
  unfold productCircle
  rw [← eq]
  exact ⟨(L.chart i).contains.mono_left core_subset |>.image_subset, (L.displays i).core⟩

end Brunnian.Basis.SummandCharts
