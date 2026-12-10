import SurfaceTree

/-! The map on the barycentric subdivision of the surface coset graph in
Niu v2, §8. It is constructed from two incident ambient darts, without
assuming a graph map. A tree identification and a nonfolding check are
needed to apply the general embedding theorem. -/
namespace EmbeddedSurfaces.SurfaceTree

open TauCeti
open scoped Pointwise

variable {P G : Type*} [Group P] [Group G]

/-- Vertices or darts fixed by H can be translated unambiguously by P/H. -/
def translateCoset {Y : Type*} [MulAction G Y] (ρ : P →* G) (H : Subgroup P)
    (y : Y) (hy : ∀ h ∈ H, ρ h • y = y) : P ⧸ H → Y :=
  fun q => Quotient.liftOn' q (fun p => ρ p • y) fun a b hab => by
    have hf := hy _ (QuotientGroup.leftRel_apply.mp hab)
    rw [map_mul, map_inv, mul_smul] at hf
    exact ((congrArg (fun z => ρ a • z) hf).symm.trans (by rw [smul_inv_smul]))

@[simp] theorem translateCoset_mk {Y : Type*} [MulAction G Y] (ρ : P →* G) (H : Subgroup P)
    (y : Y) (hy : ∀ h ∈ H, ρ h • y = y) (p : P) :
    translateCoset ρ H y hy (QuotientGroup.mk p) = ρ p • y := rfl

theorem translateCoset_equivariant {Y : Type*} [MulAction G Y] (ρ : P →* G) (H : Subgroup P)
    (y : Y) (hy : ∀ h ∈ H, ρ h • y = y) (p : P) (q : P ⧸ H) :
    translateCoset ρ H y hy (p • q) = ρ p • translateCoset ρ H y hy q := by
  induction q using QuotientGroup.induction_on with | H r =>
  change ρ (p*r) • y = ρ p • ρ r • y
  rw [map_mul, mul_smul]

/-- Incidences for the graph with vertices P/R and edges P/C whose
endpoints are pR and pτR. This data alone does not assert that P is its HNN
extension. -/
structure HNNIncidence (P : Type*) [Group P] where
  vertex : Subgroup P
  edge : Subgroup P
  stable : P
  left : edge ≤ vertex
  right : ∀ h ∈ edge, stable⁻¹ * h * stable ∈ vertex

namespace HNNIncidence

variable (D : HNNIncidence P)

/-- The endpoint representatives of an oriented HNN edge are 1 and the stable letter. -/
def offset (endpt : Bool) : P := if endpt then D.stable else 1

private theorem fixesOff (endpt : Bool) (h : P) (hh : h ∈ D.edge) :
    h • (QuotientGroup.mk (D.offset endpt) : P ⧸ D.vertex) = QuotientGroup.mk (D.offset endpt) := by
  apply Eq.symm
  apply QuotientGroup.eq.mpr
  change (D.offset endpt)⁻¹ * (h * D.offset endpt) ∈ D.vertex
  cases endpt
  · simpa [offset] using D.left hh
  · simpa [offset,mul_assoc] using D.right h hh

/-- The barycentric subdivision. The flags of a dart select the old endpoint
and whether the dart points to or away from the inserted midpoint. -/
def subdivision : SerreGraph where
  V := (P ⧸ D.vertex) ⊕ (P ⧸ D.edge)
  E := (P ⧸ D.edge) × Bool × Bool
  src e := if e.2.2 then Sum.inr e.1 else Sum.inl
    (translateCoset (MonoidHom.id P) D.edge (QuotientGroup.mk (D.offset e.2.1) : P ⧸ D.vertex)
      (D.fixesOff e.2.1) e.1)
  rev e := (e.1, e.2.1, !e.2.2)
  rev_rev := by rintro ⟨q,a,b⟩; cases b <;> rfl
  rev_ne := by
    rintro ⟨q,a,b⟩ h
    have eqn := congrArg (fun e : (P ⧸ D.edge) × Bool × Bool => e.2.2) h
    cases b <;> contradiction

variable (T : GTree G) (ρ : P →* G)

/-- Two base darts start at v and ρ(τ)v, and meet at the midpoint w.
Stabilizer containment is exactly what is needed for translation to descend
to the coset spaces. -/
structure Span where
  v : T.V
  w : T.V
  dart : Bool → T.E
  src : ∀ j, T.src (dart j) = ρ (D.offset j) • v
  tgt : ∀ j, T.tgt (dart j) = w
  fixVertex : ∀ h ∈ D.vertex, ρ h • v = v
  fixDart : ∀ h ∈ D.edge, ∀ j, ρ h • dart j = dart j

namespace Span

variable {D T ρ} (s : D.Span T ρ)

private theorem fixMid (h : P) (hh : h ∈ D.edge) : ρ h • s.w = s.w := by
  rw [← s.tgt false, ← T.tgt_smul, s.fixDart h hh false]

private def vertexMap : D.subdivision.V → T.V :=
  Sum.elim (translateCoset ρ D.vertex s.v s.fixVertex)
    (translateCoset ρ D.edge s.w s.fixMid)

private def dartMap (e : D.subdivision.E) : T.E :=
  let a := translateCoset ρ D.edge (s.dart e.2.1) (fun h hh => s.fixDart h hh e.2.1) e.1
  if e.2.2 then T.rev a else a

/-- The incidence-preserving map from the subdivision built by equivariantly
translating the chosen two-edge span. -/
def toAmbient : D.subdivision.Hom T.toSerreGraph where
  mapV := s.vertexMap
  mapE := s.dartMap
  map_src := by
    rintro ⟨q,j,rev⟩
    induction q using QuotientGroup.induction_on with | H p =>
    cases rev
    · change T.src (ρ p • s.dart j) =
        translateCoset ρ D.vertex s.v s.fixVertex (QuotientGroup.mk (p * D.offset j))
      rw [T.src_smul, s.src, translateCoset_mk, map_mul, mul_smul]
    · change T.src (T.rev (ρ p • s.dart j)) = ρ p • s.w
      rw [SerreGraph.src_rev, T.tgt_smul, s.tgt]
  map_rev := by
    rintro ⟨q,j,b⟩
    cases b
    · rfl
    · exact (T.rev_rev _).symm

@[simp] theorem toAmbient_old (p : P) :
    s.toAmbient.mapV (Sum.inl (QuotientGroup.mk p)) = ρ p • s.v := rfl

@[simp] theorem toAmbient_mid (p : P) :
    s.toAmbient.mapV (Sum.inr (QuotientGroup.mk p)) = ρ p • s.w := rfl

@[simp] theorem toAmbient_dart (p : P) (j : Bool) :
    s.toAmbient.mapE (QuotientGroup.mk p,j,false) = ρ p • s.dart j := rfl


/-- A local nonfolding check for the constructed graph map. For old
vertices one only has to check two stabilizer intersections and the
transporter between the two base darts. At a midpoint the condition is
exactly that those darts are different. -/
theorem nonfolding (distinct : s.dart false ≠ s.dart true)
    (same : ∀ (i : Bool) (p : P),
      (D.offset i)⁻¹ * p * D.offset i ∈ D.vertex → ρ p • s.dart i = s.dart i → p ∈ D.edge)
    (cross : ∀ p : P, p * D.stable ∈ D.vertex → ρ p • s.dart true ≠ s.dart false) :
    ∀ e e' : D.subdivision.E, D.subdivision.src e = D.subdivision.src e' →
      s.toAmbient.mapE e = s.toAmbient.mapE e' → e = e' := by
  have sameOrDifferent (i j : Bool) (p : P) (hr : (D.offset i)⁻¹ * p * D.offset j ∈ D.vertex)
      (he : ρ p • s.dart j = s.dart i) : i = j ∧ p ∈ D.edge := by
    cases i <;> cases j
    · exact ⟨rfl,same _ _ hr he⟩
    · exact (cross p (by simpa [offset] using hr) he).elim
    · have hr' := D.vertex.inv_mem hr
      have he' := congrArg (fun x => (ρ p)⁻¹ • x) he
      exact (cross p⁻¹ (by simpa [offset] using hr') (by simpa [map_inv] using he'.symm)).elim
    · exact ⟨rfl,same _ _ hr he⟩
  intro e e'
  obtain ⟨q,i,r⟩ := e
  obtain ⟨q',j,r'⟩ := e'
  obtain ⟨a,rfl⟩ := QuotientGroup.mk_surjective q
  obtain ⟨b,rfl⟩ := QuotientGroup.mk_surjective q'
  cases r <;> cases r' <;> intro hsrc himg
  · change Sum.inl (QuotientGroup.mk (a * D.offset i) : P ⧸ D.vertex) =
        (Sum.inl (QuotientGroup.mk (b * D.offset j)) : D.subdivision.V) at hsrc
    have hr := QuotientGroup.eq.mp (Sum.inl.inj hsrc)
    change ρ a • s.dart i = ρ b • s.dart j at himg
    have he := congrArg (fun x => (ρ a)⁻¹ • x) himg
    obtain ⟨rfl, hC⟩ := sameOrDifferent i j (a⁻¹*b)
      (by simpa [mul_assoc] using hr) (by simpa [map_mul, mul_smul] using he.symm)
    exact congrArg (fun z : P ⧸ D.edge => (z,i,false)) (QuotientGroup.eq.mpr hC)
  · cases hsrc
  · cases hsrc
  · change Sum.inr (QuotientGroup.mk a : P ⧸ D.edge) =
        (Sum.inr (QuotientGroup.mk b) : D.subdivision.V) at hsrc
    have hq := Sum.inr.inj hsrc
    rw [← hq] at himg ⊢
    have hrev := congrArg T.rev himg
    change T.rev (T.rev (ρ a • s.dart i)) = T.rev (T.rev (ρ a • s.dart j)) at hrev
    simp only [SerreGraph.rev_rev] at hrev
    have hij : s.dart i = s.dart j := (MulAction.injective (ρ a)) hrev
    cases i <;> cases j
    · rfl
    · exact (distinct hij).elim
    · exact (distinct hij.symm).elim
    · rfl

/-- At the base midpoint there are precisely two outgoing darts. -/
theorem midpoint_darts :
    {k : D.subdivision.E | D.subdivision.src k = Sum.inr (QuotientGroup.mk 1)} =
      {((QuotientGroup.mk 1 : P ⧸ D.edge),false,true), (QuotientGroup.mk 1,true,true)} := by
  ext k
  obtain ⟨q,j,b⟩ := k
  change ((if b then Sum.inr q else Sum.inl _) = (Sum.inr (QuotientGroup.mk 1) : D.subdivision.V)) ↔
    (q,j,b) = (QuotientGroup.mk 1,false,true) ∨ (q,j,b) = (QuotientGroup.mk 1,true,true)
  cases j <;> cases b <;> simp

private theorem image_invariant (p : P) (w : T.V) :
    ρ p • w ∈ Set.range s.toAmbient.mapV ↔ w ∈ Set.range s.toAmbient.mapV := by
  have trans (g : P) (v : T.V) : v ∈ Set.range s.toAmbient.mapV →
      ρ g • v ∈ Set.range s.toAmbient.mapV := by
    rintro ⟨z,rfl⟩
    cases z with
    | inl q =>
      obtain ⟨r,rfl⟩ := QuotientGroup.mk_surjective q
      exact ⟨Sum.inl (QuotientGroup.mk (g*r)), by simp [mul_smul]⟩
    | inr q =>
      obtain ⟨r,rfl⟩ := QuotientGroup.mk_surjective q
      exact ⟨Sum.inr (QuotientGroup.mk (g*r)), by simp [mul_smul]⟩
  refine ⟨fun hw => ?_,trans p w⟩
  simpa using trans p⁻¹ _ hw

/-- The axis of every hyperbolic surface element contains a translate of the
midpoint. This follows from the bipartition of the subdivided coset graph;
it does not require a choice of an axis passing through the base midpoint. -/
theorem midpoint_on_axis (tree : D.subdivision.IsTree)
    (nonfold : ∀ e e' : D.subdivision.E, D.subdivision.src e = D.subdivision.src e' →
      s.toAmbient.mapE e = s.toAmbient.mapE e' → e = e')
    (d : P) (hyp : T.IsHyperbolic (ρ d)) : ∃ r : P, ρ r • s.w ∈ T.axis (ρ d) := by
  have inside := hyp.axis_subset (immersion_convex tree T.isTree s.toAmbient nonfold)
    (s.image_invariant d) ⟨s.w, Sum.inr (QuotientGroup.mk 1), by simp⟩
  obtain ⟨v,hv⟩ := T.axis_nonempty (ρ d)
  obtain ⟨line,_,isom,_,axis⟩ := hyp.exists_range_eq_axis hv
  have h0 : line 0 ∈ T.axis (ρ d) := axis ▸ Set.mem_range_self _
  have h1 : line 1 ∈ T.axis (ρ d) := axis ▸ Set.mem_range_self _
  obtain ⟨u0,hu0⟩ := inside h0
  obtain ⟨u1,hu1⟩ := inside h1
  have dist : D.subdivision.dist u0 u1 = 1 := by
    rw [← immersion_dist tree T.isTree s.toAmbient nonfold,hu0,hu1,isom]
    decide
  obtain ⟨e,hs,ht⟩ := SerreGraph.exists_src_eq_and_tgt_eq_of_dist_eq_one dist
  obtain ⟨q,j,b⟩ := e
  obtain ⟨r,rfl⟩ := QuotientGroup.mk_surjective q
  refine ⟨r,?_⟩
  cases b
  · change Sum.inr (QuotientGroup.mk r) = u1 at ht
    rw [← s.toAmbient_mid,ht,hu1]
    exact h1
  · change Sum.inr (QuotientGroup.mk r) = u0 at hs
    rw [← s.toAmbient_mid,hs,hu0]
    exact h0

/-- The surface-subgroup conjugacy criterion for the coset map just
constructed. The two vertex types are in different ambient orbits. The
midpoint and its two incident darts therefore require no extra valence or
surface-orbit hypotheses. -/
theorem reflects_of_coset_span (tree : D.subdivision.IsTree)
    (nonfold : ∀ e e' : D.subdivision.E, D.subdivision.src e = D.subdivision.src e' →
      s.toAmbient.mapE e = s.toAmbient.mapE e' → e = e')
    (types : ∀ g : G, g • s.v ≠ s.w)
    (μ : G) (central : ∀ p : P, Commute (ρ p) μ) (d : P) (hyp : T.IsHyperbolic (ρ d))
    (onAxis : s.w ∈ T.axis (ρ d)) (h : P)
    (localBound : MulAction.stabilizer G ({T.rev (s.dart false),T.rev (s.dart true)} : Set T.E) ≤
      Subgroup.zpowers μ ⊔ Subgroup.zpowers (ρ h)) :
    CurveRecovery.reflectsCyclicConjugates ρ d := by
  let C := Set.range s.toAmbient.mapV
  have inC : s.w ∈ C := ⟨Sum.inr (QuotientGroup.mk 1), by simp⟩
  have orbit (g : G) : g • s.w ∈ C → ∃ p : P, ρ p • s.w = g • s.w := by
    rintro ⟨z,hz⟩
    cases z with
    | inl q =>
      obtain ⟨p,rfl⟩ := QuotientGroup.mk_surjective q
      exact ((types (g⁻¹ * ρ p)) (by rw [mul_smul, ← s.toAmbient_old p, hz, inv_smul_smul])).elim
    | inr q =>
      obtain ⟨p,rfl⟩ := QuotientGroup.mk_surjective q
      exact ⟨p,hz⟩
  have pair : outgoing T C s.w = {T.rev (s.dart false),T.rev (s.dart true)} := by
    have him := incident_image tree T.isTree s.toAmbient nonfold
      (Sum.inr (QuotientGroup.mk 1))
    rw [midpoint_darts, s.toAmbient_mid, map_one, one_smul] at him
    change {k : T.E | T.src k = s.w ∧ T.tgt k ∈ Set.range s.toAmbient.mapV} = _
    rw [← him]
    change (fun e : (P ⧸ D.edge) × Bool × Bool => s.dartMap e) '' {(QuotientGroup.mk 1,false,true),(QuotientGroup.mk 1,true,true)} = _
    rw [Set.image_insert_eq, Set.image_singleton]
    change {T.rev (ρ 1 • s.dart false), T.rev (ρ 1 • s.dart true)} = _
    simp
  apply reflects_of_incident_darts T (immersion_convex tree T.isTree s.toAmbient nonfold)
    ⟨_,inC⟩ ρ s.image_invariant μ central d hyp s.w onAxis orbit pair h
  rwa [pair]

/-- The reflection conclusion for an arbitrary hyperbolic element of the
surface image, with no prescribed position of its axis. -/
theorem reflects_hyperbolic (tree : D.subdivision.IsTree)
    (nonfold : ∀ e e' : D.subdivision.E, D.subdivision.src e = D.subdivision.src e' →
      s.toAmbient.mapE e = s.toAmbient.mapE e' → e = e')
    (types : ∀ g : G, g • s.v ≠ s.w)
    (μ : G) (central : ∀ p : P, Commute (ρ p) μ) (d : P) (hyp : T.IsHyperbolic (ρ d))
    (h : P) (localBound : MulAction.stabilizer G ({T.rev (s.dart false),T.rev (s.dart true)} : Set T.E) ≤
      Subgroup.zpowers μ ⊔ Subgroup.zpowers (ρ h)) : CurveRecovery.reflectsCyclicConjugates ρ d := by
  obtain ⟨r,hr⟩ := s.midpoint_on_axis tree nonfold d hyp
  let d' := r⁻¹*d*r
  have eqn : ρ d' = (ρ r)⁻¹ * ρ d * ((ρ r)⁻¹)⁻¹ := by simp [d']
  have hyp' : T.IsHyperbolic (ρ d') := by
    rw [eqn]; exact GTree.isHyperbolic_conj_iff.mpr hyp
  have axis : s.w ∈ T.axis (ρ d') := by
    rw [eqn,GTree.mem_axis_conj_iff,inv_inv]
    exact hr
  have reflection := s.reflects_of_coset_span tree nonfold types μ central d' hyp' axis h localBound
  intro q hq
  have undo (b : G) : MulAut.conj (b * ρ r) (ρ d') = MulAut.conj b (ρ d) := by
    simp [eqn,MulAut.conj_apply,mul_assoc]
  obtain ⟨u,hu⟩ := reflection (q * ρ r) (by rwa [undo])
  refine ⟨u*r⁻¹,?_⟩
  rw [undo] at hu
  simpa [eqn,MulAut.conj_apply,mul_assoc] using hu

end Span
end HNNIncidence
end EmbeddedSurfaces.SurfaceTree

#print axioms EmbeddedSurfaces.SurfaceTree.translateCoset_equivariant
#print axioms EmbeddedSurfaces.SurfaceTree.HNNIncidence.Span.toAmbient
#print axioms EmbeddedSurfaces.SurfaceTree.HNNIncidence.Span.nonfolding
#print axioms EmbeddedSurfaces.SurfaceTree.HNNIncidence.Span.midpoint_darts
#print axioms EmbeddedSurfaces.SurfaceTree.HNNIncidence.Span.midpoint_on_axis
#print axioms EmbeddedSurfaces.SurfaceTree.HNNIncidence.Span.reflects_of_coset_span
#print axioms EmbeddedSurfaces.SurfaceTree.HNNIncidence.Span.reflects_hyperbolic
