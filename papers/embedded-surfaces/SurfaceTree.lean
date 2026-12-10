import TauCeti.GroupTheory.GTree.Axis
import EmbeddedSurfaces.Algebra.CurveRecovery
import EmbeddedSurfaces.Algebra.Normalization

/-! # Conjugacy via a surface subtree (Niu v2, Lemma 6.6)

The subtree is a nonempty convex vertex set in a genuine simplicial G-tree.
At a vertex of a tree the incident edges are identified by their other endpoint.
Consequently the two neighbors in the subtree encode the unordered edge pair.
-/
namespace EmbeddedSurfaces.SurfaceTree

open TauCeti
open scoped Pointwise

variable {G P : Type*} [Group G] [Group P] (T : GTree G)

/-- Neighbors of a vertex inside the specified subtree. -/
def neighbors (C : Set T.V) (v : T.V) : Set T.V := {w | w ∈ C ∧ T.dist v w = 1}

private theorem pair_eq_of_mem {V : Type*} {a b l r : V} (hab : a ≠ b)
    (ha : a ∈ ({l,r} : Set V)) (hb : b ∈ ({l,r} : Set V)) :
    ({a,b} : Set V) = {l,r} := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
  rcases ha with h | h <;> rcases hb with k | k <;> subst_vars <;> simp_all [Set.pair_comm]

/-- A hyperbolic axis in a subtree passes through the entire unordered
neighbor pair at a vertex of valence two. Any translate through that vertex
contained in the subtree has to use the same pair. -/
theorem stabilizes_neighbors_of_smul_axis {C : Set T.V} {x b : G}
    (hx : T.IsHyperbolic x) {v : T.V} (hv : v ∈ T.axis x)
    (inside : T.axis x ⊆ C) (translated : ∀ w ∈ T.axis x, b • w ∈ C)
    (fixes : b • v = v) {l r : T.V} (two : neighbors T C v = {l,r}) :
    b • neighbors T C v = neighbors T C v := by
  obtain ⟨c, hc0, hd, _, hc⟩ := hx.exists_range_eq_axis hv
  have inAxis (n : ℤ) : c n ∈ T.axis x := hc ▸ Set.mem_range_self n
  have distOne (n : ℤ) (hn : n = -1 ∨ n = 1) : T.dist v (c n) = 1 := by
    rw [← hc0, hd]
    rcases hn with rfl | rfl <;> decide
  have distinct : c (-1) ≠ c 1 := by
    intro he
    have h := hd (-1) 1
    rw [he, TauCeti.SerreGraph.dist_self] at h
    contradiction
  have before (n : ℤ) (hn : n = -1 ∨ n = 1) : c n ∈ ({l,r} : Set T.V) := by
    rw [← two]
    exact ⟨inside (inAxis n),distOne n hn⟩
  have after (n : ℤ) (hn : n = -1 ∨ n = 1) : b • c n ∈ ({l,r} : Set T.V) := by
    rw [← two]
    refine ⟨translated _ (inAxis n),?_⟩
    rw [← fixes, T.dist_smul, distOne n hn]
  have pair := pair_eq_of_mem distinct (before _ (.inl rfl)) (before _ (.inr rfl))
  have different : b • c (-1) ≠ b • c 1 :=
    fun h => distinct ((MulAction.injective b) h)
  have moved := pair_eq_of_mem different (after _ (.inl rfl)) (after _ (.inr rfl))
  rw [two, ← pair]
  simpa only [Set.smul_set_insert, Set.smul_set_singleton] using moved.trans pair.symm

/-- A stronger elementwise form of the subgroup conjugacy conclusion of v2.
The vertex stabilizer condition is used only in the direction that bounds
the unordered pair stabilizer by the surface image and the meridian. -/
theorem conjugate_in_image {C : Set T.V} (hC : T.IsConvex C) (hne : C.Nonempty)
    (ρ : P →* G) (invariant : ∀ s : P, ∀ w, ρ s • w ∈ C ↔ w ∈ C)
    (μ : G) (central : ∀ s : P, Commute (ρ s) μ)
    (d : P) (hyperbolic : T.IsHyperbolic (ρ d))
    (v : T.V) (hv : v ∈ T.axis (ρ d))
    (orbit : ∀ g : G, g • v ∈ C → ∃ s : P, ρ s • v = g • v)
    {l r : T.V} (two : neighbors T C v = {l,r})
    (stabilizer : ∀ b : G, b • v = v → b • neighbors T C v = neighbors T C v →
      b ∈ ρ.range ⊔ Subgroup.zpowers μ)
    (g : G) (inImage : MulAut.conj g (ρ d) ∈ ρ.range) :
    ∃ s : P, MulAut.conj g (ρ d) = MulAut.conj (ρ s) (ρ d) := by
  obtain ⟨y, hy⟩ := inImage
  have inOriginal := hyperbolic.axis_subset hC (invariant d) hne
  have hypY : T.IsHyperbolic (ρ y) := by
    rw [hy, MulAut.conj_apply]
    exact GTree.isHyperbolic_conj_iff.mpr hyperbolic
  have inMoved (w : T.V) (hw : w ∈ T.axis (ρ d)) : g • w ∈ C := by
    apply hypY.axis_subset hC (invariant y) hne
    rw [hy, MulAut.conj_apply, GTree.mem_axis_conj_iff, inv_smul_smul]
    exact hw
  obtain ⟨s, hs⟩ := orbit g (inMoved _ hv)
  let b := (ρ s)⁻¹ * g
  have fixes : b • v = v := by simp [b, mul_smul, ← hs]
  have moved (w : T.V) (hw : w ∈ T.axis (ρ d)) : b • w ∈ C := by
    change ((ρ s)⁻¹ * g) • w ∈ C
    rw [mul_smul, ← map_inv, invariant]
    exact inMoved _ hw
  have hb := stabilizer b fixes
    (stabilizes_neighbors_of_smul_axis T hyperbolic hv inOriginal moved fixes two)
  obtain ⟨a,n,ha⟩ := peripheral_factorization ρ μ central hb
  have hg : g = ρ (s*a) * μ ^ n := by
    rw [map_mul, mul_assoc, ← ha]
    simp [b]
  refine ⟨s*a, ?_⟩
  have cancel : μ ^ n * ρ d * (μ ^ n)⁻¹ = ρ d := by
    rw [((central d).zpow_right n).symm.eq, mul_assoc, mul_inv_cancel, mul_one]
  rw [hg, MulAut.conj_apply, MulAut.conj_apply]
  calc
    _ = ρ (s*a) * (μ ^ n * ρ d * (μ ^ n)⁻¹) * (ρ (s*a))⁻¹ := by group
    _ = _ := by rw [cancel]

/-- The exact conjugacy-reflection predicate consumed by the reverse induction. -/
theorem reflectsCyclicConjugates {C : Set T.V} (hC : T.IsConvex C) (hne : C.Nonempty)
    (ρ : P →* G) (invariant : ∀ s : P, ∀ w, ρ s • w ∈ C ↔ w ∈ C)
    (μ : G) (central : ∀ s : P, Commute (ρ s) μ)
    (d : P) (hyperbolic : T.IsHyperbolic (ρ d)) (v : T.V) (hv : v ∈ T.axis (ρ d))
    (orbit : ∀ g : G, g • v ∈ C → ∃ s : P, ρ s • v = g • v)
    {l r : T.V} (two : neighbors T C v = {l,r})
    (stabilizer : ∀ b : G, b • v = v → b • neighbors T C v = neighbors T C v →
      b ∈ ρ.range ⊔ Subgroup.zpowers μ) :
    CurveRecovery.reflectsCyclicConjugates ρ d := by
  intro g hg
  obtain ⟨s, hs⟩ := conjugate_in_image T hC hne ρ invariant μ central d hyperbolic v hv
    orbit two stabilizer g (Subgroup.zpowers_le.mp hg)
  exact ⟨s, congrArg Subgroup.zpowers hs⟩

/-- The darts of the subtree oriented away from the chosen vertex. -/
def outgoing (C : Set T.V) (v : T.V) : Set T.E := {e | T.src e = v ∧ T.tgt e ∈ C}

private theorem dist_dart (e : T.E) : T.dist (T.src e) (T.tgt e) = 1 := by
  have h := T.toSerreGraph.dist_src_tgt_le_one e
  have hn : T.dist (T.src e) (T.tgt e) ≠ 0 := fun hz =>
    T.isAcyclic.src_ne_tgt e ((TauCeti.SerreGraph.dist_eq_zero_iff (T.nonempty_path _ _)).mp hz)
  omega

/-- Neighbors at unit distance are exactly the other endpoints of incident darts. -/
theorem target_image_outgoing (C : Set T.V) (v : T.V) :
    T.tgt '' outgoing T C v = neighbors T C v := by
  ext w
  constructor
  · intro h
    obtain ⟨e, ⟨hs, ht⟩, rfl⟩ := h
    exact ⟨ht, hs ▸ dist_dart T e⟩
  · rintro ⟨hw,hd⟩
    obtain ⟨e,hs,ht⟩ := TauCeti.SerreGraph.exists_src_eq_and_tgt_eq_of_dist_eq_one hd
    exact ⟨e, ⟨hs, ht ▸ hw⟩, ht⟩

/-- A stabilizer of the vertex and its neighbors preserves the incident darts. -/
theorem stabilizes_outgoing {C : Set T.V} {v : T.V} {b : G} (fixes : b • v = v)
    (hn : b • neighbors T C v = neighbors T C v) :
    b • outgoing T C v = outgoing T C v := by
  have invfix : b⁻¹ • v = v := by rw [← fixes, inv_smul_smul, fixes]
  have hm (w : T.V) : b⁻¹ • w ∈ neighbors T C v ↔ w ∈ neighbors T C v := by
    rw [← Set.mem_smul_set_iff_inv_smul_mem, hn]
  have mem (e : T.E) : e ∈ outgoing T C v ↔ T.src e = v ∧ T.tgt e ∈ neighbors T C v := by
    constructor
    · rintro ⟨hs,ht⟩
      exact ⟨hs,ht,hs ▸ dist_dart T e⟩
    · rintro ⟨hs,ht⟩
      exact ⟨hs,ht.1⟩
  ext e
  rw [Set.mem_smul_set_iff_inv_smul_mem, mem, mem, T.src_smul, T.tgt_smul, hm]
  rw [← invfix, (MulAction.injective b⁻¹).eq_iff, invfix]

/-- Lemma 6.6 in dart form. Two incident darts give the two half-edges.
Only the upper bound from the paper's stabilizer equality is needed. -/
theorem reflects_of_incident_darts {C : Set T.V} (hC : T.IsConvex C) (hne : C.Nonempty)
    (ρ : P →* G) (invariant : ∀ s : P, ∀ w, ρ s • w ∈ C ↔ w ∈ C)
    (μ : G) (central : ∀ s : P, Commute (ρ s) μ)
    (d : P) (hyperbolic : T.IsHyperbolic (ρ d)) (v : T.V) (hv : v ∈ T.axis (ρ d))
    (orbit : ∀ g : G, g • v ∈ C → ∃ s : P, ρ s • v = g • v)
    {e f : T.E} (two : outgoing T C v = {e,f}) (h : P)
    (edgeBound : MulAction.stabilizer G (outgoing T C v) ≤
      Subgroup.zpowers μ ⊔ Subgroup.zpowers (ρ h)) :
    CurveRecovery.reflectsCyclicConjugates ρ d := by
  have pair : neighbors T C v = {T.tgt e, T.tgt f} := by
    rw [← target_image_outgoing, two]
    simp
  apply reflectsCyclicConjugates T hC hne ρ invariant μ central d hyperbolic v hv orbit pair
  intro b fixes hb
  have hh : Subgroup.zpowers (ρ h) ≤ ρ.range := Subgroup.zpowers_le.mpr ⟨h,rfl⟩
  exact (sup_le le_sup_right (hh.trans le_sup_left)) (edgeBound (stabilizes_outgoing T fixes hb))

section Immersion

open SerreGraph

variable {U A : SerreGraph} (uTree : U.IsTree) (aTree : A.IsTree) (f : U.Hom A)
  (localInj : ∀ e e' : U.E, U.src e = U.src e' → f.mapE e = f.mapE e' → e = e')

include uTree aTree localInj

/-- The nonfolding argument of Proposition 8.2. A locally injective tree map
preserves combinatorial distances. -/
theorem immersion_dist (a b : U.V) : A.dist (f.mapV a) (f.mapV b) = U.dist a b := by
  obtain ⟨p,hp⟩ := exists_length_eq_dist (uTree.nonempty_path a b)
  obtain ⟨q,hq⟩ := exists_length_eq_dist (aTree.nonempty_path (f.mapV a) (f.mapV b))
  have eqn := aTree.isAcyclic.eq_of_isReduced
    (f.isReduced_mapPath localInj p (Path.isReduced_of_length_le_dist hp.le))
    (Path.isReduced_of_length_le_dist hq.le)
  exact hq.symm.trans ((congrArg Quiver.Path.length eqn.symm).trans
    ((Prefunctor.length_mapPath f.toPrefunctor p).trans hp))

/-- A locally injective tree map is globally injective on vertices and darts. -/
theorem immersion_injective : Function.Injective f.mapV ∧ Function.Injective f.mapE := by
  have vertex : Function.Injective f.mapV := by
    intro a b hab
    apply (dist_eq_zero_iff (uTree.nonempty_path a b)).mp
    rw [← immersion_dist uTree aTree f localInj, hab, dist_self]
  refine ⟨vertex, fun e e' he => localInj e e' (vertex ?_) he⟩
  simpa using congrArg A.src he

/-- The vertex image contains every reduced path joining its points. -/
theorem immersion_convex : A.IsConvex (Set.range f.mapV) := by
  rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩ p hp e he
  obtain ⟨q,hq⟩ := exists_length_eq_dist (uTree.nonempty_path a b)
  have eqn := aTree.isAcyclic.eq_of_isReduced hp
    (f.isReduced_mapPath localInj q (Path.isReduced_of_length_le_dist hq.le))
  rw [eqn] at he
  have mapped : e ∈ (Path.darts U q).map f.mapE :=
    (congrArg (fun l : List A.E => e ∈ l) (Hom.darts_mapPath U f q)).mp he
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp mapped
  exact ⟨_, (f.map_src k).symm⟩

/-- At an embedded vertex the outgoing darts of the image are precisely
the image of the outgoing darts upstairs. Thus a subdividing midpoint of
valence two still has valence two in the embedded subtree. -/
theorem incident_image (v : U.V) :
    f.mapE '' {e : U.E | U.src e = v} =
      {e : A.E | A.src e = f.mapV v ∧ A.tgt e ∈ Set.range f.mapV} := by
  ext e
  constructor
  · rintro ⟨k,hk,rfl⟩
    exact ⟨(f.map_src k).trans (congrArg f.mapV hk), _, (show A.tgt (f.mapE k) = f.mapV (U.tgt k) by simp).symm⟩
  · rintro ⟨hs, w, hw⟩
    have dist : A.dist (A.src e) (A.tgt e) = 1 := by
      have bound := A.dist_src_tgt_le_one e
      have hn : A.dist (A.src e) (A.tgt e) ≠ 0 := fun hz =>
        aTree.isAcyclic.src_ne_tgt e ((dist_eq_zero_iff (aTree.nonempty_path _ _)).mp hz)
      omega
    rw [hs, ← hw, immersion_dist uTree aTree f localInj] at dist
    obtain ⟨k,ks,kt⟩ := exists_src_eq_and_tgt_eq_of_dist_eq_one dist
    refine ⟨k,ks,aTree.isAcyclic.eq_of_src_eq_of_tgt_eq ?_ ?_⟩
    · rw [f.map_src,ks,hs]
    · simpa only [Hom.map_tgt, kt] using hw

end Immersion

section Cosets

variable {P G : Type*} [Group P] [Group G] (ρ : P →* G) (A : Subgroup G)
  {δ τ : P} (intersection : A.comap ρ = Subgroup.zpowers δ)

include intersection

/-- Equality of old-vertex half-edge images is exactly the first boundary
coset relation (the images are actual left cosets of the edge subgroup). -/
theorem first_family_eq (a b : P) :
    (QuotientGroup.mk (ρ a) : G ⧸ A) = QuotientGroup.mk (ρ b) ↔
      a⁻¹ * b ∈ Subgroup.zpowers δ := by
  rw [QuotientGroup.eq, ← intersection]
  change _ ↔ ρ (a⁻¹ * b) ∈ A
  rw [map_mul,map_inv]

/-- The other family is based at the old stable letter. Its equality relation
uses the conjugate boundary subgroup from the HNN relation. -/
theorem second_family_eq (a b : P) :
    (QuotientGroup.mk (ρ a * ρ τ) : G ⧸ A) = QuotientGroup.mk (ρ b * ρ τ) ↔
      a⁻¹ * b ∈ Subgroup.zpowers (MulAut.conj τ δ) := by
  have e : (QuotientGroup.mk (ρ a * ρ τ) : G ⧸ A) = QuotientGroup.mk (ρ b * ρ τ) ↔
      τ⁻¹ * (a⁻¹ * b) * τ ∈ Subgroup.zpowers δ := by
    rw [QuotientGroup.eq, ← intersection]
    change _ ↔ ρ (τ⁻¹ * (a⁻¹ * b) * τ) ∈ A
    simp [map_mul, mul_assoc]
  rw [e]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    change δ ^ n = τ⁻¹ * (a⁻¹ * b) * τ at hn
    change (MulAut.conj τ δ) ^ n = _
    rw [← map_zpow (MulAut.conj τ) δ n, hn, MulAut.conj_apply]
    group
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    change (MulAut.conj τ δ) ^ n = a⁻¹ * b at hn
    change δ ^ n = _
    rw [← hn, ← map_zpow (MulAut.conj τ) δ n, MulAut.conj_apply]
    group

/-- The two old-vertex half-edge families are disjoint when the first
boundary subgroup lies in the cut-surface group and the stable letter does not. -/
theorem different_families {R : Subgroup P} (hδ : δ ∈ R) (hτ : τ ∉ R)
    (a b : R) :
    (QuotientGroup.mk (ρ a) : G ⧸ A) ≠ QuotientGroup.mk (ρ b * ρ τ) := by
  intro he
  have inA := QuotientGroup.eq.mp he
  have hin : (a : P)⁻¹ * b * τ ∈ A.comap ρ := by
    simpa only [Subgroup.mem_comap, map_mul, map_inv, mul_assoc] using inA
  rw [intersection] at hin
  have h := (Subgroup.zpowers_le.mpr hδ) hin
  apply hτ
  simpa only [inv_mul_cancel_left] using
    R.mul_mem (R.inv_mem (R.mul_mem (R.inv_mem a.property) b.property)) h

end Cosets

section SurfaceAction

variable (U : GTree P) (ρ : P →* G)
  (f : U.toSerreGraph.Hom T.toSerreGraph)
  (localInj : ∀ e e' : U.E, U.src e = U.src e' → f.mapE e = f.mapE e' → e = e')
  (equivariant : ∀ (s : P) (w : U.V), f.mapV (s • w) = ρ s • f.mapV w)

include localInj equivariant

/-- The application of the subtree criterion used in §8. A nonfolding
equivariant map from the subdivided surface tree supplies the invariant
convex subtree. Valence two is checked upstairs; the orbit hypothesis is
only about vertices of the marked type in the domain. -/
theorem reflects_of_equivariant_immersion (μ : G) (central : ∀ s : P, Commute (ρ s) μ)
    (d : P) (hyperbolic : T.IsHyperbolic (ρ d)) (v : U.V) (hv : f.mapV v ∈ T.axis (ρ d))
    (orbit : ∀ (g : G) (w : U.V), f.mapV w = g • f.mapV v → ∃ s : P, s • v = w)
    {e e' : U.E} (two : {k : U.E | U.src k = v} = {e,e'})
    (h : P) (edgeBound : MulAction.stabilizer G ({f.mapE e,f.mapE e'} : Set T.E) ≤
      Subgroup.zpowers μ ⊔ Subgroup.zpowers (ρ h)) :
    CurveRecovery.reflectsCyclicConjugates ρ d := by
  let C := Set.range f.mapV
  have invariant (s : P) (w : T.V) : ρ s • w ∈ C ↔ w ∈ C := by
    constructor
    · rintro ⟨z, hz⟩
      exact ⟨s⁻¹ • z, by rw [equivariant, hz, map_inv, inv_smul_smul]⟩
    · rintro ⟨z, rfl⟩
      exact ⟨s • z, equivariant s z⟩
  have orbit' (g : G) (hg : g • f.mapV v ∈ C) : ∃ s : P, ρ s • f.mapV v = g • f.mapV v := by
    obtain ⟨w, hw⟩ := hg
    obtain ⟨s,hs⟩ := orbit g w hw
    exact ⟨s, (equivariant s v).symm.trans ((congrArg f.mapV hs).trans hw)⟩
  have imagePair : outgoing T C (f.mapV v) = {f.mapE e, f.mapE e'} := by
    change {k : T.E | T.src k = f.mapV v ∧ T.tgt k ∈ Set.range f.mapV} = _
    rw [← incident_image U.isTree T.isTree f localInj v, two]
    simp
  apply reflects_of_incident_darts T (immersion_convex U.isTree T.isTree f localInj)
    ⟨_, ⟨v,rfl⟩⟩ ρ invariant μ central d hyperbolic (f.mapV v) hv orbit' imagePair h
  rwa [imagePair]

end SurfaceAction

end EmbeddedSurfaces.SurfaceTree

#print axioms EmbeddedSurfaces.SurfaceTree.stabilizes_neighbors_of_smul_axis
#print axioms EmbeddedSurfaces.SurfaceTree.conjugate_in_image
#print axioms EmbeddedSurfaces.SurfaceTree.reflectsCyclicConjugates
#print axioms EmbeddedSurfaces.SurfaceTree.target_image_outgoing
#print axioms EmbeddedSurfaces.SurfaceTree.stabilizes_outgoing
#print axioms EmbeddedSurfaces.SurfaceTree.reflects_of_incident_darts

#print axioms EmbeddedSurfaces.SurfaceTree.immersion_dist
#print axioms EmbeddedSurfaces.SurfaceTree.immersion_injective
#print axioms EmbeddedSurfaces.SurfaceTree.immersion_convex
#print axioms EmbeddedSurfaces.SurfaceTree.incident_image

#print axioms EmbeddedSurfaces.SurfaceTree.first_family_eq
#print axioms EmbeddedSurfaces.SurfaceTree.second_family_eq
#print axioms EmbeddedSurfaces.SurfaceTree.different_families

#print axioms EmbeddedSurfaces.SurfaceTree.reflects_of_equivariant_immersion
