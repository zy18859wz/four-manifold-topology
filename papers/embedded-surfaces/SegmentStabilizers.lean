import TauCeti.GroupTheory.GraphOfGroups.OneEdge
import TauCeti.GroupTheory.GraphOfGroups.SpanningTree
import TauCeti.GroupTheory.GraphOfGroups.BassSerreTree
import EmbeddedSurfaces.Algebra.SurgeryDiagrams

/-! The action on the Bass–Serre tree of an actual binary amalgam, with marked stabilizers. -/
open TauCeti TauCeti.GraphOfGroups

namespace EmbeddedSurfaces.Segment
open Amalgam MulAction
universe u v
variable {A B : Type u} {C : Type v} [Group A] [Group B] [Group C]
variable (l : C →* A) (j : C →* B) (hl : Function.Injective l) (hj : Function.Injective j)

private def spanTree : SerreGraph.segment.SpanningTree where
  darts := Set.univ
  rev_mem := fun _ _ => Set.mem_univ _
  isTree := by
    let Γ := SerreGraph.segment
    refine ⟨(Γ.restrict _ _).connected_iff.mpr ⟨⟨false⟩, (Γ.restrict _ _).preconnected_iff.mpr ?_⟩,
      (Γ.isAcyclic_restrict_iff _ _).mpr ?_⟩
    · intro a b
      obtain ⟨p⟩ := SerreGraph.segment_isTree.nonempty_path a b
      obtain ⟨q, _⟩ := Γ.exists_restrict_path Set.univ (fun _ _ => Set.mem_univ _) p
        (fun _ _ => Set.mem_univ _)
      exact ⟨q⟩
    · intro a p hp _
      exact (Γ.isAcyclic_iff.mp SerreGraph.segment_isTree.isAcyclic) a p hp

private theorem span_nonempty : spanTree.darts.Nonempty := ⟨false, Set.mem_univ _⟩

private abbrev diagram := segment l j hl hj
local instance : Group (π₁ (diagram l j hl hj) false) :=
  @π₁.instGroup SerreGraph.segment (diagram l j hl hj) false

private abbrev H := GroupPushout l j

private def structural : (b : SerreGraph.segment.V) → (diagram l j hl hj).vertexGroup b →* H l j
  | false => left l j
  | true => right l j

private noncomputable def toPushout :
    π₁Tree (diagram l j hl hj) spanTree.darts →* H l j :=
  π₁Tree.lift (structural l j hl hj) (fun _ => 1) (fun _ _ => rfl) (fun _ => by simp)
    (fun e c => by
      simp only [one_mul, inv_one, mul_one]
      cases e
      · simp only [diagram, segment_ω_false, segment_α_false]
        exact (edge_identification l j c).symm
      · simp only [diagram, segment_ω_true, segment_α_true]
        exact edge_identification l j c)

private noncomputable def fromPushout :
    H l j →* π₁Tree (diagram l j hl hj) spanTree.darts :=
  Amalgam.lift l j (π₁Tree.of (𝔸 := diagram l j hl hj) spanTree.darts false)
    (π₁Tree.of (𝔸 := diagram l j hl hj) spanTree.darts true)
    (MonoidHom.ext fun c => (π₁Tree.of_true_eq_of_false (hf := hl) (hg := hj) span_nonempty c).symm)

private theorem from_left (x : A) :
    fromPushout l j hl hj (left l j x) = π₁Tree.of spanTree.darts false x :=
  Amalgam.lift_left l j _ _ _ x

private theorem from_right (x : B) :
    fromPushout l j hl hj (right l j x) = π₁Tree.of spanTree.darts true x :=
  Amalgam.lift_right l j _ _ _ x

private noncomputable def presentationEquiv :
    π₁Tree (diagram l j hl hj) spanTree.darts ≃* H l j :=
  MonoidHom.toMulEquiv (toPushout l j hl hj) (fromPushout l j hl hj)
    (π₁Tree.hom_ext (fun b => by
      apply MonoidHom.ext
      intro x
      simp only [MonoidHom.comp_apply, MonoidHom.id_apply, toPushout, π₁Tree.lift_of]
      cases b with
      | false => exact from_left l j hl hj x
      | true => exact from_right l j hl hj x) fun e => by
        simp [π₁Tree.edge_segment_eq_one span_nonempty])
    (Monoid.PushoutI.hom_ext_nonempty fun b => by
      apply MonoidHom.ext
      intro x
      cases b with
      | false =>
        change toPushout l j hl hj (fromPushout l j hl hj (left l j x)) = left l j x
        rw [from_left]; exact π₁Tree.lift_of ..
      | true =>
        change toPushout l j hl hj (fromPushout l j hl hj (right l j x)) = right l j x
        rw [from_right]; exact π₁Tree.lift_of ..)

/-- The path definition of the fundamental group of the segment agrees with the binary pushout.
The two vertex homomorphisms are the original inclusions. -/
noncomputable def pathEquiv : π₁ (diagram l j hl hj) false ≃* GroupPushout l j :=
  (π₁Equiv _ false spanTree).trans (presentationEquiv l j hl hj)

/-- The Bass–Serre tree acted on by the binary pushout itself. -/
noncomputable def tree : GTree (GroupPushout l j) where
  toSerreGraph := (bassSerreTree (diagram l j hl hj) false).toSerreGraph
  isTree := (bassSerreTree (diagram l j hl hj) false).isTree
  action := (bassSerreTree (diagram l j hl hj) false).action.comp
    (pathEquiv l j hl hj).symm.toMonoidHom
  action_smul_ne_rev h := (bassSerreTree (diagram l j hl hj) false).action_smul_ne_rev
    ((pathEquiv l j hl hj).symm h)

private noncomputable def pathLabel {b : SerreGraph.segment.V}
    (p : (diagram l j hl hj).Path ⟨false⟩ ⟨b⟩) : GroupPushout l j :=
  presentationEquiv l j hl hj (p.toπ₁Tree spanTree.darts)

private theorem vertex_comp {b : SerreGraph.segment.V} (p : (diagram l j hl hj).Path ⟨false⟩ ⟨b⟩) :
    (pathEquiv l j hl hj).toMonoidHom.comp (π₁.vertexHom p) =
      (MulAut.conj (pathLabel l j hl hj p)).toMonoidHom.comp (structural l j hl hj b) := by
  ext x
  change presentationEquiv l j hl hj (π₁Equiv _ false spanTree (π₁.vertexHom p x)) = _
  erw [π₁Equiv_apply (diagram l j hl hj) false spanTree, π₁.toπ₁Tree_vertexHom spanTree.darts p x, map_mul, map_mul, map_inv]
  change _ = pathLabel l j hl hj p * structural l j hl hj b x * (pathLabel l j hl hj p)⁻¹
  congr 2

private theorem vertex_transfer (v : (tree l j hl hj).V) :
    stabilizer (H l j) v =
      (stabilizer (π₁ (diagram l j hl hj) false) (show (bassSerreTree (diagram l j hl hj) false).V from v)).map
        (pathEquiv l j hl hj).toMonoidHom := by
  ext h
  rw [Subgroup.mem_map_equiv]
  rfl

private theorem dart_transfer (e : (tree l j hl hj).E) :
    stabilizer (H l j) e =
      (stabilizer (π₁ (diagram l j hl hj) false) (show (bassSerreTree (diagram l j hl hj) false).E from e)).map
        (pathEquiv l j hl hj).toMonoidHom := by
  ext h
  rw [Subgroup.mem_map_equiv]
  rfl

/-- Every vertex stabilizer is conjugate to one of the two structural vertex subgroups. -/
theorem vertex_stabilizer (v : (tree l j hl hj).V) :
    ∃ q : GroupPushout l j,
      stabilizer (GroupPushout l j) v = (left l j).range.map (MulAut.conj q).toMonoidHom ∨
      stabilizer (GroupPushout l j) v = (right l j).range.map (MulAut.conj q).toMonoidHom := by
  obtain ⟨b,p,hp⟩ := bassSerreVertex_surjective (𝔸 := diagram l j hl hj) (a := false) v
  refine ⟨pathLabel l j hl hj p, ?_⟩
  erw [vertex_transfer, ← hp, stabilizer_bassSerreVertex p, MonoidHom.map_range, vertex_comp,
    MonoidHom.range_comp]
  cases b
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem incidence_comp {b c : SerreGraph.segment.V} (e : b ⟶ c) :
    (structural l j hl hj b).comp ((diagram l j hl hj).αArrow e) =
      (left l j).comp l := by
  obtain ⟨e, rfl, rfl⟩ := e
  cases e
  · ext x
    change left l j ((diagram l j hl hj).α false x) = left l j (l x)
    rw [segment_α_false]; rfl
  · ext x
    change right l j ((diagram l j hl hj).α true x) = left l j (l x)
    rw [segment_α_true]
    exact (edge_identification l j x).symm

/-- Every dart stabilizer is conjugate to the actual common image of the edge group. -/
theorem dart_stabilizer (e : (tree l j hl hj).E) :
    ∃ q : GroupPushout l j, stabilizer (GroupPushout l j) e =
      ((left l j).comp l).range.map (MulAut.conj q).toMonoidHom := by
  obtain ⟨b,c,p,d,hd⟩ := bassSerreDart_surjective (𝔸 := diagram l j hl hj) (a := false) e
  refine ⟨pathLabel l j hl hj p, ?_⟩
  erw [dart_transfer, ← hd, stabilizer_bassSerreDart p d, Subgroup.map_map, vertex_comp,
    ← Subgroup.map_map, MonoidHom.map_range, incidence_comp]
  rfl

private abbrev forward : @Quiver.Hom SerreGraph.segment.V SerreGraph.segment.toQuiver false true := ⟨false,rfl,rfl⟩

private abbrev start : (diagram l j hl hj).Path ⟨false⟩ ⟨false⟩ := Quiver.Path.nil

/-- A fundamental dart of the amalgam tree, from the A vertex to the B vertex. -/
noncomputable def baseDart : (tree l j hl hj).E :=
  bassSerreDart (start l j hl hj) forward

/-- The endpoints of the fundamental dart have distinct types even when their stabilizers are
abstractly isomorphic. -/
theorem endpoint_orbits_disjoint (q : GroupPushout l j) :
    q • (tree l j hl hj).src (baseDart l j hl hj) ≠ (tree l j hl hj).tgt (baseDart l j hl hj) := by
  let D := diagram l j hl hj
  let π := bassSerreProjection D false
  intro h
  have eqn := congrArg π.mapV h
  change π.mapV ((pathEquiv l j hl hj).symm q • (bassSerreTree D false).src (baseDart l j hl hj)) =
    π.mapV ((bassSerreTree D false).tgt (baseDart l j hl hj)) at eqn
  unfold baseDart at eqn
  erw [bassSerreProjection_mapV_smul,src_bassSerreDart (start l j hl hj) forward,tgt_bassSerreDart (start l j hl hj) forward,
    bassSerreProjection_mapV_bassSerreVertex,bassSerreProjection_mapV_bassSerreVertex] at eqn
  exact Bool.false_ne_true eqn

private theorem start_label : pathLabel l j hl hj (start l j hl hj) = 1 := by
  change presentationEquiv l j hl hj (Path.toπ₁Tree spanTree.darts Quiver.Path.nil) = 1
  rw [Path.toπ₁Tree_nil, map_one]

private theorem end_label : pathLabel l j hl hj ((start l j hl hj).cons (.dart forward)) = 1 := by
  change presentationEquiv l j hl hj (Path.toπ₁Tree spanTree.darts
    ((start l j hl hj).cons (.dart forward))) = 1
  rw [Path.toπ₁Tree_cons]
  change presentationEquiv l j hl hj (Path.toπ₁Tree spanTree.darts Quiver.Path.nil *
    π₁Tree.edge spanTree.darts false) = 1
  erw [Path.toπ₁Tree_nil,π₁Tree.edge_segment_eq_one (hf := hl) (hg := hj) span_nonempty false, one_mul, map_one]

private theorem vertex_of_path {b : SerreGraph.segment.V}
    (p : (diagram l j hl hj).Path ⟨false⟩ ⟨b⟩) (hp : pathLabel l j hl hj p = 1) :
    stabilizer (GroupPushout l j) (show (tree l j hl hj).V from bassSerreVertex p) =
      (structural l j hl hj b).range := by
  erw [vertex_transfer,stabilizer_bassSerreVertex p,MonoidHom.map_range,vertex_comp,hp]
  congr 1
  ext x
  change 1 * _ * (1 : H l j)⁻¹ = _
  simp

theorem source_stabilizer : stabilizer (GroupPushout l j)
    ((tree l j hl hj).src (baseDart l j hl hj)) = (left l j).range := by
  exact (congrArg (fun v : (tree l j hl hj).V => stabilizer (GroupPushout l j) v)
    (src_bassSerreDart (start l j hl hj) forward)).trans (vertex_of_path l j hl hj _ (start_label ..))

theorem target_stabilizer : stabilizer (GroupPushout l j)
    ((tree l j hl hj).tgt (baseDart l j hl hj)) = (right l j).range := by
  exact (congrArg (fun v : (tree l j hl hj).V => stabilizer (GroupPushout l j) v)
    (tgt_bassSerreDart (start l j hl hj) forward)).trans (vertex_of_path l j hl hj _ (end_label ..))

theorem baseDart_stabilizer : stabilizer (GroupPushout l j) (baseDart l j hl hj) =
    ((left l j).comp l).range := by
  let : Group ((diagram l j hl hj).vertexGroup false) := ‹Group A›
  unfold baseDart
  erw [dart_transfer,stabilizer_bassSerreDart (start l j hl hj) forward,Subgroup.map_map,
    vertex_comp,start_label,← Subgroup.map_map,MonoidHom.map_range,incidence_comp]
  ext x
  rw [Subgroup.mem_map_equiv]
  change 1⁻¹ * x * 1 ∈ ((left l j).comp l).range ↔ x ∈ _
  rw [inv_one,one_mul,mul_one]

#print axioms endpoint_orbits_disjoint
#print axioms source_stabilizer
#print axioms target_stabilizer
#print axioms baseDart_stabilizer

#print axioms pathEquiv
#print axioms tree
#print axioms vertex_stabilizer
#print axioms dart_stabilizer
end EmbeddedSurfaces.Segment
