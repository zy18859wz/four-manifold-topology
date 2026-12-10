import ChainVIIAmbientStraighten

/-! Finiteness in the actual mapping class group for a simultaneously realized
chain. Passage from the individual isotopy classes to such a representative
is stated separately as simultaneous ambient alignment. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open Set Function Topology
namespace EmbeddedSurfaces.Geometry.Seed.FillChain.ChainStabilizer
open Labels Labels.MarkedCircle Labels.PinchedCollar
variable {g : ℕ} (o : Orientation 2 (surface g))
local notation "Σ" => orientedSurface g o

/-- Each labelled circle is preserved as an actual subset by one
representative of the mapping class. -/
def literalClasses : Set (MappingClass Σ) :=
  {q | ∃ f : positive Σ, QuotientGroup.mk f=q ∧
    ∀ i : Fin (2*g), f.val '' range (curve i) = range (curve i)}

private def straightClasses (b : Fin (2*g) → Bool) : Set (MappingClass Σ) :=
  {q | ∃ f : positive Σ, QuotientGroup.mk f=q ∧
    ∀ i z, f.val (Graph.edge i z)=Graph.edge i (direction (b i) z)}

private theorem trace {q : MappingClass Σ} (hq : q ∈ literalClasses o) :
    ∃ b, q ∈ straightClasses o b := by
  obtain ⟨f,rfl,keep⟩:=hq
  obtain ⟨b,H,h0,act⟩ := AmbientStraighten.ambient (g:=g) f.val (fun i => by rw [Graph.edge_range]; exact keep i)
  let pos : Family (positive Σ) :=
    { atTime t := ⟨(H.atTime t).val, preserves_slice (S:=Σ) H h0 t⟩
      forward := H.forward, backward := H.backward }
  have eqn : (QuotientGroup.mk (pos.atTime 1) : MappingClass Σ)=1 :=
    (QuotientGroup.eq_one_iff _).mpr ⟨pos,Subtype.ext h0,rfl⟩
  exact ⟨b,(pos.atTime 1)*f,by rw [QuotientGroup.mk_mul,eqn,one_mul],act⟩

/-- All mapping classes admitting a single representative preserving the
individual geometric circles form a finite set, in every positive genus. -/
theorem finite_literal (hg : 0<g) : (literalClasses o).Finite := by
  classical
  apply (finite_iUnion (f:=straightClasses o) (fun b => ?_)).subset
  · intro q h; exact mem_iUnion.mpr (trace o h)
  by_cases ne : (straightClasses o b).Nonempty
  · obtain ⟨q₀,f₀,rfl,h₀⟩ := ne
    apply ((ClosedPolygon.finite_pointwise_chain hg o).image
      (fun p : MappingClass Σ => (QuotientGroup.mk f₀)*p)).subset
    rintro q ⟨f,rfl,hh⟩
    refine ⟨(QuotientGroup.mk f₀ : MappingClass Σ)⁻¹*QuotientGroup.mk f,⟨f₀⁻¹*f,?_,?_⟩,by simp⟩
    · rw [QuotientGroup.mk_mul,QuotientGroup.mk_inv]
    · intro y hy
      have eqn : y ∈ ⋃ i : Fin (2*g), range (curve i) := by
        by_contra h; exact hy h
      obtain ⟨i,hi⟩:=mem_iUnion.mp eqn
      rw [←Graph.edge_range] at hi
      obtain ⟨z,rfl⟩:=hi
      change f₀.val.symm (f.val (Graph.edge i z))=Graph.edge i z
      exact f₀.val.symm_apply_eq.mpr ((hh i z).trans (h₀ i z).symm)
  · exact (not_nonempty_iff_eq_empty.mp ne) ▸ finite_empty

/-- Geometric simultaneous isotopy of two copies of the specified chain.
The premise provides a positive ambient isotopy separately for each component.
The conclusion asks for one common isotopy carrying every component to its
own label. -/
def SimultaneousAlignment : Prop :=
  ∀ f : positive Σ,
    (∀ i : Fin (2*g), ∃ H : Family (positive Σ), H.atTime 0=1 ∧
      (H.atTime 1).val '' (f.val '' range (curve i)) = range (curve i)) →
    ∃ H : Family (positive Σ), H.atTime 0=1 ∧
      ∀ i : Fin (2*g), (H.atTime 1).val '' (f.val '' range (curve i)) = range (curve i)

theorem literal_eq_stabilizer (simult : SimultaneousAlignment o) :
    literalClasses o = (stabilizer Σ (ordered o) : Set (MappingClass Σ)) := by
  ext q
  constructor
  · rintro ⟨f,rfl,h⟩ d hd
    obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hd
    unfold label
    rw [class_smul]
    apply congrArg (curveClass Σ)
    exact Subtype.ext (h i)
  · intro h
    obtain ⟨f,rfl⟩:=QuotientGroup.mk_surjective q
    have each (i : Fin (2*g)) := h (label o i) (List.mem_ofFn.mpr ⟨i,rfl⟩)
    obtain ⟨H,start,fix⟩:=simult f (fun i => by
      have e:=each i
      change curveClass Σ (move Σ f (Isotopy.image (S:=Σ) (curve i) (embedded i).isEmbedding)) =
        curveClass Σ (Isotopy.image (S:=Σ) (curve i) (embedded i).isEmbedding) at e
      obtain ⟨A,zero,eqn⟩:=(curveClass_eq_iff Σ _ _).mp e
      exact ⟨A,zero,congrArg Subtype.val eqn⟩)
    have eqn : (QuotientGroup.mk (H.atTime 1) : MappingClass Σ)=1 :=
      (QuotientGroup.eq_one_iff _).mpr ⟨H,start,rfl⟩
    exact ⟨(H.atTime 1)*f,by rw [QuotientGroup.mk_mul,eqn,one_mul],fun i => by
      change (H.atTime 1).val ∘ f.val '' range (curve i)=_
      rw [image_comp]; exact fix i⟩

/-- Under simultaneous alignment the pointwise stabilizer of the genuine
unoriented curve isotopy classes is finite. -/
theorem finite_label_stabilizer (hg : 0<g) (simult : SimultaneousAlignment o) :
    (stabilizer Σ (ordered o) : Set (MappingClass Σ)).Finite :=
  literal_eq_stabilizer o simult ▸ finite_literal o hg

theorem extension_of_alignment (hg : 2≤g) (simult : SimultaneousAlignment o) (detect : DualDetection Σ) :
    ∃ tail, let D := ordered o ++ tail
      D.Nodup ∧ D.IsChain (MeetOnce Σ) ∧ (∀ d ∈ D, Nonseparating Σ d) ∧ stabilizer Σ D=⊥ :=
  extension o hg detect (finite_label_stabilizer o (by omega) simult)

#print axioms finite_literal
#print axioms finite_label_stabilizer
#print axioms extension_of_alignment
end EmbeddedSurfaces.Geometry.Seed.FillChain.ChainStabilizer
