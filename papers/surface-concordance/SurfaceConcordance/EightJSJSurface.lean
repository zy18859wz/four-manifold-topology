import SurfaceConcordance.EightJSJOrbit

/-! Elementary compact surface inputs. No circle action or three-dimensional
piece occurs in any of these declarations. See docs/JSJVIII.md. -/
noncomputable section
namespace SurfaceConcordance.GraphBuild.Cut
open Geometric Topology Set Cyclic
open Klein (Ann V joint torus)
open scoped Manifold ContDiff Classical
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The boundary is part of the identification with the closed square. -/
def DiskPair (X : Type) [TopologicalSpace X] (B : Set X) : Prop :=
  ∃ e : (I × I) ≃ₜ X, e '' fourSides = B

/-- A compact oriented genus-g surface with two open disks removed,
specified by an actual closed surface, two embedded disks and a
homeomorphism onto their closed exterior. -/
def TwicePunctured (R : Type) [TopologicalSpace R] (g : ℕ) : Prop :=
  ∃ X : Type, ∃ t : TopologicalSpace X, letI := t
    T2Space X ∧ CompactSpace X ∧ ConnectedSpace X ∧ ClosedOriented 2 X ∧
    (∀ v : X,HasSurfaceGenus v g) ∧ ∃ (l r : C(I × I,X)) (e : C(R,X)),
      IsClosedEmbedding l ∧ IsClosedEmbedding r ∧ Disjoint (range l) (range r) ∧
      IsClosedEmbedding e ∧ range e = (l '' fourSidesᶜ ∪ r '' fourSidesᶜ)ᶜ

end SurfaceConcordance.GraphBuild.Cut
namespace SurfaceConcordance.External
open Set Topology GraphBuild GraphBuild.Cut

/-- Two closed disks meeting along one nondegenerate proper closed
boundary arc. The boundary includes each unglued boundary point. -/
axiom join_disks_on_arc {A B X : Type} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace X] [T2Space X] {L : Set A} {R : Set B}
    (da : DiskPair A L) (db : DiskPair B R)
    (l : C(A,X)) (r : C(B,X)) (il : IsClosedEmbedding l) (ir : IsClosedEmbedding r)
    (all : ∀ x,x ∈ range l ∨ x ∈ range r)
    (con : IsConnected (range l ∩ range r)) (size : (range l ∩ range r).Nontrivial)
    (left : range l ∩ range r ⊂ l '' L) (right : range l ∩ range r ⊂ r '' R) :
    ∃ D : Set X, DiskPair X D ∧ IsClosed D ∧
      (l '' L \ range r) ⊆ D ∧ (r '' R \ range l) ⊆ D

/-- Doubling one disk along two disjoint, nondegenerate closed boundary
arcs by the identity. The attaching locus can be chosen anywhere. -/
axiom double_disk_on_arcs {A X : Type} [TopologicalSpace A] [TopologicalSpace X]
    [T2Space X] {L : Set A} (da : DiskPair A L) (l r : C(A,X))
    (il : IsClosedEmbedding l) (ir : IsClosedEmbedding r)
    (all : ∀ x,x ∈ range l ∨ x ∈ range r) (p q : C(I,A))
    (ip : IsClosedEmbedding p) (iq : IsClosedEmbedding q)
    (lp : range p ⊆ L) (lq : range q ⊆ L) (dis : Disjoint (range p) (range q))
    (meet : ∀ x y,l x = r y ↔ x = y ∧ (x ∈ range p ∨ x ∈ range q)) :
    Nonempty (X ≃ₜ Klein.Ann)

/-- Cutting an oriented genus-(g+1) surface along a two-sided
nonseparating curve, phrased with an embedded annular neighbourhood. -/
axiom nonseparating_cut_genus {S : Type} [TopologicalSpace S] [T2Space S]
    [CompactSpace S] [ConnectedSpace S] (o : ClosedOriented 2 S)
    (g : ℕ) (gen : ∀ v : S,HasSurfaceGenus v (g+1))
    (a : C(Klein.Ann,S)) (emb : IsClosedEmbedding a)
    (conn : IsConnected (interior (range a))ᶜ) :
    TwicePunctured ↥((interior (range a))ᶜ) g

end SurfaceConcordance.External
namespace SurfaceConcordance.GraphBuild.Cut
open Set Topology

theorem outside_genus : TwicePunctured ↥outside 1 :=
  External.nonseparating_cut_genus surface_closed 1 surface_genus big
    (big.continuous.isClosedEmbedding big_inj) outside_connected.isConnected

theorem square_pair : DiskPair (I × I) fourSides :=
  ⟨Homeomorph.refl _,image_id _⟩

theorem extend_arc {X : Type} [TopologicalSpace X] {B : Set X} (cl : IsClosed B)
    (p : C(I,X)) (K : Set I) (fin : K.Finite) (inc : ∀ t,t ∉ K → p t ∈ B) :
    range p ⊆ B := by
  rintro _ ⟨t,rfl⟩
  by_contra h
  have op : IsOpen (p ⁻¹' Bᶜ) := cl.isOpen_compl.preimage p.continuous
  exact infinite_of_mem_nhds t (op.mem_nhds h)
    (fin.subset (fun x hx => by_contra fun no => hx (inc x no)))

end SurfaceConcordance.GraphBuild.Cut
