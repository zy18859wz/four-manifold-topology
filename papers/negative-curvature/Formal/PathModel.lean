module

public import Formal.Inputs

@[expose] public section
noncomputable section
namespace Niu

namespace Paths
open Set Topology

/-- A contractible chart basis will supply this condition. Only the
homotopy of two paths in the ambient space is needed. -/
def Small {M : Type} [TopologicalSpace M] (U : Set M) : Prop :=
  IsOpen U ∧ IsPathConnected U ∧ ∀ {x y : M} (p r : Path x y),
    range p ⊆ U → range r ⊆ U → Path.Homotopic p r

def Basis (M : Type) [TopologicalSpace M] : Prop :=
  ∀ (x : M) (V : Set M), IsOpen V → x ∈ V → ∃ U, Small U ∧ x ∈ U ∧ U ⊆ V

variable {M : Type} [TopologicalSpace M] (q : M)

/-- The based path space modulo endpoint-preserving homotopy, with
the universal covering topology. -/
structure Point where
  pt : M
  cls : Path.Homotopic.Quotient q pt

def origin : Point q := ⟨q,⟦Path.refl q⟧⟩

variable {q}

def sheet (a : Point q) (U : Set M) : Set (Point q) :=
  {b | ∃ p : Path a.pt b.pt, range p ⊆ U ∧ a.cls.trans ⟦p⟧ = b.cls}

theorem sheet_mono (a : Point q) {U V : Set M} (h : U ⊆ V) :
    sheet a U ⊆ sheet a V := by
  rintro b ⟨p,hp,he⟩
  exact ⟨p,hp.trans h,he⟩

instance topology : TopologicalSpace (Point q) where
  IsOpen S := ∀ a ∈ S, ∃ U : Set M, IsOpen U ∧ a.pt ∈ U ∧ sheet a U ⊆ S
  isOpen_univ a _ := ⟨univ,isOpen_univ,mem_univ _,subset_univ _⟩
  isOpen_inter S T h k a ha := by
    obtain ⟨U,ho,hu,hs⟩ := h a ha.1
    obtain ⟨V,hp,hv,ht⟩ := k a ha.2
    exact ⟨U ∩ V,ho.inter hp,⟨hu,hv⟩,subset_inter
      ((sheet_mono a inter_subset_left).trans hs) ((sheet_mono a inter_subset_right).trans ht)⟩
  isOpen_sUnion S h a ha := by
    obtain ⟨V,hV,ha⟩ := mem_sUnion.mp ha
    obtain ⟨U,ho,hu,hs⟩ := h V hV a ha
    exact ⟨U,ho,hu,hs.trans (subset_sUnion_of_mem hV)⟩

theorem open_iff (S : Set (Point q)) :
    IsOpen S ↔ ∀ a ∈ S, ∃ U : Set M, IsOpen U ∧ a.pt ∈ U ∧ sheet a U ⊆ S := Iff.rfl

end Paths
end Niu
